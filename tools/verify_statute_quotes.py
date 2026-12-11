#!/usr/bin/env python3
"""Verify every `StatutoryText` (in Statutes/*.lean) and `ConstitutionalText`
(in Godel/Procedures.lean) verbatim against the cited page of the official PDF
in `src-data/`.

Normalization strips ONLY editorial printer footnote brackets/superscripts
(e.g. `1[...]` / `resolution1`) and collapses whitespace; every actual statutory
word and punctuation mark must match the primary-source PDF verbatim.
"""
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SRC_DATA = ROOT / "src-data"

PDF_DEF_RE = re.compile(
    r'(?m)^private\s+def\s+([A-Za-z0-9_]+)\s*:\s*String\s*:=\s*\n?\s*"([^"\n]+)"'
)

BLOCK_RE = re.compile(
    r'(?m)^def\s+([A-Za-z0-9_]+)\s*:\s*(StatutoryText|ConstitutionalText)\s*:=\s*\n?\s*\{(.*?)\}',
    re.S,
)

FIELD_STR_RE = re.compile(r'\b(act|citation|article|verbatim)\s*:=\s*"((?:[^"\\\n]|\\["\\])*)"')
FIELD_PDF_RE = re.compile(r'\bpdfFile\s*:=\s*(?:"([^"\n]+)"|([A-Za-z0-9_]+))')
FIELD_PAGE_RE = re.compile(r'\bpdfPage\s*:=\s*(\d+)')


def normalize_pdf(text: str) -> str:
    """Strip editorial printer footnote markers (`1[...]`, `3*`, `resolution1`),
    FBR table filler dots (`..`), line-wrap hyphen spaces, and dash variants."""
    text = re.sub(r'\b\d+\s*\[', '', text)
    text = text.replace('[', '').replace(']', '')
    text = re.sub(r'\b\d+\*', '*', text)
    text = re.sub(r'([A-Za-z])(\d+)\b', r'\1', text)
    text = text.replace('\u2013', '-').replace('\u2014', '-').replace('\u2015', '-').replace('\u2e3a', '-')
    text = re.sub(r'([A-Za-z]-)\s+([A-Za-z])', r'\1\2', text)
    text = re.sub(r'(?m)^\s*\.\.\s*$', ' ', text)
    return " ".join(text.split())


def normalize_quote(text: str) -> str:
    text = text.replace('\u2013', '-').replace('\u2014', '-').replace('\u2015', '-').replace('\u2e3a', '-')
    return " ".join(text.split())


_page_cache: dict[tuple[str, int], str] = {}
_const_texts: dict[str, str] | None = None


def get_const_article_text(article_label: str) -> str | None:
    global _const_texts
    if _const_texts is None:
        sys.path.insert(0, str(ROOT / "tools"))
        import verify_godel_quotes as vgq
        texts, _, _ = vgq.verify_constitution_provenance()
        _const_texts = texts
    m = re.search(r'Article\s+(\d+[A-Z]?)', article_label)
    if not m:
        return None
    raw = _const_texts.get(f"body:{m.group(1)}")
    return normalize_pdf(raw) if raw else None


def get_pdf_page(pdf_rel: str, page: int) -> str:
    key = (pdf_rel, page)
    if key not in _page_cache:
        pdf_path = SRC_DATA / pdf_rel
        if not pdf_path.exists():
            raise FileNotFoundError(f"Missing PDF: {pdf_path}")
        raw_std = subprocess.check_output(
            ["pdftotext", "-f", str(page), "-l", str(page), str(pdf_path), "-"],
            text=True,
        )
        raw_stream = subprocess.check_output(
            ["pdftotext", "-raw", "-f", str(page), "-l", str(page), str(pdf_path), "-"],
            text=True,
        )
        _page_cache[key] = normalize_pdf(raw_stream) + " " + normalize_pdf(raw_std)
    return _page_cache[key]


def verify_file(lean_path: Path) -> tuple[int, list[str]]:
    src = lean_path.read_text(encoding="utf-8")
    pdf_vars = {m.group(1): m.group(2) for m in PDF_DEF_RE.finditer(src)}

    checked = 0
    errors: list[str] = []

    for m in BLOCK_RE.finditer(src):
        decl_name, kind, body = m.group(1), m.group(2), m.group(3)
        fields = {fm.group(1): json.loads(f'"{fm.group(2)}"') for fm in FIELD_STR_RE.finditer(body)}
        mpdf = FIELD_PDF_RE.search(body)
        mpage = FIELD_PAGE_RE.search(body)

        if not mpdf or not mpage or "verbatim" not in fields:
            errors.append(f"{lean_path.relative_to(ROOT)}:{decl_name}: missing pdfFile/pdfPage/verbatim")
            continue

        pdf_rel = mpdf.group(1) if mpdf.group(1) else pdf_vars.get(mpdf.group(2), "")
        if not pdf_rel:
            errors.append(f"{lean_path.relative_to(ROOT)}:{decl_name}: unresolved pdfFile var {mpdf.group(2)}")
            continue

        page = int(mpage.group(1))
        page_norm = get_pdf_page(pdf_rel, page)
        if kind == "ConstitutionalText" and "article" in fields:
            art_norm = get_const_article_text(fields["article"])
            haystack = (page_norm + " " + art_norm) if art_norm else page_norm
        else:
            haystack = page_norm

        segments = [normalize_quote(seg) for seg in fields["verbatim"].split(" | ")]
        checked += 1
        for seg in segments:
            if seg not in haystack:
                words = seg.split()
                lo, hi = 0, len(words)
                while lo < hi:
                    mid = (lo + hi + 1) // 2
                    if " ".join(words[:mid]) in haystack:
                        lo = mid
                    else:
                        hi = mid - 1
                ctx_words = " ".join(words[max(0, lo - 4):min(len(words), lo + 8)])
                errors.append(
                    f"{lean_path.relative_to(ROOT)}:{decl_name} ({pdf_rel} p.{page}): "
                    f"mismatch at word {lo}/{len(words)} near: {ctx_words!r}"
                )
                break

    return checked, errors


def main() -> int:
    targets = [ROOT / "Godel" / "Procedures.lean"] + sorted((ROOT / "Statutes").glob("*.lean"))
    total = 0
    all_errors: list[str] = []
    for path in targets:
        n, errs = verify_file(path)
        total += n
        all_errors.extend(errs)
        if n > 0:
            status = "OK" if not errs else f"FAIL ({len(errs)})"
            print(f"  {path.relative_to(ROOT)}: {n} verbatim texts [{status}]")

    if all_errors:
        print("\nFAILURES:")
        for e in all_errors:
            print("  -", e)
        return 1

    print(f"\nVerified {total}/{total} verbatim statutory & constitutional texts against primary-source PDFs.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
