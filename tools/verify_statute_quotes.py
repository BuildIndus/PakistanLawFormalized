#!/usr/bin/env python3
"""Verify every `StatutoryText` and `ConstitutionalText` declared in `Godel/*.lean`
and `Statutes/*.lean` verbatim against the cited page of the official PDF in
`src-data/`.

Normalization strips ONLY editorial printer footnote brackets/superscripts
(e.g. `1[...]` / `resolution1`) and collapses whitespace; every actual statutory
word and punctuation mark must match the primary-source PDF verbatim.

A `verbatim` field may join several excerpts with ` | `. Every segment must
appear on the cited page. Segment order is also checked: the segments should
appear in the quoted order within a single `pdftotext` extraction (`-raw` or
default mode, or, for a `ConstitutionalText`, the article text). Some tables
are extracted column by column, so the logical row order cannot be reproduced
from any extraction; order violations are therefore reported as notes, and fail
the run only with `--strict-order`.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SRC_DATA = ROOT / "src-data"
sys.path.insert(0, str(ROOT / "tools"))
import verify_godel_quotes as vgq  # noqa: E402

TEXT_TYPES = r'(?:[A-Za-z0-9_]+\.)*(StatutoryText|ConstitutionalText)'

PDF_DEF_RE = re.compile(
    r'(?m)^private\s+def\s+([A-Za-z0-9_]+)\s*:\s*String\s*:=\s*\n?\s*"([^"\n]+)"'
)

BLOCK_RE = re.compile(
    r'(?m)^(?:(?:private|protected|noncomputable)\s+)*def\s+([A-Za-z0-9_]+)\s*:\s*'
    + TEXT_TYPES + r'\s*:=\s*\n?\s*\{(.*?)\}',
    re.S,
)

# Any declaration typed as a quote record, whatever its body syntax; used to make
# sure BLOCK_RE did not silently skip one (e.g. `⟨...⟩` or `where` syntax).
DECL_RE = re.compile(
    r'(?m)^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*'
    r'(?:def|abbrev|instance|opaque)\s+([A-Za-z0-9_]+)\s*:\s*' + TEXT_TYPES + r'\b'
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
    return collapse_ws(text)


def collapse_ws(text: str) -> str:
    """Collapse whitespace, and drop it before `, ; : . )`, on both the PDF and the
    quote side: removing a footnote marker such as `enemy 1[, or` leaves a layout
    space (`enemy , or`) that quotes may or may not reproduce."""
    return re.sub(r' ([,;:.)])', r'\1', " ".join(text.split()))


def normalize_quote(text: str) -> str:
    text = text.replace('\u2013', '-').replace('\u2014', '-').replace('\u2015', '-').replace('\u2e3a', '-')
    return collapse_ws(text)


_page_cache: dict[tuple[str, int], tuple[str, str]] = {}
_const_texts: dict[str, str] | None = None


def get_const_article_text(article_label: str) -> str | None:
    global _const_texts
    if _const_texts is None:
        texts, _, _ = vgq.verify_constitution_provenance()
        _const_texts = texts
    m = re.search(r'Article\s+(\d+[A-Z]?)', article_label)
    if not m:
        return None
    raw = _const_texts.get(f"body:{m.group(1)}")
    return normalize_pdf(raw) if raw else None


def get_pdf_page(pdf_rel: str, page: int) -> tuple[str, str]:
    """Return the normalized `-raw` and default-mode extractions of one page."""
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
        _page_cache[key] = (normalize_pdf(raw_stream), normalize_pdf(raw_std))
    return _page_cache[key]


def in_order(text: str, segments: list[str]) -> bool:
    pos = 0
    for seg in segments:
        i = text.find(seg, pos)
        if i < 0:
            return False
        pos = i + len(seg)
    return True


def verify_file(lean_path: Path) -> tuple[int, list[str], list[str]]:
    """Return (texts checked, errors, order violations) for one Lean file."""
    rel = lean_path.relative_to(ROOT)
    src = vgq.strip_lean_comments(lean_path.read_text(encoding="utf-8"))
    pdf_vars = {m.group(1): m.group(2) for m in PDF_DEF_RE.finditer(src)}

    checked = 0
    errors: list[str] = []
    order_issues: list[str] = []

    blocks = list(BLOCK_RE.finditer(src))
    parsed = {m.group(1) for m in blocks}
    for name in sorted({m.group(1) for m in DECL_RE.finditer(src)} - parsed):
        errors.append(f"{rel}:{name}: quote declaration not in `def x : T := {{ ... }}` form; cannot verify")

    for m in blocks:
        decl_name, kind, body = m.group(1), m.group(2), m.group(3)
        fields = {fm.group(1): json.loads(f'"{fm.group(2)}"') for fm in FIELD_STR_RE.finditer(body)}
        mpdf = FIELD_PDF_RE.search(body)
        mpage = FIELD_PAGE_RE.search(body)

        if not mpdf or not mpage or "verbatim" not in fields:
            errors.append(f"{rel}:{decl_name}: missing pdfFile/pdfPage/verbatim")
            continue

        pdf_rel = mpdf.group(1) if mpdf.group(1) else pdf_vars.get(mpdf.group(2), "")
        if not pdf_rel:
            errors.append(f"{rel}:{decl_name}: unresolved pdfFile var {mpdf.group(2)}")
            continue

        page = int(mpage.group(1))
        sources = list(get_pdf_page(pdf_rel, page))
        if kind == "ConstitutionalText" and "article" in fields:
            art_norm = get_const_article_text(fields["article"])
            if art_norm:
                sources.append(art_norm)
        haystack = " ".join(sources)

        segments = [normalize_quote(seg) for seg in fields["verbatim"].split(" | ")]
        checked += 1
        if any(not seg for seg in segments):
            errors.append(f"{rel}:{decl_name}: empty ` | ` segment in verbatim")
            continue
        failed = False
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
                    f"{rel}:{decl_name} ({pdf_rel} p.{page}): "
                    f"mismatch at word {lo}/{len(words)} near: {ctx_words!r}"
                )
                failed = True
                break
        if failed or len(segments) < 2:
            continue
        if not any(in_order(text, segments) for text in sources):
            order_issues.append(
                f"{rel}:{decl_name} ({pdf_rel} p.{page}): the {len(segments)} ` | ` segments "
                "all occur on the page but not in the quoted order in any single extraction"
            )

    return checked, errors, order_issues


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--strict-order", action="store_true",
                        help="fail when ` | ` segments are not in page order")
    args = parser.parse_args()

    targets = sorted((ROOT / "Godel").glob("*.lean")) + sorted((ROOT / "Statutes").glob("*.lean"))
    total = 0
    all_errors: list[str] = []
    all_order: list[str] = []
    for path in targets:
        n, errs, order = verify_file(path)
        total += n
        all_errors.extend(errs)
        all_order.extend(order)
        if n > 0 or errs:
            bad = len(errs) + (len(order) if args.strict_order else 0)
            status = "OK" if not bad else f"FAIL ({bad})"
            print(f"  {path.relative_to(ROOT)}: {n} verbatim texts [{status}]")

    if all_order:
        label = "ORDER FAILURES" if args.strict_order else "ORDER NOTES (not failures without --strict-order)"
        print(f"\n{label}:")
        for e in all_order:
            print("  -", e)

    if all_errors:
        print("\nFAILURES:")
        for e in all_errors:
            print("  -", e)
    if all_errors or (args.strict_order and all_order):
        return 1

    print(f"\nVerified {total}/{total} verbatim statutory & constitutional texts against primary-source PDFs"
          f" ({len(all_order)} with out-of-order ` | ` segments).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
