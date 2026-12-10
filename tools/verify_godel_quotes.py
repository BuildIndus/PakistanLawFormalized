#!/usr/bin/env python3
"""Check every Clause literal against the official NA edition's article text.

Only whitespace is normalized. This checks article-level quotation provenance;
neither a matching excerpt nor a live anchor proves the accompanying reading.
The Lean kernel separately certifies anchor liveness against the Phase 2 AST.
"""
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
STRING = r'"((?:[^"\\\n]|\\["\\])*)"'
ARG = r'(?:[A-Za-z0-9_.]+|"(?:[^"\\\n]|\\["\\])*"|\(some [0-9]+\))'
ENTRY = re.compile(
    rf'\s*⟨{STRING},\s*⟨{STRING},\s*{STRING},\s*{STRING}⟩,'
    rf'\s*\.[A-Za-z]+\b(?:[ \t]+{ARG})+,\s*{STRING}⟩[ \t]*'
)


def strip_lean_comments(source):
    """Strip Lean line comments (`--`) and nested block comments (`/- ... -/`)
    outside string literals so a commented-out list can never be mistaken for
    the real elaborated declaration."""
    out = []
    i, n = 0, len(source)
    depth = 0
    in_str = False
    while i < n:
        ch = source[i]
        if depth > 0:
            if ch == "/" and i + 1 < n and source[i + 1] == "-":
                depth += 1
                i += 2
            elif ch == "-" and i + 1 < n and source[i + 1] == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(source[i + 1])
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "/" and i + 1 < n and source[i + 1] == "-":
            depth = 1
            i += 2
        elif ch == "-" and i + 1 < n and source[i + 1] == "-":
            while i < n and source[i] != "\n":
                i += 1
        else:
            out.append(ch)
            i += 1
    if depth != 0:
        raise ValueError("unclosed Lean block comment in source")
    return "".join(out)


def clauses(source):
    """Consume the entire real list declaration (after stripping comments)."""
    cleaned = strip_lean_comments(source)
    decl_re = re.compile(r"(?m)^def\s+pakistan2025Clauses\s*:\s*List\s+(?:Godel\.)?Clause\s*:=\s*\[")
    matches = list(decl_re.finditer(cleaned))
    if len(matches) != 1:
        raise ValueError(f"expected one literal definition of pakistan2025Clauses, found {len(matches)}")
    tail = cleaned[matches[0].end():]
    expr = re.split(r"(?m)^(?:set_option|theorem|def|end)\b", tail, maxsplit=1)[0].rstrip()
    if not expr.endswith("\n]"):
        raise ValueError("expected a complete list literal for pakistan2025Clauses")
    body = expr[:-2]
    pos = 0
    while True:
        m = ENTRY.match(body, pos)
        if not m:
            raise ValueError(f"unparsed clause near: {body[pos:pos+100]!r}")
        yield tuple(json.loads(f'"{s}"') for s in m.groups())
        pos = m.end()
        if not body[pos:].strip():
            break
        if body[pos] != ",":
            raise ValueError(f"expected a clause separator near: {body[pos:pos+80]!r}")
        pos += 1


def norm(text):
    return " ".join(text.split())


_REF_PRE = re.compile(
    r"(?:\b(?:clause|clauses|paragraph|paragraphs|sub-?clause|sub-?clauses|"
    r"sub-?paragraph|sub-?paragraphs|sub-?section|sub-?sections|article|articles|"
    r"section|sections|entry|entries|item|items|proviso\s+to|of|under|in|to|and|or)\s+)$",
    re.I,
)
_ROMAN_RE = re.compile(r"^(?:x{1,2}(?:ix|iv|v?i{0,3})|ix|iv|vi{0,3}|i{1,3})[a-z]?$")
_ROMAN_SINGLE = {"i", "v", "x"}


def _is_roman_comp(comp):
    return bool(comp and _ROMAN_RE.fullmatch(comp))


def _is_multichar_roman(comp):
    return bool(comp and len(comp) >= 2 and _ROMAN_RE.fullmatch(comp) and comp != "xx")


def _find_marker(text, pat, start_at=0):
    for m in pat.finditer(text, start_at):
        before = text[max(0, m.start() - 40):m.start()]
        if _REF_PRE.search(before) and not re.search(r";\s*\]?\s*(?:and|or)\s+$", before, re.I):
            continue
        return m
    return None


def _next_sibling_pos(text, comp, start_after, level):
    if level == "num":
        sib_pat = re.compile(r"(?:(?<=^)|(?<=[\.\]:;?!*])\s*)\[?\(\s*(\d+[A-Z]*)\s*\)")
    elif level == "roman":
        sib_pat = re.compile(r"(?:(?<=^)|(?<=[;:.—–\-\]])\s*(?:(?:and|or)\s+)?)\[?\(\s*([ivx]{1,5}[a-z]?)\s*\)")
    else:
        sib_pat = re.compile(r"(?:(?<=^)|(?<=[;:.—–\-\]])\s*(?:(?:and|or)\s+)?)\[?\(\s*([a-z]{1,2})\s*\)")
    for m in sib_pat.finditer(text, start_after):
        lbl = m.group(1)
        if lbl == comp:
            continue
        if level == "roman" and not _is_roman_comp(lbl):
            continue
        if level == "alpha" and lbl in ("i", "ii", "iii", "iv", "v", "vi", "vii", "viii", "ix", "x") and comp not in ("h", "i", "j", "u", "v", "w"):
            if lbl != chr(ord(comp) + 1) if len(comp) == 1 else True:
                continue
        before = text[max(0, m.start() - 40):m.start()]
        if _REF_PRE.search(before) and not re.search(r";\s*\]?\s*(?:and|or)\s+$", before, re.I):
            continue
        return m.start()
    return len(text)


def subdivision_slice(article_text, path, subs=None):
    """Extract the sibling-bounded subdivision slice for a numbered/proviso path.
    Fails closed (returns empty string) if any path component marker is absent."""
    if not path:
        return article_text
    parts = path.split("/")
    cur = article_text
    for idx, comp in enumerate(parts):
        if comp in ("prov", "expl") or comp.startswith("def:"):
            if comp == "prov":
                m = re.search(r"\bProvided\b", cur, re.I)
                if not m:
                    return ""
                cur = cur[m.start():]
            elif comp == "expl":
                m = re.search(r"\bExplanation\b", cur, re.I)
                if not m:
                    return ""
                cur = cur[m.start():]
            break
        if comp[0].isdigit():
            level = "num"
        elif _is_multichar_roman(comp):
            level = "roman"
        elif subs is not None and _is_roman_comp(comp):
            prefix = "/".join(parts[:idx])
            sib_labels = {
                u["path"].split("/")[idx]
                for u in subs
                if len(u["path"].split("/")) > idx and "/".join(u["path"].split("/")[:idx]) == prefix
            }
            level = "roman" if any(_is_multichar_roman(s) for s in sib_labels) else "alpha"
        elif idx >= 2 or (idx >= 1 and _is_roman_comp(comp) and not parts[idx - 1][0].isdigit()):
            level = "roman"
        else:
            level = "alpha"
        pat = re.compile(rf"(?<!\w)\[?\(\s*{re.escape(comp)}\s*\)")
        m = _find_marker(cur, pat)
        if not m:
            return ""
        end = _next_sibling_pos(cur, comp, m.end(), level)
        cur = cur[m.start():end]
    return cur


def verify_constitution_provenance(allow_missing_pdf=False):
    """Confirm the sidecar bytes and NA PDF bytes both match the SHA-256 digests in results/constitution-sections.json."""
    cjson = json.loads((ROOT / "results/constitution-sections.json").read_text())
    sidecar_path = ROOT / "src-data/constitution/section-texts.json"
    sidecar_bytes = sidecar_path.read_bytes()
    stexts = json.loads(sidecar_bytes.decode("utf-8"))
    primary = (cjson.get("sources") or {}).get("primary", {})
    expected_src = primary.get("file", "")
    expected_sha = primary.get("sha256", "")
    expected_sidecar_sha = primary.get("sidecar_sha256", "")
    if not expected_src:
        raise ValueError("constitution-sections.json missing primary PDF file path")
    if not expected_sha:
        raise ValueError("constitution-sections.json missing primary PDF sha256")
    if stexts.get("source") != expected_src:
        raise ValueError(f"sidecar source {stexts.get('source')!r} != constitution-sections.json {expected_src!r}")
    if stexts.get("source_sha256") != expected_sha:
        raise ValueError(f"sidecar source_sha256 {stexts.get('source_sha256')!r} != constitution-sections.json {expected_sha!r}")
    if not expected_sidecar_sha:
        raise ValueError("constitution-sections.json missing primary sidecar_sha256")
    actual_sidecar_sha = hashlib.sha256(sidecar_bytes).hexdigest()
    if actual_sidecar_sha != expected_sidecar_sha:
        raise ValueError(f"sidecar SHA-256 mismatch: {actual_sidecar_sha} != {expected_sidecar_sha}")
    na_pdf = ROOT / expected_src
    pdf_checked = False
    if na_pdf.is_file():
        actual = hashlib.sha256(na_pdf.read_bytes()).hexdigest()
        if actual != expected_sha:
            raise ValueError(f"NA Constitution PDF SHA-256 mismatch: {actual} != {expected_sha}")
        pdf_checked = True
    elif not allow_missing_pdf:
        raise ValueError(f"NA Constitution PDF missing at {na_pdf}; pass --allow-missing-pdf for sidecar-only check")
    return stexts["sections"], cjson["sections"], pdf_checked


def main(argv=None):
    allow_missing_pdf = "--allow-missing-pdf" in (argv if argv is not None else sys.argv[1:])
    texts, index, pdf_checked = verify_constitution_provenance(allow_missing_pdf=allow_missing_pdf)
    sections = {(s["ctx"], s["label"]): s for s in index}
    rows = list(clauses((ROOT / "Godel/Constitution2025.lean").read_text()))
    seen_ids = set()
    failed = 0
    for key, ctx, article, path, quote in rows:
        if key in seen_ids:
            print(f"{key}: duplicate clause ID", file=sys.stderr)
            failed += 1
        seen_ids.add(key)
        section = sections.get((ctx, article))
        anchor = f"{ctx}:{article}" + (f"/{path}" if path else "")
        if not section or section["status"] != "inForce" or (
            path and not any(u["path"] == path and u["status"] == "inForce" for u in section["subs"])
        ):
            print(f"{key}: no live anchor {anchor}", file=sys.stderr)
            failed += 1
        text = texts.get(f"{ctx}:{article}")
        nq = norm(quote)
        if not text or not nq or nq not in norm(text):
            print(f"{key} ({anchor}): excerpt is not a normalized article substring: {quote!r}",
                  file=sys.stderr)
            failed += 1
        elif path:
            sub_txt = norm(subdivision_slice(text, path, subs=section["subs"] if section else None))
            if not sub_txt or nq not in sub_txt:
                print(f"{key} ({anchor}): excerpt not found inside sibling-bounded subdivision slice {path!r}: {quote!r}",
                      file=sys.stderr)
                failed += 1
    if len(rows) < 86:
        print(f"expected at least 86 baseline clauses, found {len(rows)}", file=sys.stderr)
        failed += 1
    if failed:
        return 1
    path_bearing = sum(1 for r in rows if r[3])
    article_only = len(rows) - path_bearing
    pdf_tag = "NA PDF SHA-256 verified" if pdf_checked else "sidecar-only (--allow-missing-pdf)"
    print(f"{len(rows)}/{len(rows)} live anchors ({path_bearing} sibling-bounded subdivision-checked + {article_only} article-level), unique IDs, {pdf_tag} (100%).")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except ValueError as exc:
        sys.exit(str(exc))
