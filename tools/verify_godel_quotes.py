#!/usr/bin/env python3
"""Check every Clause literal against the official NA edition's article text.

Only whitespace is normalized. This checks article-level quotation provenance;
neither a matching excerpt nor a live anchor proves the accompanying reading.
The Lean kernel separately certifies anchor liveness against the Phase 2 AST.
"""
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


def clauses(source):
    """Consume the entire list (do not silently skip an unfamiliar expression)."""
    marker = "def pakistan2025Clauses : List Clause := ["
    if source.count(marker) != 1:
        raise ValueError("expected one literal definition of pakistan2025Clauses")
    tail = source.split(marker)[1]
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


def main():
    texts = json.loads((ROOT / "src-data/constitution/section-texts.json").read_text())["sections"]
    index = json.loads((ROOT / "results/constitution-sections.json").read_text())["sections"]
    sections = {(s["ctx"], s["label"]): s for s in index}
    rows = list(clauses((ROOT / "Godel/Constitution2025.lean").read_text()))
    failed = 0
    for key, ctx, article, path, quote in rows:
        section = sections.get((ctx, article))
        anchor = f"{ctx}:{article}" + (f"/{path}" if path else "")
        if not section or section["status"] != "inForce" or (
            path and not any(u["path"] == path and u["status"] == "inForce" for u in section["subs"])
        ):
            print(f"{key}: no live anchor {anchor}", file=sys.stderr)
            failed += 1
        text = texts.get(f"{ctx}:{article}")
        if not text or not norm(quote) or norm(quote) not in norm(text):
            print(f"{key} ({anchor}): excerpt is not a verbatim article substring: {quote!r}",
                  file=sys.stderr)
            failed += 1
    if failed:
        return 1
    print(f"{len(rows)}/{len(rows)} live anchors and verbatim article quotations (100%).")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except ValueError as exc:
        sys.exit(str(exc))
