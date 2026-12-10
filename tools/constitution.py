#!/usr/bin/python3
"""Convert the official consolidated Constitution of the Islamic Republic of
Pakistan, 1973 (as amended up to the Constitution (Twenty-seventh Amendment)
Act, 2025) into PkLaw/Constitution.lean and results/constitution-sections.json.

Primary source: the National Assembly / Ministry of Law and Justice 14th
edition, "As amended upto the Twenty-Seventh Amendment", preface dated
21 November 2025 (src-data/constitution/6926e060076ed_467-*.pdf). It states
its consolidation cutoff on the cover, it is the printed Gazette-style
edition, and its layout is a fixed Quark grid: a body column (x 162-450),
marginal-note columns either side, a running header frame, and a footnote
frame at the foot of the page. Footnotes are removed by geometry (footnote
frame, validated separator rule, or a footnote-marker line, whichever is
highest), and inline superscript footnote markers by font size, so
amendment notes ("Subs. ibid., s. 42, for 'Article 129'") never reach the
Article text. The Pakistan Code PDF (Ministry of Law and Justice, Word
export) is parsed independently as a cross-check of the CONTENTS table, the
body Article labels and the extracted internal references.

The PDF's own CONTENTS (Arrangement of Articles) is parsed first and the
body is reconciled against it.

Each section carries a status (inForce / omitted / repealed) and a tree of
subdivisions as hierarchical paths ('2A', '2/a', '2/a/i', '1/l/prov',
'def:term'), each with its own status. Omitted and repealed subdivisions
come from the elision rows the NA edition prints in their place, read
through the footnote each row carries ('Clause (3) omitted ibid.'), and
are checked against the Pakistan Code's designated elisions ('(9) [* * *]').
Internal references keep every Article citation and add clause/paragraph
pinpoints ('paragraph (a) of clause (1) of Article 199') and bare
references within the citing Article ('subject to clause (3)'). Every
reported fault must have a hand-verified entry in FAULT_VERDICTS. Outputs:
PkLaw/Constitution.lean, results/constitution-sections.json and the
verbatim section texts in src-data/constitution/section-texts.json.

Run from the repository root:

    /usr/bin/python3 tools/constitution.py   # PyMuPDF lives in the system Python

The output is deterministic: re-running regenerates identical files.
"""
import bisect
import hashlib
import json
import os
import re
import sys
import unicodedata

try:
    import fitz  # PyMuPDF
except ImportError:  # pragma: no cover
    sys.exit("PyMuPDF (fitz) is required: run with /usr/bin/python3")

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src-data", "constitution")
NA_PDF = "6926e060076ed_467-4c33e1a857bd.pdf"
PC_PDF = "administrator9d8e2ecc414c6d3371ac41114b61a2c4-ef05ae93ff67.pdf"
OUT_LEAN = os.path.join(ROOT, "PkLaw", "Constitution.lean")
OUT_JSON = os.path.join(ROOT, "results", "constitution-sections.json")

# --------------------------------------------------------------------------
# Text normalisation
# --------------------------------------------------------------------------
_TR = str.maketrans({
    "\u037e": ";", "\u2018": "'", "\u2019": "'", "\u201c": '"', "\u201d": '"',
    "\u2013": "-", "\u2014": "-", "\u2012": "-", "\u2010": "-", "\u2011": "-",
    "\u2212": "-", "\u00a0": " ", "\u00ad": "", "\u200b": "", "\ufeff": "",
    "\ufffd": "-",
})


def norm(s):
    s = unicodedata.normalize("NFKC", s).translate(_TR)
    return s.replace("''", '"')


def squash(s):
    return " ".join(s.split())


LABEL = r"\d{1,3}[A-Z]{0,3}"
ORDINALS = ["FIRST", "SECOND", "THIRD", "FOURTH", "FIFTH", "SIXTH", "SEVENTH"]
ROMAN = {"i", "ii", "iii", "iv", "v", "vi", "vii", "viii", "ix", "x", "xi",
         "xii", "xiii", "xiv", "xv", "xvi", "xvii", "xviii", "xix", "xx"}


def label_key(label):
    m = re.fullmatch(r"(\d+)([A-Z]*)", label)
    return (int(m.group(1)), len(m.group(2)), m.group(2))


# --------------------------------------------------------------------------
# Page model
# --------------------------------------------------------------------------
DASHES = re.compile(r"^[\s_\-\u2013\u2014]+$")


class Line:
    __slots__ = ("page", "y", "x", "x1", "spans", "text", "raw", "xt", "marks")

    def __init__(self, page, y, x, x1, spans):
        self.page, self.y, self.x, self.x1, self.spans = page, y, x, x1, spans
        self.raw = "".join(s["text"] for s in spans)
        self.text = norm(self.raw)
        # x of the first printed (non-space) character: the true indent.
        self.xt = next((s.get("xnb") for s in spans if s["text"].strip() and s.get("xnb") is not None), x)
        # footnote markers (superscript digits) dropped from this line
        self.marks = []

    def __repr__(self):
        return "<p%d y%d %r>" % (self.page, self.y, self.text[:60])


def bold(span):
    return "Bold" in span["font"]


def raw_lines(page):
    """Text lines with spans. Uses rawdict so each span also records the x
    of its first non-space character ('xnb'); span text is identical to the
    'dict' extraction."""
    out = []
    for b in page.get_text("rawdict")["blocks"]:
        if b["type"] != 0:
            continue
        for l in b["lines"]:
            sp = []
            for s in l["spans"]:
                t = "".join(c["c"] for c in s["chars"])
                if not t:
                    continue
                xnb = next((c["bbox"][0] for c in s["chars"] if not c["c"].isspace()), None)
                sp.append({"text": t, "size": s["size"], "font": s["font"], "xnb": xnb})
            if any(s["text"].strip() for s in sp):
                out.append((l["bbox"], sp))
    return out


def footnotes_of(foot):
    """Map footnote number -> footnote text for one page's footnote lines.
    A footnote opens with a superscript number; unnumbered lines continue
    the previous footnote."""
    out, cur = {}, None
    for L in foot:
        nb = first_nonblank(L.spans)
        if not nb or DASHES.match(L.raw):
            continue
        m = re.fullmatch(r"\s*(\d+)\s*", nb[0]["text"])
        if m and nb[0]["size"] < 7.5:
            cur = m.group(1)
            k = L.spans.index(nb[0])
            out[cur] = squash(norm("".join(s["text"] for s in L.spans[k + 1:])))
        elif cur is not None:
            out[cur] = squash(out[cur] + " " + L.text)
    return out


def merge_rows(items, page_no, tol=1.5):
    """Merge fragments that share a baseline into one line, in x order."""
    items = sorted(items, key=lambda it: (round(it[0][1]), it[0][0]))
    rows = []
    for bbox, sp in items:
        rule = DASHES.match("".join(x["text"] for x in sp)) is not None
        if rows and not rule and not rows[-1][2] and abs(rows[-1][0][1] - bbox[1]) < tol:
            r = rows[-1]
            r[1].append((bbox, sp))
        else:
            rows.append([bbox, [(bbox, sp)], rule])
    out = []
    for bbox, parts, _ in rows:
        parts.sort(key=lambda p: p[0][0])
        spans = []
        for i, (bb, sp) in enumerate(parts):
            if i and spans and not spans[-1]["text"].endswith(" "):
                spans.append({"text": " ", "size": sp[0]["size"], "font": sp[0]["font"]})
            spans.extend(sp)
        out.append(Line(page_no, bbox[1], parts[0][0][0], max(p[0][2] for p in parts), spans))
    return out


def is_marker_span(s):
    return s["size"] < 7.5


def first_nonblank(spans):
    return [s for s in spans if s["text"].strip()]


def na_page(doc, pn, full=False):
    """Split an NA page into (body lines, margin-note lines, footnote lines,
    diagnostics). Body lines keep text spans >= 7.5pt; superscript footnote
    markers (3.5-7pt) are dropped."""
    page = doc[pn]
    rl = raw_lines(page)
    # Footnote frames: full body width, starting low on the page.
    frames = [d["rect"].y0 for d in page.get_drawings()
              if 155 <= d["rect"].x0 <= 170 and 270 <= d["rect"].width <= 300
              and d["rect"].y0 > 115 and d["rect"].height > 10]
    if full:
        bodycol, margin = rl, []
    else:
        bodycol = [(bb, sp) for bb, sp in rl if 152 <= bb[0] < 455]
        margin = [(bb, sp) for bb, sp in rl if not (152 <= bb[0] < 455)]
    lines = merge_rows(bodycol, pn)
    cut = []
    # A frame counts only if the first line inside it is footnote-sized
    # (the layout also uses full-width frames for ordinary body text).
    for fy0 in sorted(frames):
        inside = [L for L in lines if L.y >= fy0 - 3]
        if inside:
            nb = first_nonblank(inside[0].spans)
            if nb and nb[0]["size"] < 8.5 and not bold(nb[0]):
                cut.append(("frame", fy0))
                break
    def foot_like(L):
        nb = first_nonblank(L.spans)
        if not nb:
            return False
        if 6.5 <= nb[0]["size"] <= 8.5 and not bold(nb[0]) and not re.fullmatch(r"\s*[\d*]+\s*", nb[0]["text"]):
            return True
        return (len(nb) > 1 and nb[0]["size"] <= 8.5 and re.fullmatch(r"\s*[\d*]+\s*", nb[0]["text"]) is not None
                and 6.5 <= nb[1]["size"] <= 8.5 and not bold(nb[1]))

    for i, L in enumerate(lines):
        nb = first_nonblank(L.spans)
        if DASHES.match(L.raw) and len(L.raw.strip()) >= 30:
            nxt = lines[i + 1] if i + 1 < len(lines) else None
            if nxt is not None and nxt.y - L.y < 20 and foot_like(nxt) and \
                    re.match(r"\s*[\d*]*\s*(Subs|Ins|Added|Omitted|New|See|Renumbered|Re-numbered|Article|Clause|Paragraph|The|Certain|Existing|Entr|Sub-|Proviso|Explanation|First|Second|w\.e\.f|\()",
                             norm("".join(s["text"] for s in first_nonblank(nxt.spans)[:3]))):
                cut.append(("rule", L.y))
        if foot_like(L) and len(nb) > 1 and re.fullmatch(r"\s*[\d*]+\s*", nb[0]["text"]) and not nb[1]["text"].lstrip().startswith("["):
            cut.append(("marker", L.y))
    fy = min((c[1] for c in cut), default=1e9) - 0.5
    body, foot, warn = [], [], []
    for L in lines:
        if L.y >= fy:
            foot.append(L)
            continue
        t = L.text.strip()
        if L.y < 90 and (re.fullmatch(r"\d*\s*CONSTITUTION OF PAKISTAN\d*\s*\d*", t)
                         or re.fullmatch(r"\d+", t)):
            continue
        if re.fullmatch(r"\(([xvi]+)\)", t):
            continue
        kept = [s for s in L.spans if not is_marker_span(s)]
        if not "".join(s["text"] for s in kept).strip():
            continue
        smallcaps = any(s["size"] >= 10.5 and s["text"].strip() for s in kept)
        table = re.fullmatch(r"[\[\]A-Za-z ]+?\s+[\d\s\]]+", norm("".join(s["text"] for s in kept)).strip()) is not None
        for s in ([] if smallcaps or table else kept):
            if s["text"].strip() and 7.5 <= s["size"] < 8.1 and not bold(s) and not re.fullmatch(r"[\s_\-\u2013*]+", s["text"]):
                warn.append("p%d y%d 8pt text above footnote zone: %r" % (pn, L.y, s["text"][:50]))
        nl = Line(pn, L.y, L.x, L.x1, kept)
        nl.marks = [norm(s["text"]).strip() for s in L.spans
                    if is_marker_span(s) and norm(s["text"]).strip().isdigit()]
        body.append(nl)
    for L in foot:
        if any(s["size"] >= 10.5 and s["text"].strip() and not DASHES.match(s["text"]) for s in L.spans):
            warn.append("p%d y%d body-size text in footnote zone: %r" % (pn, L.y, L.text[:50]))
    notes = merge_rows(margin, pn)
    return body, notes, foot, warn, cut


# --------------------------------------------------------------------------
# CONTENTS
# --------------------------------------------------------------------------
CONTENT_ENTRY = re.compile(r"^\s*\[?\s*(%s)\s*\.\s*(.*)$" % LABEL)
PAGES_TAIL = re.compile(r"\s+\d+\s*-\s*\d+\s*$|\s+\d+\s*$")


def status_of(title):
    t = title.strip().lower()
    if t.startswith("[omitted"):
        return "omitted"
    if t.startswith("[repealed"):
        return "repealed"
    if t.startswith("[cease"):
        return "ceased"
    if t.startswith("[declared void"):
        return "void"
    return "active"


def parse_contents(lines, stop_re):
    """Generic CONTENTS parser over already-ordered lines."""
    entries, part, chapter, schedules = [], None, None, []
    cur = None
    chapter_open = False
    pending_part = False
    for L in lines:
        t = squash(L.text)
        if not t or re.fullmatch(r"(ARTICLES|PAGES|ARTICLES PAGES|CONTENTS|_+|-+|Page \d+ of \d+)", t):
            continue
        if stop_re and stop_re.match(t):
            break
        ms = re.match(r"^(%s) SCHEDULE\s*[.,]?\s*-*\s*(.*)$" % "|".join(ORDINALS), t)
        if ms:
            schedules.append({"n": ORDINALS.index(ms.group(1)) + 1,
                              "title": PAGES_TAIL.sub("", ms.group(2)).strip()})
            cur = None
            continue
        if schedules and not CONTENT_ENTRY.match(t):
            if not re.match(r"^(ANNEX|SCHEDULES)\b", t):
                schedules[-1]["title"] = squash(schedules[-1]["title"] + " " + PAGES_TAIL.sub("", t))
            continue
        mp = re.match(r"^PART ([IVXL]+)\b", t)
        if mp:
            part, chapter, pending_part, cur = mp.group(1), None, True, None
            continue
        mc = re.match(r"^CHAPTER\s+(\d+[A-Z]?)\s*\.?\s*[-_]*\s*(.*)$", t, re.I)
        if mc:
            chapter = "%s. %s" % (mc.group(1), PAGES_TAIL.sub("", mc.group(2)).strip())
            cur = None
            chapter_open = True
            continue
        if chapter_open and cur is None and not CONTENT_ENTRY.match(t) and t.upper() == t:
            # wrapped chapter heading, e.g. "GENERAL PROVISIONS RELATING TO THE / JUDICATURE"
            chapter = squash(chapter + " " + PAGES_TAIL.sub("", t))
            continue
        chapter_open = False
        m = CONTENT_ENTRY.match(t)
        if m and not pending_part:
            cur = {"label": m.group(1), "title": PAGES_TAIL.sub("", m.group(2)).strip(),
                   "part": part, "chapter": chapter, "page": L.page}
            entries.append(cur)
            continue
        if pending_part:
            if m:
                pending_part = False
                cur = {"label": m.group(1), "title": PAGES_TAIL.sub("", m.group(2)).strip(),
                       "part": part, "chapter": chapter, "page": L.page}
                entries.append(cur)
            else:
                pending_part = False
                entries_part_title[part] = PAGES_TAIL.sub("", t).strip()
            continue
        if re.match(r"^(ANNEX|SCHEDULES|Preamble)\b", t):
            cur = None
            continue
        if cur is not None:
            cur["title"] = squash(cur["title"] + ("" if cur["title"].endswith("-") else " ") + PAGES_TAIL.sub("", t))
    for e in entries:
        e["title"] = re.sub(r"(\w)- (\w)", r"\1\2", e["title"]).rstrip(".").strip()
        e["status"] = status_of(e["title"])
    return entries, schedules


entries_part_title = {}


# --------------------------------------------------------------------------
# NA document
# --------------------------------------------------------------------------
def load_na(doc):
    pages = []
    warns = []
    # Front matter (cover, preface, CONTENTS) is laid out full width; the
    # body grid starts on the page carrying the PREAMBLE heading.
    start = next(pn for pn in range(doc.page_count)
                 if any(squash(L.text) == "PREAMBLE" for L in na_page(doc, pn, True)[0]))
    for pn in range(doc.page_count):
        body, notes, foot, w, cut = na_page(doc, pn, pn < start)
        pages.append({"body": body, "notes": notes, "foot": foot, "cut": cut,
                      "fn": footnotes_of(foot)})
        warns.extend(w)
    return pages, warns


def find_line(pages, pred, start=0):
    for pn in range(start, len(pages)):
        for i, L in enumerate(pages[pn]["body"]):
            if pred(L):
                return pn, i
    return None


def head_label(L):
    """Return the Article label if this body line opens an Article: the
    first non-blank, non-bracket span containing a digit is bold and reads
    'N.' at the start of the line."""
    for k, s in enumerate(L.spans):
        tx = s["text"]
        if not tx.strip() or re.fullmatch(r"\s*\[\s*", tx):
            continue
        if not bold(s):
            return None
        mb = re.match(r"^\s*\[?\s*(%s)\s*(\.|$)" % LABEL, norm(tx))
        if not mb:
            return None
        rest = norm("".join(x["text"] for x in L.spans[k:]))
        m = re.match(r"^\s*\[?\s*(%s)\s*\." % LABEL, rest)
        return m.group(1) if m else None
    return None


def join_lines(lines):
    out = ""
    for L in lines:
        t = L.text.strip()
        if not t:
            continue
        if out.endswith("-") and re.match(r"[a-z]", t) and re.search(r"[a-z]-$", out):
            out = out[:-1] + t
        else:
            out = (out + " " + t) if out else t
    return squash(out)


def leading_ws(L):
    raw = "".join(s["text"] for s in L.spans)
    return len(raw) - len(raw.lstrip())


SUB_START = re.compile(r"^\[?\s*\((\d+[A-Z]{0,2}|[a-z]{1,4})\)\]?\s*(.{0,24})")
MID_CLAUSE = re.compile(r"(?<=[.:;\]])\s+(\[?\s*\(\d+[A-Z]{0,2}\)\s+[A-Z].*)")
MID_PROV = re.compile(r"(?<=[.:;\]])\s+(\[?\s*(?:Provided\s+(?:that|further|also)\b|Explanation\s*[IVX]*\s*\.?\s*-))")
ELISION_ROW = re.compile(r"\[?\s*(?:\*\s*){5,}\]?")


def classify(t, raw=None, prev=""):
    """The subdivision opened at the start of t: ('prov'|'expl', None),
    ('num', '2A') or ('alpha', 'b'), else None. The print sets a tab gap
    after a designation that opens a subdivision ('(a)    he is'); without
    that gap a parenthesised token that reads as a citation or continues a
    wrapped line ('(b) of clause (3)', '(1), seven shall') opens nothing,
    unless the previous line closed a list item (';', ':', '-')."""
    if re.match(r"^\[?\s*Provided\b", t):
        return ("prov", None)
    if re.match(r"^\[?\s*Explanation\b", t):
        return ("expl", None)
    m = SUB_START.match(t)
    if not m:
        return None
    tok, after = m.group(1), m.group(2)
    gap = raw is not None and re.match(r"^\s*\[?\s*\(\w+\)\]?(\s{2,}|\s*$)", raw) is not None
    gap = gap or re.match(r"^\[\(\w+\)\]", t) is not None      # "[(b)]": a relettered designation
    if not gap:
        if re.match(r"^[,;.:)]", after):
            return None
        if re.match(r"^(of|and|or|to|in|is|shall|above|below|thereof)\b", after) and \
                not re.search(r"(?:[;:\-]|;\s*(?:and|or))\]?\s*$", prev):
            return None
    if re.fullmatch(r"\d+[A-Z]{0,2}", tok):
        return ("num", tok)
    return ("alpha", tok)


def text_and_events(lines, first_rest=None, col_x=163.0, defs=False):
    """Join an Article's (or Schedule entry's) lines into operative text and
    list the subdivision openings with their character offsets in that text.

    A line opens a subdivision only when it is indented (leading space or x
    offset), so a wrapped '(b) of clause (3)' is not counted; a numbered
    clause may also open mid-line after a closed sentence ('...procedure.]
    [(4) The Commission'), and a proviso or Explanation after a colon or full
    stop. A line printing only an elision row ('* * * * * * *') is an
    'elide' event carrying that line's footnote markers."""
    text, events, prev, starts = "", [], "", []
    for k, L in enumerate(lines):
        t = squash(first_rest if (k == 0 and first_rest is not None) else L.text.strip())
        if not t:
            continue
        if text.endswith("-") and re.match(r"[a-z]", t) and re.search(r"[a-z]-$", text):
            text = text[:-1]
            off = len(text)
            text += t
        else:
            if text:
                text += " "
            off = len(text)
            text += t
        starts.append((off, L.page))
        if ELISION_ROW.fullmatch(t):
            events.append({"kind": "elide", "tok": None, "off": off, "marks": list(L.marks),
                           "page": L.page, "xt": L.xt})
            continue
        # An amendment bracket opening a clause ("[(4) The Commission") is
        # often set flush left once its footnote marker is stripped. Some
        # pages set numbered clauses flush left (Article 91); accept a flush
        # "(N) Capital..." as a clause start, but never a flush "(a)".
        flush_clause = re.match(r"^\[?\s*\(\d+[A-Z]{0,2}\)\s*\]?\s+[A-Z\[\"]", t) is not None
        at_start = (k == 0 and first_rest is not None) or leading_ws(L) >= 2 or L.x > col_x + 6 \
            or t.startswith("[(") or flush_clause
        if at_start:
            c = classify(t, first_rest if (k == 0 and first_rest is not None) else L.text, prev)
            if c:
                events.append({"kind": c[0], "tok": c[1], "off": off, "page": L.page, "xt": L.xt})
        for rx in (MID_CLAUSE, MID_PROV):
            for m in rx.finditer(t):
                c = classify(m.group(1))
                if c:
                    events.append({"kind": c[0], "tok": c[1], "off": off + m.start(1),
                                   "page": L.page, "xt": None})
        prev = t
    if defs:
        # Article 260: each quoted term with 'means'/'includes' opens a definition
        for m in DEF_RE.finditer(text):
            page = [p for o, p in starts if o <= m.start()][-1]
            events.append({"kind": "def", "tok": term_of(m.group(1)), "off": m.start(), "page": page, "xt": None})
    events.sort(key=lambda e: e["off"])
    return text, events, starts


# Footnote wording that removes a subdivision: "Clause (3) omitted ibid.",
# "Clauses (7) to (9) omitted ...", "Proviso and clause (2A) omitted ...",
# "Sub-paragraphs (iii) and (iv) omitted ...", "Proviso and Explanation
# shall stand repealed ...", "The definition of expression "consultation"
# omitted ...", "Existing clause (1A) stands omitted ...".
_NOTE_KW = re.compile(
    r"\b(?P<kw>(?:sub-?paragraphs?|paragraphs?|clauses?|provisos?|explanations?|articles?|entr(?:y|ies))\b"
    r"|definition of (?:the )?expression\s+\"(?P<term>[^\"]+)\")"
    r"(?P<items>(?:\s*(?:,|and|to|&)?\s*\[?\(\w{1,5}\)\]?)*)", re.I)


def _expand(items_text):
    toks = re.findall(r"\((\w{1,5})\)|\b(to)\b", items_text)
    out = []
    pending_range = False
    for tok, to in toks:
        if to:
            pending_range = True
            continue
        if pending_range and out:
            a, b = out[-1], tok
            if a.isdigit() and b.isdigit():
                out.extend(str(x) for x in range(int(a) + 1, int(b) + 1))
                pending_range = False
                continue
            if len(a) == 1 and len(b) == 1 and a.isalpha() and b.isalpha() and not is_roman(a):
                out.extend(chr(x) for x in range(ord(a) + 1, ord(b) + 1))
                pending_range = False
                continue
        pending_range = False
        out.append(tok)
    return out


def omitted_designations(note):
    """Subdivisions a footnote says were omitted or repealed: a list of
    (level, token) with level in clause/para/sub/prov/expl/def/article/entry,
    and the status ('omitted' or 'repealed'). Only the words before the verb
    are read, so 'Clause (3A) ins. ... stood omitted' yields clause (3A)."""
    n = squash(norm(note))
    if not re.search(r"\b(omitted|repealed)\b", n, re.I):
        return [], None
    status = "repealed" if re.search(r"\brepealed\b", n, re.I) and not re.search(r"\bomitted\b", n, re.I) \
        else "omitted"
    head = re.split(r"\s(?:omitted|ins\.|inserted|stands?|stood|shall|subs\.|substituted|renumbered|added|which)\b",
                    n, maxsplit=1)[0]
    if re.match(r"^\s*(The\s+)?(words?|brackets|figure|comma|certain)\b", head, re.I):
        return [], status
    out = []
    for m in _NOTE_KW.finditer(head):
        kw = m.group("kw").lower()
        items = _expand(m.group("items") or "")
        if kw.startswith("definition"):
            out.append(("def", term_of(m.group("term"))))
        elif kw.startswith("sub-") or kw.startswith("subp"):
            out += [("sub", x) for x in items]
        elif kw.startswith("paragraph"):
            out += [("para", x) for x in items]
        elif kw.startswith("clause"):
            out += [("clause" if re.fullmatch(r"\d+[A-Z]{0,2}", x) else "para", x) for x in items]
        elif kw.startswith("proviso"):
            out.append(("prov", None))
        elif kw.startswith("explanation"):
            out.append(("expl", None))
        elif kw.startswith("article"):
            out.append(("article", None))
        else:
            out.append(("entry", None))
    return out, status


def roman_key(tok):
    """(value, suffix) of a sub-paragraph designation: 'iv' -> (4, ''),
    'iiia' -> (3, 'a'); None if tok is not roman."""
    vals = {"i": 1, "v": 5, "x": 10, "l": 50}
    base, suf = tok, ""
    if base not in ROMAN and len(base) >= 2 and base[:-1] in ROMAN and base[-1] in "abc":
        base, suf = base[:-1], base[-1]
    if base not in ROMAN:
        return None
    total = 0
    for i, ch in enumerate(base):
        v = vals[ch]
        total += -v if i + 1 < len(base) and vals[base[i + 1]] > v else v
    return total, suf


def is_roman(tok):
    return roman_key(tok) is not None


def succ_roman(prev, tok):
    a, b = roman_key(prev) if prev else None, roman_key(tok)
    if not a or not b:
        return False
    return (b[0] == a[0] + 1 and b[1] == "") or (b[0] == a[0] and b[1] > a[1])


def succ_letter(prev, tok):
    return bool(prev) and len(prev) == 1 and tok == chr(ord(prev) + 1)


def next_letter(tok):
    return chr(ord(tok) + 1) if tok and len(tok) == 1 else None


def numbered_path(p):
    """Mirror of PkLaw.isNumberedSubPath: the last segment is a designation,
    not a proviso, Explanation or definition marker."""
    last = p.split("/")[-1]
    return bool(last) and last not in ("prov", "expl") and not last.startswith("def:")


def _join(*parts):
    return "/".join(p for p in parts if p)


LEVEL_KIND = {"clause": "clause", "para": "paragraph", "sub": "sub-paragraph", "prov": "proviso",
              "expl": "explanation", "def": "definition"}


def assign_paths(events, footnote, label=""):
    """Turn subdivision events into hierarchical paths with status.

    Numbered clauses are top level ('2A'). Paragraphs (a) sit under the
    current clause ('2/a'), or at top level when the Article has no clause
    numbers ('a'). Sub-paragraphs (i) sit under the current paragraph
    ('2/a/i'), or directly under the clause when it has none ('2/i'); a
    lettered list inside a sub-paragraph sits under it ('d/i/a'). A proviso
    or Explanation is '<parent>/prov' or '<parent>/expl': the parent is the
    deepest open designation whose marker lies more than 20pt left of the
    proviso's first character (the print indents a paragraph's proviso under
    the paragraph's text), or the deepest open designation for a proviso run
    on mid-line. The parent of a proviso is a layout reading, not checked by
    any theorem (proviso and Explanation paths are not numbered). Items
    listed inside a proviso, Explanation or definition sit under it
    ('1/l/prov/i', 'def:Federal law/a') until the enclosing sequence resumes
    ('(m)' after '(l)'s proviso). Article 260 definitions are 'def:term'.

    Elision rows become omitted or repealed entries for the designations
    their footnote names; an omitted numbered designation that the in-force
    text reuses (relettered or renumbered) is not listed. Returns (subs,
    contexts, log); contexts are (offset, clause, paragraph) snapshots."""
    if events and events[0]["kind"] == "alpha" and events[0]["tok"] == "l" and \
            any(e["kind"] == "num" and e["tok"] == "2" for e in events):
        # The print sets clause (1) as "(l)" (letter l) in a few Articles
        # (198, 206); read it as clause (1) when clause (2) follows.
        events[0] = dict(events[0], kind="num", tok="1")
    subs, ctxs, log = [], [], []
    S = dict(clause=None, clause_xt=None, para=None, para_xt=None, para_prev=None, para_kids=0,
             sub=None, sub_xt=None, subl=None, cont=None, cont_a=None, cont_r=None)

    def add(path, status, e, **kw):
        d = {"path": path, "status": status, "off": e["off"], "page": e["page"], "xt": e.get("xt")}
        d.update(kw)
        subs.append(d)
        return d

    def new_para(tok, e):
        S.update(para_prev=S["para"], para=tok, para_xt=e["xt"], para_kids=0, sub=None, sub_xt=None,
                 subl=None, cont=None, cont_a=None, cont_r=None)
        add(_join(S["clause"], tok), "inForce", e, kind="paragraph")

    def new_sub(tok, e):
        S.update(sub=tok, sub_xt=e["xt"], subl=None, cont=None, cont_a=None, cont_r=None)
        S["para_kids"] += 1
        add(_join(S["clause"], S["para"], tok), "inForce", e, kind="sub-paragraph")

    for e in events:
        k, tok = e["kind"], e["tok"]
        if k == "num":
            S.update(clause=tok, clause_xt=e["xt"], para=None, para_xt=None, para_prev=None, para_kids=0,
                     sub=None, sub_xt=None, subl=None, cont=None, cont_a=None, cont_r=None)
            add(tok, "inForce", e, kind="clause")
        elif k == "alpha":
            r = is_roman(tok)
            done = False
            if S["cont"]:
                done = True
                if S["cont_r"] and r and succ_roman(S["cont_r"], tok):
                    S["cont_r"] = tok
                    add(_join(S["cont"], S["cont_a"], tok), "inForce", e, kind="list item")
                elif S["cont_a"] and succ_letter(S["cont_a"], tok):
                    S.update(cont_a=tok, cont_r=None)
                    add(_join(S["cont"], tok), "inForce", e, kind="list item")
                elif succ_letter(S["para"], tok) or (S["sub"] and r and succ_roman(S["sub"], tok)):
                    done = False          # the enclosing sequence resumes
                elif tok == "a":
                    S.update(cont_a="a", cont_r=None)
                    add(_join(S["cont"], tok), "inForce", e, kind="list item")
                elif r and tok == "i":
                    S["cont_r"] = "i"
                    add(_join(S["cont"], S["cont_a"], tok), "inForce", e, kind="list item")
                else:
                    done = False
                if not done:
                    S.update(cont=None, cont_a=None, cont_r=None)
            if done:
                pass
            elif S["subl"] and succ_letter(S["subl"], tok):
                S["subl"] = tok
                add(_join(S["clause"], S["para"], S["sub"], tok), "inForce", e, kind="list item")
            elif succ_letter(S["para"], tok) and not (r and S["sub"] and succ_roman(S["sub"], tok)):
                new_para(tok, e)
            elif S["sub"] and r and succ_roman(S["sub"], tok):
                new_sub(tok, e)
            elif r and S["para"] and tok == "ii" and S["para"] == "i" and S["para_prev"] == "h" \
                    and S["para_kids"] == 0:
                # "(h) ... (i) ... (ii)": the (i) opened sub-paragraphs of (h)
                last = next(s for s in reversed(subs) if s["path"] == _join(S["clause"], "i"))
                last["path"] = _join(S["clause"], "h", "i")
                S.update(para="h", para_prev=None, sub="i", para_kids=1)
                log.append("%s: (i) after (h) re-read as sub-paragraph (h)(i) since (ii) follows" % label)
                new_sub(tok, e)
            elif r and (tok == "i" or S["sub"] or not S["para"] or not succ_letter(S["para"], tok)) \
                    and not (tok == "a"):
                new_sub(tok, e)
            elif tok == "a" and S["sub"]:
                S["subl"] = "a"
                add(_join(S["clause"], S["para"], S["sub"], tok), "inForce", e, kind="list item")
            else:
                new_para(tok, e)
        elif k in ("prov", "expl"):
            levels = [(S["clause"], S["clause_xt"]), (S["para"], S["para_xt"]), (S["sub"], S["sub_xt"])]
            path = []
            for name, xt in levels:
                if not name:
                    continue
                if e["xt"] is not None and xt is not None and e["xt"] <= xt + 20 and path:
                    break
                path.append(name)
            S.update(cont=_join(*path, k), cont_a=None, cont_r=None, subl=None)
            add(S["cont"], "inForce", e, kind={"prov": "proviso", "expl": "explanation"}[k])
        elif k == "def":
            if any(x["path"] == "def:" + tok for x in subs):
                log.append("%s: definition of %r repeated (extended in a later clause)" % (label, tok))
                S.update(cont="def:" + tok, cont_a=None, cont_r=None)
                ctxs.append((e["off"], S["clause"], S["para"]))
                continue
            S.update(para=None, para_xt=None, para_prev=None, para_kids=0, sub=None, sub_xt=None, subl=None,
                     cont="def:" + tok, cont_a=None, cont_r=None)
            add(S["cont"], "inForce", e, kind="definition")
        elif k == "elide":
            notes = [(m, footnote(e["page"], m)) for m in e["marks"]]
            if not notes:
                log.append("%s: elision row on p%d has no footnote marker" % (label, e["page"] + 1))
            for m, note in notes:
                if note is None:
                    log.append("%s: elision row on p%d: footnote %s not found" % (label, e["page"] + 1, m))
                    continue
                desigs, status = omitted_designations(note)
                if not desigs:
                    log.append("%s: elision row on p%d: footnote names no subdivision: %s"
                               % (label, e["page"] + 1, note[:90]))
                for level, tok in desigs:
                    if level == "clause":
                        path = tok
                    elif level == "para":
                        path = _join(S["clause"], tok)
                    elif level == "sub":
                        path = _join(S["clause"], S["para"], tok)
                    elif level in ("prov", "expl"):
                        path = _join(S["clause"], S["para"], S["sub"], level)
                    elif level == "def":
                        path = "def:" + tok
                    else:
                        log.append("%s: elision row on p%d is a whole %s: %s"
                                   % (label, e["page"] + 1, level, note[:90]))
                        continue
                    add(path, status, e, kind=LEVEL_KIND[level], at=(S["clause"], S["para"]), note=note, footnote="p%d n%s" % (e["page"] + 1, m))
        ctxs.append((e["off"], S["clause"], S["para"]))
    # Omitted entries: drop repeats (two elision rows sharing one footnote)
    # and numbered designations the in-force text reuses.
    live = {s["path"] for s in subs if s["status"] == "inForce"}
    out, seen, dropped = [], set(), []
    for s in subs:
        if s["status"] != "inForce":
            if s["path"] in live and numbered_path(s["path"]):
                log.append("%s: omitted %s is reused in force (renumbered/relettered); not listed: %s"
                           % (label, s["path"], s.get("note", "")[:90]))
                dropped.append(s)
                continue
            key = (s["path"], s.get("footnote"))
            if key in seen or (numbered_path(s["path"]) and s["path"] in seen):
                continue
            seen.add(key)
        seen.add(s["path"])
        out.append(s)
    return out, ctxs, log, dropped


# --------------------------------------------------------------------------
# Internal references
# --------------------------------------------------------------------------
_ITEM = r"\[?\s*(\d{1,3}(?:\s?-?\s?[A-Z]{1,3}\b)?)\s*\]?(?:\s*\(\s*[0-9A-Za-z]{1,5}\s*\)\s*\]?)*"
_SEP = r"\s*(?:,\s*(?:and\b|or\b)?|\band\b|\bor\b|\bto\b|&)\s*(?:\bArticles?\s+)?"
REF = re.compile(r"\b(Articles?|Arts?\.)\s+(%s(?:%s%s)*)" % (_ITEM, _SEP, _ITEM))
ITEM_RE = re.compile(_ITEM)
EXTERNAL_AFTER = re.compile(
    r"^\s*(?:\]\s*)?(?:,\s*)?of\s+(?!(?:the\s+|this\s+)?Constitution\b(?!\s*\())(?:the\s+)?(?P<inst>[^,;:.]{0,80})")
EXTERNAL_BEFORE = re.compile(r"(Interim Constitution|Constitution of 1962|1962 Constitution|Government of India Act)[^.;]{0,40}$")


# Clause / paragraph pinpoints: "clause (3) of Article 184", "paragraph (a)
# of clause (1) of Article 199", "clauses [(9) and (10)] of Article 91",
# "paragraph (a) or paragraph (c) of clause (1)", "sub-paragraph (i) of
# paragraph (a) of clause (2)".
_PKW = r"(?:sub-?paragraphs?|subparagraphs?|sub-?clauses?|clauses?|paragraphs?)"
_DESN = r"\[?\(\s*\d{1,2}[A-Z]{0,2}\s*\)\]?"
_DESA = r"\[?\(\s*[a-z]{1,5}\s*\)\]?"
_PSEP = r"\s*(?:,\s*(?:and\b|or\b)?|\band\b|\bor\b|\bto\b|&)\s*"
# A unit lists designations of one kind: "(1), (2) and (4)" or "(a) or
# paragraph (c)", so "clause (1), and (b) the making" stops at "(1)".
_UNIT = r"%s\s+\[?(?:%s(?:%s(?:%s\s+)?%s)*|%s(?:%s(?:%s\s+)?%s)*)" % (
    _PKW, _DESN, _PSEP, _PKW, _DESN, _DESA, _PSEP, _PKW, _DESA)
# "paragraph (d) or Explanation II of clause (2)": the Explanation is not a
# numbered designation, but 'of clause (2)' still qualifies paragraph (d).
_OF = r"(?:\s+(?:or|and)\s+(?:the\s+)?(?:Explanation|proviso)\s*[IVX]*)?\s+of\s+(?:the\s+)?"
CHAIN = re.compile(r"\b%s(?:%s%s)*" % (_UNIT, _OF, _UNIT), re.I)
UNIT_RE = re.compile(_UNIT, re.I)
TAIL_ARTICLE = re.compile(r"^\s*\]?\s*(?:of\s+(?:the\s+)?)?(?=Articles?\s+\[?\d)")
TAIL_THIS = re.compile(r"^\s*\]?\s*of\s+this\s+Article\b")
TAIL_THEREOF = re.compile(r"^\s*\]?\s*(?:,\s*)?thereof\b")
TAIL_CLAUSE_ANAPHOR = re.compile(r"^\s*\]?\s*of\s+(?:the\s+)?(?:aforesaid|said|that)\s+clause\b", re.I)
TAIL_ANAPHOR = re.compile(r"^\s*\]?\s*(?:,\s*)?of\s+(?:the\s+)?(?:aforesaid|said|that|such|preceding|foregoing|last)\b", re.I)
TAIL_OTHER = re.compile(r"^\s*\]?\s*of\s+(?!this\b)(?P<what>[^,;:.]{0,60})")
SENTENCE_END = re.compile(r"[.:]\]?\s+(?=\[?(?:\(\d|[A-Z]))")


def chain_designators(chain_text):
    """Designator sequences (outermost first) named by a pinpoint chain, and
    whether a range ('clauses (2) to (8)') was cut to its endpoints. When an
    outer unit lists several designations, the inner units qualify only the
    first: 'sub-paragraph (i) of paragraph (a) and paragraph (c) of clause
    (1)' names 1/a/i and 1/c."""
    units = [re.findall(r"\(\s*(\w{1,5})\s*\)", um.group(0)) for um in UNIT_RE.finditer(chain_text)]
    units.reverse()

    seqs = _cartesian_first(units)
    rng = re.search(r"\)\]?\s*to\s*\[?\(", chain_text) is not None
    return seqs, rng


def _cartesian_first(units):
    """Outer-to-inner unit lists -> designator sequences. The innermost unit
    may list several designations, each qualified by every outer unit; an
    outer unit that lists several designations takes the inner units under
    its first designation only."""
    if not units:
        return [[]]
    head, rest = units[0], units[1:]
    if not rest:
        return [[x] for x in head]
    inner = _cartesian_first(rest)
    out = [[head[0]] + s for s in inner]
    out += [[x] for x in head[1:]]
    return out


def pinpoints(text):
    """Yield every pinpoint chain in text: dict(start, end, chain, seqs,
    range, tail, article_at) where tail is 'article' (article_at = offset of
    the following 'Article N'), 'this', 'thereof', 'clause-anaphor'
    ('of the aforesaid clause'), 'anaphor', 'other' or 'bare'."""
    for m in CHAIN.finditer(text):
        after = text[m.end():m.end() + 100]
        seqs, rng = chain_designators(m.group(0))
        d = {"start": m.start(), "end": m.end(), "chain": squash(m.group(0)), "seqs": seqs, "range": rng,
             "article_at": None, "other": None}
        ma = TAIL_ARTICLE.match(after)
        if ma:
            d["tail"], d["article_at"] = "article", m.end() + ma.end()
        elif TAIL_THIS.match(after):
            d["tail"] = "this"
        elif TAIL_THEREOF.match(after):
            d["tail"] = "thereof"
        elif TAIL_CLAUSE_ANAPHOR.match(after):
            mc = TAIL_CLAUSE_ANAPHOR.match(after)
            d["tail"], d["tail_text"] = "clause-anaphor", squash(mc.group(0))
        elif TAIL_ANAPHOR.match(after):
            d["tail"] = "anaphor"
        elif TAIL_OTHER.match(after):
            d["tail"], d["other"] = "other", squash(TAIL_OTHER.match(after).group("what"))
        else:
            d["tail"] = "bare"
        yield d


def is_clause_no(tok):
    return re.fullmatch(r"\d+[A-Z]{0,2}", tok) is not None


def resolve_sub(paths, ds, clause=None, para=None, earlier=()):
    """Resolve designators ds (outermost first) to a subdivision path of the
    target. A chain that starts with a clause number is explicit. Otherwise,
    in order: under the clause open at the citation ('2/b'); under a
    subdivision cited earlier in the same sentence ('under clause (5), ...
    where paragraph (d) applies' -> '5/d'); at top level ('b'); under the
    paragraph open at the citation ('2/a/i'); or the one numbered path of the
    target ending with ds outside provisos and definitions. Returns (path,
    how); an unresolved chain keeps its first candidate, which the checks
    then report as a missing subdivision."""
    if is_clause_no(ds[0]):
        return "/".join(ds), "explicit"
    tail = "/".join(ds)
    cands = []
    if clause:
        cands.append(("%s/%s" % (clause, tail), "citing-clause"))
    for prefix in earlier:
        cands.append(("%s/%s" % (prefix, tail), "cited-earlier"))
    cands.append((tail, "top-level"))
    if para:
        cands.append(("/".join(p for p in (clause, para, tail) if p), "citing-paragraph"))
    for c, how in cands:
        if c in paths:
            return c, how
    suf = [p for p in paths if p.endswith("/" + tail) and numbered_path(p)
           and not re.search(r"(^|/)(prov|expl|def:[^/]*)(/|$)", p)]
    if len(set(suf)) == 1:
        return suf[0], "unique-suffix"
    return cands[0][0], "unresolved"


def site_refs(site, text, own=None):
    """All internal references at one site, in text order. Returns (refs,
    skipped). Each ref is dict(target, ds, form, occ, raw, context, at,
    sentence); form is 'article' (Article-only), 'pinpoint' (clause or
    paragraph of a named Article, including 'paragraph (a) of clause (1)
    thereof' after 'Article 59' in the same sentence) or 'bare' (of the
    citing section itself, including 'paragraph (c) of the aforesaid clause'
    after 'clause (1)'). occ numbers the Article citations exactly as the
    Article-level extractor does, so every Article-level reference is kept;
    a pinpoint replaces its Article-only reference with one reference per
    designated subdivision."""
    refs, skipped = [], []
    chains = list(pinpoints(text))
    by_article = {c["article_at"]: c for c in chains if c["tail"] == "article"}
    bounds = [0] + [m.end() for m in SENTENCE_END.finditer(text)]

    def sentence_of(off):
        return bounds[bisect.bisect_right(bounds, off) - 1]

    def ctx_of(a, b):
        return squash(text[max(0, a - 70):min(len(text), b + 70)])

    articles = []   # (offset, label) of internal Article citations
    occ = 0
    for m in REF.finditer(text):
        after = text[m.end():m.end() + 120]
        ma = EXTERNAL_AFTER.match(after)
        ext = squash(ma.group("inst")) if ma else None
        ctx = ctx_of(m.start(), m.end())
        chain = by_article.get(m.start())
        items = list(ITEM_RE.finditer(m.group(2)))
        for k, im in enumerate(items):
            lab = re.sub(r"[\s-]", "", im.group(1))
            occ += 1
            if ext:
                skipped.append({"site": site, "why": "external", "target": lab, "instrument": ext,
                                "raw": m.group(0), "context": ctx})
                continue
            articles.append((m.start() + im.start(), lab))
            own_pins = re.findall(r"\(\s*(\w{1,5})\s*\)", im.group(0)[len(im.group(1)):])
            seqs, raw = [], m.group(0)
            if own_pins:
                seqs = [own_pins]
            elif chain is not None and k == 0:
                seqs, raw = chain["seqs"], chain["chain"] + " of " + m.group(0)
                if len(items) > 1:
                    skipped.append({"site": site, "why": "pinpoint qualifies the first Article of a list "
                                    "(the others are cited whole)", "raw": raw, "context": ctx})
            at = chain["start"] if (chain is not None and k == 0) else m.start()
            if not seqs:
                refs.append({"site": site, "target": lab, "ds": [], "form": "article", "occ": occ,
                             "raw": m.group(0), "context": ctx, "at": at, "sentence": sentence_of(at),
                             "range": re.search(r"\bto\b", m.group(0)) is not None})
            for ds in seqs:
                refs.append({"site": site, "target": lab, "ds": ds, "form": "pinpoint", "occ": occ,
                             "raw": raw, "context": ctx, "at": at, "sentence": sentence_of(at),
                             "range": bool(chain and chain["range"])})
    last_clause = None   # (target, clause) of the latest chain naming a clause
    for c in chains:
        ctx = ctx_of(c["start"], c["end"])
        sent = sentence_of(c["start"])
        target, form, how, seqs = own, "bare", None, c["seqs"]
        if c["tail"] == "article":
            tgt = next((lab for off, lab in articles if off >= c["end"]), None)
            if seqs and is_clause_no(seqs[0][0]) and tgt:
                last_clause = (tgt, seqs[0][0])
            continue
        if c["tail"] == "thereof":
            prev = [lab for off, lab in articles if sent <= off < c["start"]]
            if not prev:
                skipped.append({"site": site, "why": "'thereof' with no Article earlier in the sentence",
                                "raw": c["chain"], "context": ctx})
                continue
            target, form, how = prev[-1], "pinpoint", "thereof"
        elif c["tail"] == "clause-anaphor":
            if last_clause is None:
                skipped.append({"site": site, "why": "'the aforesaid clause' with no clause cited before",
                                "raw": c["chain"], "context": ctx})
                continue
            target, how = last_clause[0], "aforesaid clause"
            form = "bare" if target == own else "pinpoint"
            seqs = [[last_clause[1]] + s for s in seqs]
        elif c["tail"] in ("anaphor", "other"):
            skipped.append({"site": site, "why": c["tail"], "raw": c["chain"], "context": ctx, "of": c["other"]})
            continue
        elif own is None:
            skipped.append({"site": site, "why": "bare reference outside a section with subdivisions",
                            "raw": c["chain"], "context": ctx})
            continue
        if seqs and is_clause_no(seqs[0][0]):
            last_clause = (target, seqs[0][0])
        raw = c["chain"] + {"this": " of this Article", "thereof": " thereof",
                            "clause-anaphor": " " + c.get("tail_text", "of the aforesaid clause")}.get(c["tail"], "")
        for ds in seqs:
            refs.append({"site": site, "target": target, "ds": ds, "form": form, "occ": None,
                         "raw": raw, "context": ctx, "at": c["start"], "sentence": sent,
                         "range": c["range"], "via": how})
    refs.sort(key=lambda r: (r["at"], r["occ"] or 0))
    return refs, skipped


def context_at(ctxs, off):
    """(clause, paragraph) open at a character offset of an Article's text."""
    i = bisect.bisect_right([c[0] for c in ctxs], off) - 1
    return (ctxs[i][1], ctxs[i][2]) if i >= 0 else (None, None)


# --------------------------------------------------------------------------
# NA body walk
# --------------------------------------------------------------------------
def parse_na(doc):
    pages, warns = load_na(doc)

    def footnote(pn, mark):
        return pages[pn]["fn"].get(mark)
    # CONTENTS pages: from the page carrying 'CONTENTS' up to the first
    # body page (the one carrying 'PREAMBLE').
    c0 = find_line(pages, lambda L: squash(L.text) == "CONTENTS")[0]
    pre = find_line(pages, lambda L: squash(L.text) == "PREAMBLE", c0)
    contents_lines = [L for pn in range(c0, pre[0]) for L in pages[pn]["body"]]
    contents, sched_contents = parse_contents(contents_lines, None)
    part_titles = dict(entries_part_title)
    entries_part_title.clear()

    # Body: stream of lines from the preamble to the end.
    stream = []
    for pn in range(pre[0], len(pages)):
        for L in pages[pn]["body"]:
            stream.append(L)
    # Locate Annex and Schedules.
    def idx(pred, start=0):
        for i in range(start, len(stream)):
            if pred(stream[i]):
                return i
        return None

    i_annex = idx(lambda L: re.fullmatch(r"\[?ANNEX", squash(L.text)) is not None)
    sched_idx = []
    for n, o in enumerate(ORDINALS, 1):
        j = idx(lambda L, o=o: re.fullmatch(r"\[?\*?%s SCHEDULE" % o, squash(L.text)) is not None, i_annex)
        sched_idx.append(j)

    # Articles
    heads = [(i, head_label(L)) for i, L in enumerate(stream[:i_annex]) if head_label(L)]
    articles = []
    for k, (i, lab) in enumerate(heads):
        j = heads[k + 1][0] if k + 1 < len(heads) else i_annex
        lines = stream[i:j]
        # Drop trailing Part / Chapter heading banners (bold lines immediately
        # before the next Article), while preserving interior bold table lines
        # such as Art. 51(3) and Art. 106(1) seat-allocation headers/totals.
        end_idx = len(lines)
        while end_idx > 1:
            L = lines[end_idx - 1]
            t = squash(L.text)
            is_bold_line = all(bold(s) or not s["text"].strip() for s in L.spans)
            is_banner = re.fullmatch(r"(PART [IVXL]+|CHAPTER\s.*|[-_]+)", t, re.I) is not None
            is_smallcaps_hdr = any(7.9 < s["size"] < 8.5 and s["text"].strip() for s in L.spans) and heading_like(L)
            if is_bold_line or is_banner or is_smallcaps_hdr:
                end_idx -= 1
            else:
                break
        keep = []
        for L in lines[:end_idx]:
            t = squash(L.text)
            if re.fullmatch(r"(PART [IVXL]+|CHAPTER\s.*|[-_]+)", t, re.I):
                continue
            # wrapped small-caps Chapter headings ("AND ELECTION COMMISSION"): all uppercase, no digits
            letters_only = re.sub(r"[^A-Za-z]", "", t)
            if L is not lines[0] and any(7.9 < s["size"] < 8.5 and s["text"].strip() for s in L.spans) \
                    and heading_like(L) and letters_only.isupper() and not re.search(r"\d", t):
                continue
            if re.fullmatch(r"\s*(\*\s*)+", t):
                keep.append(L)
                continue
            keep.append(L)
        old_text = join_lines(keep)
        old_text = re.sub(r"^[\[\s]*%s\s*\.\s*[-_]*\s*" % re.escape(lab), "", old_text)
        # first-line remainder (after the label) for subdivision detection
        first = re.sub(r"^[\[\s]*%s\s*\.\s*[-_]*\s*" % re.escape(lab), "", keep[0].text.strip())
        text, events, starts = text_and_events(keep, first, defs=(lab == "260"))
        if text != old_text:
            warns.append("Article %s: offset-tracked text differs from joined text" % lab)
        subs, ctxs, slog, dropped = assign_paths(events, footnote, "Article " + lab)
        articles.append({"label": lab, "page": lines[0].page, "y": lines[0].y,
                         "text": text, "subs": subs, "ctxs": ctxs, "sub_log": slog, "dropped": dropped,
                         "starts": starts})
    # Marginal notes (titles) for each article: note lines whose y falls
    # between this head and the next head on the same page.
    for k, a in enumerate(articles):
        pg = pages[a["page"]]
        nxt_y = 1e9
        if k + 1 < len(articles) and articles[k + 1]["page"] == a["page"]:
            nxt_y = articles[k + 1]["y"]
        ns = [L for L in pg["notes"] if a["y"] - 4 <= L.y < nxt_y - 2 and any(bold(s) for s in L.spans)]
        a["marginal_note"] = squash(" ".join(L.text for L in ns))

    annex_lines = stream[i_annex:sched_idx[0]]
    sched_lines = {}
    bounds = [j for j in sched_idx if j is not None] + [len(stream)]
    for n, j in enumerate(sched_idx, 1):
        if j is None:
            continue
        nxt = min(b for b in bounds if b > j)
        sched_lines[n] = stream[j:nxt]
    return {"pages": pages, "warns": warns, "contents": contents,
            "sched_contents": sched_contents, "part_titles": part_titles,
            "articles": articles, "annex": annex_lines, "schedules": sched_lines, "footnote": footnote,
            "preamble": stream[:heads[0][0]], "stream": stream, "heads": heads}


# --------------------------------------------------------------------------
# Schedules
# --------------------------------------------------------------------------
SMALL_WORDS = {"of", "or", "and", "the", "a", "to", "in"}


def heading_like(L):
    """Third/Fifth Schedule headings are set in caps or small caps."""
    t = L.text.strip()
    letters = re.sub(r"[^A-Za-z]", "", t)
    if not letters or len(t) > 70:
        return False
    return any(7.9 < s["size"] < 8.5 and s["text"].strip() for s in L.spans) or letters.isupper()


def heading_label(lines):
    words = squash(re.sub(r"[\[\].]", " ", " ".join(L.text for L in lines))).lower().split()
    out = [w if (i and w in SMALL_WORDS) else w[:1].upper() + w[1:] for i, w in enumerate(words)]
    return " ".join(out).replace("-general", "-General")


def omitted_entries(note):
    """Entry numbers a Schedule footnote says were omitted or repealed:
    'Entry "21" omitted', 'Entries 33, 38 and 40 omitted', 'Entries 6 and 7
    shall stand repealed'. A note omitting a whole list yields nothing."""
    n = squash(norm(note))
    m = re.match(r'^Entr(?:y|ies)\s+((?:"?\d+"?\s*(?:,|and|to)?\s*)+)', n)
    if not m or not re.search(r"\b(omitted|repealed)\b", n):
        return [], None
    nums = re.findall(r"\d+|\bto\b", m.group(1))
    out = []
    for i, x in enumerate(nums):
        if x == "to":
            continue
        if i >= 2 and nums[i - 1] == "to":
            out.extend(str(v) for v in range(int(nums[i - 2]) + 1, int(x) + 1))
        else:
            out.append(x)
    status = "repealed" if "repealed" in n and "omitted" not in n else "omitted"
    return out, status


def parse_schedule(n, lines, footnote=None):
    """Split a Schedule into labelled entries. Labels restart per Schedule;
    Parts, Roman-numbered groups (First Schedule) and court headings (Fifth
    Schedule) qualify them. The Third Schedule is split at each oath heading
    (the caps / small-caps lines above its '[Article ...]' authority line).
    An elision row whose footnote names omitted or repealed entries ('Entry
    "21" omitted ...') becomes an entry with that status."""
    lines = lines[1:]
    elisions = sum(1 for L in lines if re.fullmatch(r"\[?\s*(\*\s*)+\]?", squash(L.text)))
    body = [L for L in lines if not re.fullmatch(r"\[?\s*(\*\s*)+\]?", squash(L.text))]
    if n == 3:
        starts = []
        for i, L in enumerate(body):
            if re.match(r"^\[\s*Articles?\b", squash(L.text), re.I):
                j = i
                while j - 1 >= 0 and heading_like(body[j - 1]) and not DASHES.match(body[j - 1].text) \
                        and squash(body[j - 1].text) not in ("THIRD SCHEDULE",):
                    j -= 1
                starts.append((j, i))
        entries = []
        for k, (j, i) in enumerate(starts):
            end = starts[k + 1][0] if k + 1 < len(starts) else len(body)
            entries.append({"label": heading_label(body[j:i]), "lines": body[j:end]})
        return body[:starts[0][0]] if starts else body, entries, elisions
    title_lines, entries = [], []
    part = group = None
    cur = None
    for L in lines:
        t = squash(L.text)
        if re.fullmatch(r"\[?\s*(\*\s*)+\]?", t):
            for mk in L.marks:
                note = footnote(L.page, mk) if footnote else None
                nums, status = omitted_entries(note or "")
                pieces = [p_ for p_ in (part, group if n in (1, 5) else None) if p_]
                for num in nums:
                    if any(e_["label"] == ".".join(pieces + [num]) for e_ in entries):
                        continue
                    entries.append({"label": ".".join(pieces + [num]), "lines": [L], "status": status,
                                    "note": note, "footnote": "p%d n%s" % (L.page + 1, mk)})
                    cur = None
            continue
        mp = re.fullmatch(r"PART ([IVX]+)", t)
        if mp:
            part, group, cur = mp.group(1), None, None
            continue
        if n == 5 and heading_like(L) and re.search(r"COU[Rr]T", t):
            group = "HC" if "HIGH" in t.upper() else "FCC-SC"
            cur = None
            continue
        if n == 5 and group == "FCC-SC" and cur is None and re.fullmatch(r"(AND|THE SUP.*COU[Rr]T\]?)", t):
            continue
        if n == 1:
            mg = re.fullmatch(r"\[?\s*([IVX]+)\.\s+([A-Z][^.]*)", t)
            if mg and len(t) < 60:
                group = mg.group(1)
                cur = {"label": "%s.%s" % (part, group), "lines": [L], "unnumbered": True}
                entries.append(cur)
                continue
        me = re.match(r"^\[?\s*\[?(\d{1,2})\]?\s*\.\s*\]?\s+\S", t)
        if me:
            num = me.group(1)
            if cur is not None and cur.get("unnumbered"):
                # the group heading introduces numbered entries: not an entry
                entries.pop()
                title_lines.extend(cur["lines"])
            pieces = [p_ for p_ in (part, group if n in (1, 5) else None) if p_]
            cur = {"label": ".".join(pieces + [num]), "lines": [L]}
            entries.append(cur)
            continue
        if cur is None:
            title_lines.append(L)
        else:
            cur["lines"].append(L)
    return title_lines, entries, elisions


# --------------------------------------------------------------------------
# Pakistan Code (cross-check only)
# --------------------------------------------------------------------------
def pc_head_label(L):
    """Pakistan Code headings read 'N. Title.' inline, indented; the label or
    the title is bold (Article 1's label is not; Article 185 prints '185,')."""
    if L.x < 95:
        return None
    nb = [s for s in L.spans if s["text"].strip() and not re.fullmatch(r"\s*\[\s*", s["text"])]
    if not nb or not any(bold(s) for s in nb[:2]):
        return None
    m = re.match(r"^\s*\[?\s*(%s)\s*[.,]\s*(\S)" % LABEL, norm(L.text))
    if not m:
        return None
    return m.group(1)


def parse_pc(doc):
    stream = []
    for pn in range(doc.page_count):
        page = doc[pn]
        rl = []
        for bb, sp in raw_lines(page):
            keep = [s for s in sp if s["size"] >= 9.5]
            if any(s["text"].strip() for s in keep):
                rl.append((bb, keep))
        for L in merge_rows(rl, pn):
            if re.fullmatch(r"Page \d+ of \d+", squash(L.text)):
                continue
            stream.append(L)
    i_c = next(i for i, L in enumerate(stream) if squash(L.text) == "CONTENTS")
    i_pre = next(i for i, L in enumerate(stream) if squash(L.text).upper() == "PREAMBLE" and i > i_c)
    contents, sched = parse_contents(stream[i_c + 1:i_pre], None)
    entries_part_title.clear()
    i_annex = next(i for i, L in enumerate(stream) if i > i_pre and re.fullmatch(r"\[?\s*ANNEX", squash(L.text)))
    heads = []
    for i in range(i_pre, i_annex):
        L = stream[i]
        lab = head_label(L) or pc_head_label(L)
        if lab:
            heads.append((i, lab))
    arts = []
    for k, (i, lab) in enumerate(heads):
        j = heads[k + 1][0] if k + 1 < len(heads) else i_annex
        span_lines = stream[i:j]
        pieces, page_starts, cur_len = [], [], 0
        for idx_l, L in enumerate(span_lines):
            piece = squash(L.text)
            if idx_l == 0:
                piece = re.sub(r"^\[?\s*%s\s*[.,]\s*" % re.escape(lab), "", piece)
            page_starts.append((cur_len, L.page))
            pieces.append(piece)
            cur_len += len(piece) + 1
        text = " ".join(pieces)
        arts.append({"label": lab, "text": text, "page": stream[i].page, "starts": page_starts})
    return contents, sched, arts


# --------------------------------------------------------------------------
# Assembly
# --------------------------------------------------------------------------
OMIT_TEXT = re.compile(r"^\[?[^\]]*\]?\s*(Omitted|Repealed|It cease)\b|^[\s\[\]*]*$", re.I)


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        h.update(f.read())
    return h.hexdigest()


def lean_str(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def term_of(raw):
    return squash(re.sub(r"[\[\]]", "", raw))


DEF_RE = re.compile(
    r'"([^"]{1,80})"\s*,?\s*(?:in relation to\b|means\b|includes\b|has the same meaning\b|does not include\b|shall include\b)')


def defs_of(text):
    out = []
    for m in DEF_RE.finditer(text):
        t = term_of(m.group(1))
        if t and t not in out:
            out.append(t)
    return out


def body_omission(text):
    """Classify the body text of an Article as an omission notice."""
    t = text.strip()
    if not t or re.fullmatch(r"[\s\[\]*]*", t):
        return "elided"
    if re.match(r"^\[[^\]]{1,120}\]\s*(Omitted)\b", t):
        return "omitted"
    if re.match(r"^\[[^\]]{1,120}\]\s*(Repealed)\b", t):
        return "repealed"
    if re.match(r"^\[[^\]]{1,120}\]\s*It cease", t):
        return "ceased"
    if re.fullmatch(r"[^\[\]]{1,80}\]", t) and not re.search(r"\b(shall|may|is|are|be|means)\b", t):
        return "title-only"
    return None


# Every fault the checks report, hand-verified against both official PDFs
# (NA = National Assembly 27th-Amendment edition, PC = Pakistan Code). A
# fault without a verdict here stops the generator, so a parser change that
# moves the fault lists must be re-verified by hand.
FAULT_VERDICTS = {
    ("omitted_section", "body:267B", "152A", ""): (
        "genuine, deliberate",
        "Art. 267B (NA p192, PC p134): 'For removal of doubt it is hereby declared that Article 152A omitted "
        "and Articles 179 and 195 substituted by the Constitution (Seventeenth Amendment) Act, 2003 ... shall be "
        "deemed always to have been so omitted and substituted.' A saving clause about the omission itself; "
        "Art. 152A prints only '[National Security Council.] Omitted by the Constitution (Seventeenth Amdt.) "
        "Act, 2003' in both editions."),
    ("missing_sub", "body:203H", "203B", "1"): (
        "genuine, stale cross-reference",
        "Art. 203H(2) (NA p145, PC p102): 'All proceedings under clause (1) of Article 203B of the Constitution "
        "that may be pending before any High Court immediately before the commencement of this Chapter shall "
        "stand transferred to the Court'. Art. 203B (NA p137, PC p97) is the Chapter 3A definitions Article "
        "with no numbered clauses: 'In this Chapter, unless there is anything repugnant in the subject or "
        "context,- (a) ... (b) ... (bb) ... (c) ... [* * *]'. The citation points at the pre-1980 Article 203B "
        "(Shariat Benches of High Courts), which the Chapter substituted by P.O. No. 1 of 1980 replaced; both "
        "editions print it unchanged."),
    ("missing_sub", "body:271", "51", "2A"): (
        "genuine, stale cross-reference (spent transitional provision)",
        "Art. 271(1)(a)(ii) and Art. 271(1)(b) (NA p199-200, PC p139): 'the persons to be elected ... to "
        "fill the seats referred to in clause (2A) of Article 51' and '[, or to be elected to the additional "
        "seats referred to in clause (2A) of Article 51,]'. Art. 51 (NA p48-50, PC p33-34) prints no clause (2A) "
        "in either edition: NA prints (1), (2), (3), an elision row for the expired (3A), (4), (5), (6); PC "
        "prints (1), (2), (3), (3A), (4), (5), (6) (Art. 51 was substituted by the "
        "Eighteenth Amdt., s. 16, w.e.f. 21 August 2002). Art. 271 concerns the first National Assembly."),
    ("omitted_sub", "body:59", "59", "1/b"): (
        "genuine, deliberate",
        "Art. 59(3A) (NA p55, PC p38): '[(3A) Notwithstanding the omission of paragraph (b) of clause (1) and the "
        "omission of paragraph (b) of clause (3), the existing members of the Senate from the Federally "
        "Administered Tribal Areas shall continue till expiry of their respective terms ...'. Art. 59(1)(b) is "
        "an elision row in both editions: NA p53 footnote 4 'Paragraph (b) omitted ibid.' (Twenty-fifth Amdt., "
        "2018, s. 4); PC p37 '(b) [* * *]' (footnote: 'Subs. and omitted by the Constitution (Twenty-fifth "
        "Amendment) Act, 2018')."),
    ("omitted_sub", "body:59", "59", "3/b"): (
        "genuine, deliberate",
        "Same clause (3A) (NA p55, PC p38) names the omission of paragraph (b) of clause (3). Art. 59(3)(b) is an "
        "elision row in both editions: NA p54 footnote 1 'Paragraph (b) omitted by the Constitution "
        "(Twenty-fifth Amdt.) Act, 2018 (37 of 2018), s. 4.'; PC p37 '(b) [* * * * * * *]'."),
    ("omitted_sub", "body:183", "183", "3"): (
        "genuine, dangling reference left by the Twenty-seventh Amendment",
        "Art. 183(1) (NA p126, PC p90): 'The permanent seat of the Supreme Court shall, subject to clause (3), "
        "be at Islamabad.' Clause (3) is omitted: NA p126 prints an elision row with footnote 2 'Clause (3) "
        "omitted ibid.,' where ibid. is footnote 1, the Constitution (Twenty-Seventh Amdt.) Act, 2025 (32 of "
        "2025); PC p90 prints '(3)[* * * * * * *]' with footnote 'Subs. and omitted by the Constitution "
        "(Twenty-seventh Amendment) Act, 2025 (Act No. XXXII of 2025), ss. 28-30'. The amendment omitted "
        "clause (3) but left the cross-reference to it in clause (1)."),
    ("omitted_sub", "body:272", "59", "1/b"): (
        "genuine, stale cross-reference (spent transitional provision)",
        "Art. 272(a) (NA p201, PC p140): 'the provisions of Article 59 shall have effect as if, in paragraph "
        "(a) of clause (1) thereof, for the word \"fourteen\" the word \"ten\" and in paragraph (b) of that "
        "clause for the word \"five\" the word \"three\", were substituted'. 'that clause' is clause (1) of "
        "Article 59, whose paragraph (b) the Twenty-fifth Amdt., 2018, s. 4 omitted (NA p53 footnote 4; PC p37). "
        "Art. 272 concerns the first Senate."),
}

FAULT_EXPECTED_COUNTS = {
    ("omitted_section", "body:267B", "152A", ""): 1,
    ("missing_sub", "body:203H", "203B", "1"): 1,
    ("missing_sub", "body:271", "51", "2A"): 2,
    ("omitted_sub", "body:59", "59", "1/b"): 1,
    ("omitted_sub", "body:59", "59", "3/b"): 1,
    ("omitted_sub", "body:183", "183", "3"): 1,
    ("omitted_sub", "body:272", "59", "1/b"): 1,
}


# Lean Status for each CONTENTS status. "[Cease to inforce.]" (Article 96A)
# has no Status of its own: it is no longer in force, like a repeal.
LEAN_STATUS = {"active": "inForce", "omitted": "omitted", "repealed": "repealed",
               "ceased": "repealed", "void": "repealed"}

CONVENTIONS = {
    "ctx": "body for Articles (Preamble refs use site 'frontmatter'); annex for the Objectives "
           "Resolution; schN for the Nth Schedule. Each Schedule has a 'Schedule' section for its "
           "heading and authority note, followed by its entries.",
    "status": "Section status inForce / omitted / repealed from CONTENTS ([Omitted.] -> omitted; "
              "[Repealed.] and [Cease to inforce.] -> repealed; contents_status keeps the printed word). "
              "A whole Article is non-inForce only where the body also prints just an omission notice, a "
              "bare bracketed title or an elision row. Schedule entries named by an elision row's footnote "
              "('Entries 33, 38 and 40 omitted') are listed with that status.",
    "subs": "Hierarchical paths: clause '2A'; paragraph '2/a' (or 'a' in an Article with no numbered "
            "clauses); sub-paragraph '2/a/i' (or '2/i' when the clause lists sub-paragraphs directly); "
            "a lettered list inside a sub-paragraph '2/a/i/a'; proviso '<parent>/prov', Explanation "
            "'<parent>/expl' (parent read from indentation, see assign_paths); items inside a proviso, "
            "Explanation or definition sit under it ('1/l/prov/i', 'def:Judge/a'); Article 260 "
            "definitions are 'def:term'. Several provisos or Explanations share a path; only numbered "
            "paths must be unique. A leading '(l)' printed with the letter l is read as clause (1) when "
            "clause (2) follows (Articles 198, 206).",
    "sub_status": "An elision row ('* * * * * * *') carries a footnote marker; when the footnote names "
                  "subdivisions ('Clause (3) omitted', 'Proviso and clause (2A) omitted', 'Sub-paragraphs "
                  "(iii) and (iv) omitted', 'Proviso and Explanation shall stand repealed', 'The definition "
                  "of expression \"consultation\" omitted') each becomes an entry with status omitted or "
                  "repealed, under the clause/paragraph open at the row. An omitted numbered designation "
                  "the in-force text reuses (Article 1(2)(c) relettered '[(c)]') is not listed; see "
                  "subdivision_log. Footnotes omitting words only are ignored.",
    "refs": "Three forms. 'article': an Article citation with no pinpoint (targetSub ''). 'pinpoint': "
            "'clause (3) of Article 184', 'paragraph (a) of clause (1) of Article 199', 'clauses (1) and "
            "(2) of Article 63', 'Article 199(1)(a)': one ref per designated subdivision, replacing the "
            "Article-only ref, so every Article citation of the Article-level extractor is kept "
            "(occ numbers them per site). 'bare': 'clause (1)', 'paragraph (b) of clause (3)', "
            "'sub-paragraph (i) of paragraph (a) of clause (2)' with no Article named, or 'of this "
            "Article': targetLabel is the citing Article.",
    "resolution": "A chain that starts with a clause number is explicit ('2/a'). Otherwise the designators "
                  "resolve, in order, under the clause open at the citation (bare refs only), at top level, "
                  "under the paragraph open at the citation (bare refs only), or to the one numbered path of "
                  "the target ending with them outside provisos and definitions ('unique-suffix'). If none "
                  "exists the first candidate is kept and reported as a missing subdivision.",
    "skipped": "Not references to a subdivision of this Constitution and listed under skipped_references: "
               "anaphoric chains ('paragraph (c) of the aforesaid clause', '... thereof'), chains of another "
               "instrument ('of the Constitution (Eighteenth Amendment) Act'), 'Article N of <another "
               "instrument>', and bare chains outside the body Articles. 'this clause', 'the said clause' "
               "and other un-designated mentions are not citations.",
    "ranges": "'Articles 8 to 28' and 'clauses (2) to (8) of Article 53' record the two cited endpoints, "
              "not the designations between them (range=true on the ref).",
    "pos": "secPos: index of the body Article with that label in sections (body labels are unique), or "
           "sections.length when absent. subPos: index of the first inForce entry with that path in the "
           "target's subs, else the first entry, else subs.length. The Lean checkers fall back to a full "
           "scan when a position does not match, so positions are hints, not evidence.",
    "omitted_ref_sites": "Refs are extracted only from in-force sections; omission notes are editorial, "
                         "not operative text.",
}

OUT_TEXTS = os.path.join(ROOT, "src-data", "constitution", "section-texts.json")

_PC_DES = re.compile(r"(?<![\w(])\[?\((\d{1,2}[A-Z]{0,2}|[a-z]{1,4})\)\]?")


def pc_designations(text):
    """Subdivision designations printed in a Pakistan Code Article text:
    (live, elided). Citations ('clause (2) of Article 48', 'Article
    199(1)(a)') are masked first; a designation followed by an elision
    ('(9) [* * *]', '[(3A) * * *]') is elided."""
    mask = [False] * len(text)
    for rx in (CHAIN, REF):
        for m in rx.finditer(text):
            for i in range(m.start(), m.end()):
                mask[i] = True
    live, dead = [], []
    for m in _PC_DES.finditer(text):
        if mask[m.start(1)]:
            continue
        before = text[max(0, m.start() - 12):m.start()]
        if re.search(r"(?:\band|\bor|,|\bto)\s*\[?$", before) and re.search(r"\)\s*\]?\s*$", before):
            continue          # the tail of a citation list "(1) and (2)"
        if re.match(r"\s*\]?\s*\[?\s*(\*\s*){3,}\]?\s*(?:$|\[?\(|[A-Z]{3,})", text[m.end():]):
            dead.append(m.group(1))
        else:
            live.append(m.group(1))
    return sorted(live), sorted(dead)


def pc_context_and_page(pcs, raw, nth=0):
    """The Pakistan Code wording and physical 1-based page around the nth occurrence of raw."""
    text = pcs["text"]
    probe = squash(raw)[:40]
    start = 0
    pos = -1
    for _ in range(nth + 1):
        pos = text.find(probe, start)
        if pos < 0:
            break
        start = pos + max(1, len(probe))
    if pos < 0:
        return None, pcs["page"] + 1
    ctx = squash(text[max(0, pos - 70):pos + len(raw) + 70])
    starts = pcs.get("starts") or []
    pgs = [pg for off, pg in starts if off <= pos]
    page = (pgs[-1] + 1) if pgs else (pcs["page"] + 1)
    return ctx, page


def verify_manifest_digests(na_path, pc_path):
    """Fail-closed SHA-256 verification of NA and PC PDFs against src-data/constitution/manifest.json."""
    manifest_path = os.path.join(SRC, "manifest.json")
    if not os.path.isfile(manifest_path):
        sys.exit("Missing Constitution manifest: %s" % manifest_path)
    m = json.load(open(manifest_path, encoding="utf-8"))
    expected = {
        os.path.basename(d["pdf_file"]): d["sha256"]
        for d in m.get("documents", [])
        if d.get("pdf_file") and d.get("sha256")
    }
    for name, path in ((NA_PDF, na_path), (PC_PDF, pc_path)):
        if name not in expected:
            sys.exit("Constitution manifest %s missing SHA-256 entry for %s" % (manifest_path, name))
        if not os.path.isfile(path):
            sys.exit("Missing Constitution PDF: %s" % path)
        actual = sha256(path)
        if actual != expected[name]:
            sys.exit("SHA-256 mismatch for %s: expected %s (manifest.json), got %s" % (name, expected[name], actual))


def main():
    na_path = os.path.join(SRC, NA_PDF)
    pc_path = os.path.join(SRC, PC_PDF)
    verify_manifest_digests(na_path, pc_path)
    na_doc = fitz.open(na_path)
    na = parse_na(na_doc)
    contents = na["contents"]
    arts = {a["label"]: a for a in na["articles"]}
    body_order = [a["label"] for a in na["articles"]]
    stream, heads = na["stream"], na["heads"]
    head_pos = {lab: i for i, lab in heads}

    # ---------------- reconciliation: CONTENTS vs body ----------------
    recon = {"contents_entries": len(contents), "body_headings": len(body_order),
             "in_contents_not_body": [], "in_body_not_contents": [],
             "order_agrees": None, "status_disagreements": [],
             "recovered_from_elision": []}
    cl = [e["label"] for e in contents]
    recon["in_body_not_contents"] = [x for x in body_order if x not in cl]
    for k, e in enumerate(contents):
        lab = e["label"]
        if lab in arts:
            continue
        # An Article listed in CONTENTS but printed without a heading: accept it
        # only as an omitted Article, and only if the body prints an elision
        # row between its neighbours and that page's footnotes name it.
        prev = next((c["label"] for c in reversed(contents[:k]) if c["label"] in head_pos), None)
        nxt = next((c["label"] for c in contents[k + 1:] if c["label"] in head_pos), None)
        evidence = None
        if e["status"] != "active" and prev and nxt:
            for L in stream[head_pos[prev]:head_pos[nxt]]:
                if re.fullmatch(r"\[?\s*(\*\s*){3,}\]?", squash(L.text)):
                    foot = squash(" ".join(F.text for F in na["pages"][L.page]["foot"]))
                    m = re.search(r"(\d+)\s*(Article %s\b.*?)(?=\s\d+\s*[A-Z][a-z]|$)" % re.escape(lab), foot)
                    if m:
                        evidence = {"page_index": L.page, "pdf_page_number": L.page + 1,
                                    "elision_row": squash(L.text), "footnote_number": m.group(1),
                                    "footnote": squash(m.group(2))}
                        break
        if evidence:
            recon["recovered_from_elision"].append(dict(label=lab, **evidence))
            arts[lab] = {"label": lab, "page": evidence["page_index"], "text": "",
                         "subs": [], "marginal_note": "", "elision": evidence}
        else:
            recon["in_contents_not_body"].append(lab)
    order = [e["label"] for e in contents if e["label"] in arts]
    recon["order_agrees"] = [x for x in order if x in body_order] == body_order

    sections = []   # dicts with ctx,label,status,subs + metadata
    for e in contents:
        lab = e["label"]
        if lab not in arts:
            continue
        a = arts[lab]
        bstat = body_omission(a["text"])
        cstat = e["status"]
        omitted = cstat != "active"
        if (bstat is not None) != omitted:
            recon["status_disagreements"].append({"label": lab, "contents": cstat, "body": bstat,
                                                  "text": a["text"][:200]})
        sections.append({
            "ctx": "body", "label": lab, "status": LEAN_STATUS[cstat],
            "subs": [] if omitted else list(a["subs"]),
            "title": e["title"], "marginal_note": a.get("marginal_note", ""),
            "part": e["part"], "part_title": na["part_titles"].get(e["part"]),
            "chapter": e["chapter"],
            "fundamental_right": e["part"] == "II" and (e["chapter"] or "").startswith("1."),
            "contents_status": cstat, "body_status": bstat,
            "pdf_page_index": a["page"],
            "omission_note": a["text"] if omitted else None,
            "text": a["text"] if not omitted else "",
            "ctxs": a.get("ctxs", []), "sub_log": a.get("sub_log", []), "dropped": a.get("dropped", []),
            "starts": a.get("starts", []),
        })

    # Definitions (Article 260): the definition events of its text
    a260 = next(x for x in sections if x["label"] == "260")
    defs = defs_of(a260["text"])
    def_subs = [u["path"][4:] for u in a260["subs"] if u["path"].startswith("def:") and "/" not in u["path"] and u["status"] == "inForce"]
    assert def_subs == defs, ("Article 260 definition events disagree with defs_of", def_subs, defs)

    # ---------------- Annex ----------------
    annex_text = join_lines(na["annex"][1:])
    sections.append({"ctx": "annex", "label": "Objectives Resolution", "status": "inForce",
                     "subs": [], "title": "The Objectives Resolution", "text": annex_text,
                     "pdf_page_index": na["annex"][0].page})

    # ---------------- Schedules ----------------
    sched_summary = []
    for sc in na["sched_contents"]:
        n = sc["n"]
        omitted = sc["title"].lower().startswith("[omitted")
        lines = na["schedules"].get(n)
        if lines is None:
            # Sixth and Seventh Schedules: the body prints one omission line
            # each after the Fifth Schedule ("[Sixh Schedule] omitted.").
            note = None
            for L in na["schedules"].get(5, []):
                if re.search(r"\[(%s) Schedule\]\s*omitted" % ("Sixh|Sixth" if n == 6 else "Seventh"),
                             squash(L.text), re.I):
                    note = squash(L.text)
            sections.append({"ctx": "sch%d" % n, "label": "Schedule", "status": "omitted", "subs": [],
                             "title": sc["title"], "text": "", "omission_note": note})
            sched_summary.append({"n": n, "omitted": True, "contents_title": sc["title"],
                                  "body_omission_line": note, "entries": 0})
            continue
        if n == 5:
            lines = [L for L in lines if not re.search(r"\[(Sixh|Sixth|Seventh) Schedule\]", squash(L.text))]
        title_lines, entries, elisions = parse_schedule(n, lines, na["footnote"])
        sections.append({"ctx": "sch%d" % n, "label": "Schedule", "status": "omitted" if omitted else "inForce",
                         "subs": [], "title": sc["title"], "text": join_lines(title_lines),
                         "pdf_page_index": lines[0].page})
        for en in entries:
            st = en.get("status")
            if st:
                sections.append({"ctx": "sch%d" % n, "label": en["label"], "status": st, "subs": [],
                                 "text": "", "omission_note": en["note"], "footnote": en["footnote"],
                                 "pdf_page_index": en["lines"][0].page})
                continue
            subs, ctxs, slog = [], [], []
            if n in (2, 5):
                txt, events, _ = text_and_events(en["lines"], None)
                subs, ctxs, slog, _ = assign_paths(events, na["footnote"], "sch%d:%s" % (n, en["label"]))
            else:
                txt = join_lines(en["lines"])
                if n == 3:
                    # Normalize NA small-caps oath authority brackets ("[ArTIClES 175D, 178 AND 194]")
                    # so Article citations inside the authority header are captured cleanly.
                    txt = re.sub(
                        r"\[\s*Articles?\b([^\]]*)\]",
                        lambda m: "[" + ("Articles" if m.group(0).lower().lstrip("[ ").startswith("articles") else "Article")
                        + re.sub(r"\bAND\b", "and", m.group(1)) + "]",
                        txt,
                        flags=re.I,
                    )
            sections.append({"ctx": "sch%d" % n, "label": en["label"], "status": "inForce",
                             "subs": subs, "ctxs": ctxs, "sub_log": slog,
                             "text": txt, "pdf_page_index": en["lines"][0].page})
        sched_summary.append({"n": n, "omitted": omitted, "contents_title": sc["title"],
                              "entries": len(entries), "elision_rows": elisions,
                              "omitted_entries": [en["label"] for en in entries if en.get("status")],
                              "labels": [en["label"] for en in entries]})

    # ---------------- Pakistan Code: designations for NA omissions ----------------
    # Where an NA footnote names an omitted designation that the in-force
    # text still prints (Article 207: "Clause (3) omitted" under the elision
    # row that follows paragraph (b) of the in-force clause (3)), adopt the
    # one designation the Pakistan Code prints as elided in that Article
    # ("(c) [* * *]"), under the clause open at the NA elision row.
    pc_doc = fitz.open(pc_path)
    pc_contents, pc_sched, pc_arts = parse_pc(pc_doc)
    pc_by = {a["label"]: a for a in pc_arts}
    for x in sections:
        if x["ctx"] != "body" or not x.get("dropped"):
            continue
        have = {u["path"].split("/")[-1] for u in x["subs"] if u["status"] != "inForce"}
        pc_dead = [t for t in pc_designations(pc_by[x["label"]]["text"])[1] if t not in have] \
            if x["label"] in pc_by else []
        for dr in x["dropped"]:
            if len(pc_dead) != 1:
                x["sub_log"].append("Article %s: no single Pakistan Code elided designation for the dropped "
                                    "omitted %s" % (x["label"], dr["path"]))
                continue
            tok, (clause, para) = pc_dead[0], dr["at"]
            path = tok if is_clause_no(tok) else (_join(clause, para, tok) if (is_roman(tok) and para)
                                                  else _join(clause, tok))
            if any(u["path"] == path for u in x["subs"]):
                continue
            kind = "clause" if is_clause_no(tok) else ("sub-paragraph" if (is_roman(tok) and para) else "paragraph")
            new = dict(dr, path=path, kind=kind, designation_source="Pakistan Code",
                       note=dr["note"] + " [NA footnote designation conflicts with the in-force text; the "
                                         "Pakistan Code prints (%s) as elided here]" % tok)
            k = max([i for i, u in enumerate(x["subs"]) if u["off"] <= dr["off"]], default=-1) + 1
            x["subs"].insert(k, new)
            x["sub_log"].append("Article %s: omitted %s adopted from the Pakistan Code ('(%s) [* * *]') for the "
                                "NA elision row whose footnote reads %r" % (x["label"], path, tok, dr["note"]))

    # ---------------- internal references ----------------
    index_of = {}
    for i, sct in enumerate(sections):
        if sct["ctx"] == "body":
            index_of.setdefault(sct["label"], i)
    refs, skipped = [], []
    pre_text = join_lines(na["preamble"])
    sites = [("frontmatter", pre_text, None, None, None)] + [
        ("%s:%s" % (x["ctx"], x["label"]), x["text"], x["label"] if (x["ctx"] == "body" or x["subs"]) else None,
         x, i) for i, x in enumerate(sections) if x["status"] == "inForce"]
    for site, text, own, x, xi in sites:
        rs, sk = site_refs(site, text, own)
        skipped += sk
        resolved = []    # (sentence, path) of this site's own subdivisions cited so far
        for r in rs:
            if r["form"] == "bare":
                pos = xi     # the citing section itself (Schedule entries reuse body labels)
            else:
                pos = index_of.get(r["target"], len(sections))
            tsec = sections[pos] if pos < len(sections) else None
            sub, how = "", None
            if r["ds"]:
                paths = [u["path"] for u in tsec["subs"]] if tsec else []
                if r["form"] == "bare":
                    clause, para = context_at(x.get("ctxs", []), r["at"])
                    earlier = [p_ for s_, p_ in reversed(resolved) if s_ == r["sentence"]]
                    sub, how = resolve_sub(paths, r["ds"], clause, para, earlier)
                    if how != "unresolved":
                        resolved.append((r["sentence"], sub))
                else:
                    sub, how = resolve_sub(paths, r["ds"])
                if r.get("via"):
                    how = "%s (%s)" % (how, r["via"])
            subpos = len(tsec["subs"]) if tsec else 0
            if sub and tsec:
                hits = [k for k, u in enumerate(tsec["subs"]) if u["path"] == sub]
                live = [k for k in hits if tsec["subs"][k]["status"] == "inForce"]
                subpos = (live or hits or [len(tsec["subs"])])[0]
            st_ = [pg for o, pg in (x.get("starts") or []) if o <= r["at"]] if x else []
            target_ctx = r["site"].split(":", 1)[0] if r["form"] == "bare" else "body"
            refs.append(dict(r, targetCtx=target_ctx, targetLabel=r["target"], targetSub=sub, secPos=pos, subPos=subpos,
                             resolution=how, NA_pdf_page=(st_[-1] + 1) if st_ else None))
    for r in refs:
        for k in ("ds", "at", "target", "sentence", "via"):
            r.pop(k, None)

    # Python mirror of the Lean checkers in PkLaw/Basic.lean (the kernel
    # re-checks every list in PkLaw/Constitution.lean).
    def sec_matches(x, r):
        return (not r["targetCtx"] or x["ctx"] == r["targetCtx"]) and x["label"] == r["targetLabel"]

    def active_matches(r):
        return [x for x in sections if sec_matches(x, r) and x["status"] == "inForce"]

    def has_sec(r):
        return any(sec_matches(x, r) for x in sections)

    def sub_status(r):
        acts = active_matches(r)
        st = [u["status"] for x in acts for u in x["subs"] if u["path"] == r["targetSub"]]
        return "missing" if not st else ("inForce" if "inForce" in st else st[0])

    missing_sec = [r for r in refs if not has_sec(r)]
    omitted_sec = [r for r in refs if has_sec(r) and not active_matches(r)]
    sub_refs = [r for r in refs if r["targetSub"] and active_matches(r)]
    missing_sub = [r for r in sub_refs if sub_status(r) == "missing"]
    omitted_sub = [r for r in sub_refs if sub_status(r) in ("omitted", "repealed")]

    # ---------------- Pakistan Code cross-check ----------------
    pcl = [e["label"] for e in pc_contents]
    pbl = [a["label"] for a in pc_arts]
    na_labels = [x["label"] for x in sections if x["ctx"] == "body"]
    na_status = {x["label"]: x["status"] != "inForce" for x in sections if x["ctx"] == "body"}
    pc_status = {e["label"]: e["status"] != "active" for e in pc_contents}
    na_by = {x["label"]: x for x in sections if x["ctx"] == "body"}

    def sig(rs):
        """Citation signature: target ('self' for bare) and the designators
        as printed, before resolution against the target's subdivisions."""
        out = []
        for r in rs:
            out.append(("self" if r["form"] == "bare" else r["target"], "/".join(r["ds"])))
        return sorted(out)

    na_sig, pc_sig = {}, {}
    for lab in na_labels:
        if na_status[lab]:
            continue
        na_sig[lab] = sig(site_refs("body:" + lab, na_by[lab]["text"], lab)[0])
        if lab in pc_by:
            pc_sig[lab] = sig(site_refs("body:" + lab, pc_by[lab]["text"], lab)[0])
    ref_diffs = []
    for lab in na_sig:
        a, b = na_sig[lab], pc_sig.get(lab)
        if b is None:
            ref_diffs.append({"article": lab, "note": "no Pakistan Code body text parsed"})
        elif a != b:
            only_na = sorted("%s:%s" % x for x in set(a) if a.count(x) > b.count(x))
            only_pc = sorted("%s:%s" % x for x in set(b) if b.count(x) > a.count(x))
            ref_diffs.append({"article": lab, "only_NA": only_na, "only_PC": only_pc})

    # Subdivision cross-check: designations printed as subdivision openings
    # in the Pakistan Code text (which also prints omitted ones as '(9) [* *
    # *]') against the NA tree.
    pc_subs = {lab: pc_designations(pc_by[lab]["text"]) for lab in na_sig if lab in pc_by}
    sub_diffs, sub_agree = [], 0
    pc_omit_agree, pc_omit_total = 0, 0
    for lab in na_sig:
        if lab not in pc_subs:
            continue
        na_live = sorted(u["path"].split("/")[-1] for u in na_by[lab]["subs"]
                         if u["status"] == "inForce" and numbered_path(u["path"]))
        na_dead = sorted(u["path"].split("/")[-1] for u in na_by[lab]["subs"]
                         if u["status"] != "inForce" and numbered_path(u["path"]))
        pl, pd = pc_subs[lab]
        pc_omit_total += len(pd)
        pc_omit_agree += sum(1 for t in pd if t in na_dead)
        if sorted(pl) == na_live:
            sub_agree += 1
        else:
            sub_diffs.append({"article": lab,
                              "only_NA": sorted(set(t for t in na_live if na_live.count(t) > pl.count(t))),
                              "only_PC": sorted(set(t for t in pl if pl.count(t) > na_live.count(t)))})
        missing_dead = [t for t in pd if t not in na_dead]
        if missing_dead:
            sub_diffs.append({"article": lab, "pc_elided_not_in_NA_omitted": missing_dead})

    # Evidence for every fault: the citing text in both editions.
    seen_fault_occ = {}
    def evidence(kind, r):
        site_ctx, lab = r["site"].split(":", 1)
        pcs = pc_by.get(lab) if site_ctx == "body" else None
        t = na_by.get(r["targetLabel"])
        occ_key = (kind, r["site"], r["raw"])
        nth = seen_fault_occ.get(occ_key, 0)
        seen_fault_occ[occ_key] = nth + 1
        pc_ctx, pc_pg = pc_context_and_page(pcs, r["raw"], nth=nth) if pcs else (None, None)
        return {
            "NA_pdf_page": r.get("NA_pdf_page"),
            "NA_context": r["context"],
            "PC_pdf_page": pc_pg,
            "PC_context": pc_ctx,
            "target_subs": [u["path"] for u in t["subs"]] if t else None,
            "target_note": next((u.get("note") for u in (t["subs"] if t else [])
                                 if u["path"] == r["targetSub"] and u.get("note")), None),
            "target_status_note": t.get("omission_note") if t else None,
        }
    key_counts = {}
    for kind, rs in (("missing_section", missing_sec), ("omitted_section", omitted_sec),
                     ("missing_sub", missing_sub), ("omitted_sub", omitted_sub)):
        for r in rs:
            r["evidence"] = evidence(kind, r)
            key = (kind, r["site"], r["targetLabel"], r["targetSub"])
            if key not in FAULT_VERDICTS:
                sys.exit("unverified %s fault %r: check it against both PDFs and add it to FAULT_VERDICTS" % (kind, key))
            key_counts[key] = key_counts.get(key, 0) + 1
            r["verdict"], r["verification"] = FAULT_VERDICTS[key]
    used = set(key_counts)
    stale = sorted(set(FAULT_VERDICTS) - used)
    if stale:
        sys.exit("FAULT_VERDICTS entries no longer reported: %r" % stale)
    if key_counts != FAULT_EXPECTED_COUNTS:
        sys.exit("fault occurrence multiplicity changed: expected %r, got %r" % (FAULT_EXPECTED_COUNTS, key_counts))

    cross = {
        "pc_contents_entries": len(pc_contents),
        "pc_body_headings": len(pbl),
        "contents_label_lists_identical": pcl == cl,
        "contents_only_NA": [x for x in cl if x not in pcl],
        "contents_only_PC": [x for x in pcl if x not in cl],
        "pc_body_missing_vs_pc_contents": [x for x in pcl if x not in pbl],
        "pc_body_extra_vs_pc_contents": [x for x in pbl if x not in pcl],
        "omitted_status_disagreements": [
            {"label": k, "NA_omitted": na_status.get(k),
             "PC_contents": next(e["title"] for e in pc_contents if e["label"] == k)}
            for k in pcl if k in na_status and na_status[k] != pc_status[k]],
        "pc_schedules": pc_sched,
        "articles_compared": len(na_sig),
        "articles_with_identical_citation_signatures": sum(1 for lab in na_sig if na_sig[lab] == pc_sig.get(lab)),
        "ref_differences": ref_diffs,
        "articles_with_identical_live_designations": sub_agree,
        "pc_elided_designations": pc_omit_total,
        "pc_elided_designations_matched_by_NA_omitted": pc_omit_agree,
        "subdivision_differences": sub_diffs,
    }

    # ---------------- outputs ----------------
    body = [x for x in sections if x["ctx"] == "body"]
    active = [x for x in body if x["status"] == "inForce"]
    omitted_body = [x for x in body if x["status"] != "inForce"]
    all_subs = [u for x in sections for u in x["subs"]]
    kinds = {}
    for u in all_subs:
        kinds[u["kind"]] = kinds.get(u["kind"], 0) + 1
    summary = {
        "body_articles": len(body),
        "active_articles": len(active), "omitted_articles": len(omitted_body),
        "article_status": {st: sum(1 for x in body if x["status"] == st) for st in ("inForce", "omitted", "repealed")},
        "omitted_labels": [x["label"] for x in omitted_body],
        "fundamental_rights_articles": [x["label"] for x in active if x["fundamental_right"]],
        "schedules": len(sched_summary),
        "schedules_omitted": [s_["n"] for s_ in sched_summary if s_["omitted"]],
        "sections_total": len(sections),
        "section_status": {st: sum(1 for x in sections if x["status"] == st) for st in ("inForce", "omitted", "repealed")},
        "subdivisions": len(all_subs),
        "subdivision_status": {st: sum(1 for u in all_subs if u["status"] == st) for st in ("inForce", "omitted", "repealed")},
        "subdivision_kinds": kinds,
        "defs": len(defs),
        "internal_refs": len(refs),
        "refs_by_form": {f: sum(1 for r in refs if r["form"] == f) for f in ("article", "pinpoint", "bare")},
        "article_citation_occurrences": len({(r["site"], r["occ"]) for r in refs if r["occ"] is not None}),
        "refs_with_targetSub": sum(1 for r in refs if r["targetSub"]),
        "sub_resolution": {h: sum(1 for r in refs if r["resolution"] == h)
                           for h in sorted({r["resolution"] for r in refs if r["resolution"]})},
        "skipped_pinpoints": {w: sum(1 for k in skipped if k["why"] == w) for w in sorted({k["why"] for k in skipped})},
        "duplicate_sub_paths": [],
        "missing_section_faults": len(missing_sec), "omitted_section_faults": len(omitted_sec),
        "missing_sub_faults": len(missing_sub), "omitted_sub_faults": len(omitted_sub),
        "def_ref_faults": 0,
    }
    dups = []
    for x in sections:
        ps = [u["path"] for u in x["subs"] if numbered_path(u["path"])]
        seen_, rep = set(), []
        for p_ in ps:
            if p_ in seen_ and p_ not in rep:
                rep.append(p_)
            seen_.add(p_)
        dups += [("%s:%s" % (x["ctx"], x["label"]), p_) for p_ in rep]
    summary["duplicate_sub_paths"] = ["%s %s" % d for d in dups]

    def public_sub(u):
        d = {"path": u["path"], "status": u["status"], "kind": u["kind"], "pdf_page": u["page"] + 1}
        if u.get("note"):
            d["footnote"] = u["footnote"]
            d["note"] = u["note"]
        if u.get("designation_source"):
            d["designation_source"] = u["designation_source"]
        return d

    def public_section(x):
        d = {k: v for k, v in x.items() if k not in ("text", "ctxs", "sub_log", "subs", "dropped", "starts")}
        d["subs"] = [public_sub(u) for u in x["subs"]]
        return d

    doc = {
        "generator": "tools/constitution.py",
        "instrument": {"code": "CONST-1973",
                       "title": "Constitution of the Islamic Republic of Pakistan",
                       "year": 1973,
                       "consolidation": "As amended upto the Twenty-Seventh Amendment (preface dated 21 November 2025)"},
        "sources": {
            "primary": {"file": "src-data/constitution/" + NA_PDF, "sha256": sha256(na_path),
                        "pages": na_doc.page_count,
                        "publisher": "National Assembly of Pakistan / Ministry of Law and Justice, 14th edition",
                        "why": ("Cover states the consolidation cutoff (Twenty-Seventh Amendment); printed "
                                "Gazette-style edition with a fixed layout grid (body column, marginal-note "
                                "columns, header frame and footnote frame), so footnotes and running heads are "
                                "removed by geometry rather than guesswork.")},
            "secondary": {"file": "src-data/constitution/" + PC_PDF, "sha256": sha256(pc_path),
                          "pages": pc_doc.page_count,
                          "publisher": "Pakistan Code, Ministry of Law and Justice (Word export)",
                          "use": "independent cross-check of CONTENTS, body labels, omissions, subdivision "
                                 "designations and internal references"},
            "texts": {"file": os.path.relpath(OUT_TEXTS, ROOT),
                      "content": "verbatim operative text of every in-force section as extracted from the NA PDF"},
        },
        "conventions": CONVENTIONS,
        "summary": summary,
        "layout_warnings": na["warns"],
        "subdivision_log": [l for x in sections for l in x.get("sub_log", [])],
        "contents": contents,
        "contents_schedules": na["sched_contents"],
        "reconciliation": recon,
        "schedules": sched_summary,
        "defs": defs,
        "sections": [public_section(x) for x in sections],
        "internalRefs": refs,
        "faults": {"missing_section": missing_sec, "omitted_section": omitted_sec,
                   "missing_sub": missing_sub, "omitted_sub": omitted_sub,
                   "duplicate_sub_paths": summary["duplicate_sub_paths"]},
        "skipped_references": skipped,
        "pakistan_code_crosscheck": cross,
    }
    certs = text_certificates(sections, missing_sub, omitted_sub)
    doc["text_certificates"] = certs
    os.makedirs(os.path.dirname(OUT_JSON), exist_ok=True)
    os.makedirs(os.path.dirname(OUT_TEXTS), exist_ok=True)
    texts = {"generator": "tools/constitution.py", "source": "src-data/constitution/" + NA_PDF,
             "source_sha256": doc["sources"]["primary"]["sha256"],
             "note": "Operative text as extracted (footnotes, running heads and marginal notes removed); "
                     "keys are 'ctx:label' as in PkLaw/Constitution.lean.",
             "frontmatter": pre_text,
             "sections": {"%s:%s" % (x["ctx"], x["label"]): x["text"] for x in sections if x["text"]}}
    with open(OUT_TEXTS, "w", encoding="utf-8") as f:
        json.dump(texts, f, indent=1, ensure_ascii=False)
        f.write("\n")
    doc["sources"]["primary"]["sidecar_sha256"] = sha256(OUT_TEXTS)
    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(doc, f, indent=1, ensure_ascii=False)
        f.write("\n")

    write_lean(sections, defs, refs, missing_sec, omitted_sec, missing_sub, omitted_sub, dups, summary, certs)
    print(json.dumps(summary, indent=1))
    print("reconciliation:", json.dumps(recon, ensure_ascii=False))
    print("crosscheck:", json.dumps({k: v for k, v in cross.items()
                                     if k not in ("ref_differences", "pc_schedules", "subdivision_differences")},
                                    ensure_ascii=False))
    print("ref differences NA vs PC:", len(ref_diffs), "subdivision differences:", len(sub_diffs))


CHUNK = 40
REF_CHUNK = 100


def prints_sub_desig(d, text):
    """Python mirror of PkLaw.Words.printsSubDesig."""
    def forms(x):
        return ("(" + x + ")") in text or ("(" + x + " ") in text or \
            re.search(r"(?:^|\s)" + re.escape(x + ")"), text) is not None
    if forms(d):
        return True
    return len(d) == 1 and d.isascii() and d.isalpha() and forms(d.swapcase())


def says_omitted(text):
    """Python mirror of PkLaw.Words.saysOmittedOrRepealed."""
    return any(w in text for w in ("Omitted", "omitted", "Repealed", "repealed", "* * *"))


def text_certificates(sections, missing_sub, omitted_sub):
    """Word-level certificates on the verbatim NA text of each faulted target:
    for a missing subdivision, that the target Article's text prints the
    designation in no form PkLaw.Words.printsSubDesig recognises; for an
    omitted one, that the text prints an elision or omission notice."""
    by = {x["label"]: x for x in sections if x["ctx"] == "body"}
    certs, seen = [], set()
    for kind, rs in (("absent", missing_sub), ("elided", omitted_sub)):
        for r in rs:
            desig = r["targetSub"].split("/")[-1]
            key = (kind, r["site"], r["targetLabel"], desig)
            if key in seen:
                continue
            seen.add(key)
            text = by[r["targetLabel"]]["text"]
            ok = (not prints_sub_desig(desig, text)) if kind == "absent" else says_omitted(text)
            certs.append({"kind": kind, "site": r["site"], "target": r["targetLabel"], "sub": r["targetSub"],
                          "desig": desig, "holds": ok})
    return certs


def write_lean(sections, defs, refs, missing_sec, omitted_sec, missing_sub, omitted_sub, dups, summary, certs):
    def status(st):
        return "." + st

    def sub(u):
        return "⟨%s, %s⟩" % (lean_str(u["path"]), status(u["status"]))

    def sec(x):
        subs = ", ".join(sub(u) for u in x["subs"])
        return "{ ctx := %s, label := %s, status := %s,\n      subs := [%s] }" % (
            lean_str(x["ctx"]), lean_str(x["label"]), status(x["status"]), subs)

    def ref(r):
        return "⟨%s, %s, %s, %d, %d, %s⟩" % (lean_str(r["site"]), lean_str(r["targetLabel"]),
                                             lean_str(r["targetSub"]), r["secPos"], r["subPos"],
                                             lean_str(r.get("targetCtx", "body")))

    def pair(r):
        return "(%s, %s)" % (lean_str(r["site"]), lean_str(r["targetLabel"]))

    def triple(r):
        return "(%s, %s, %s)" % (lean_str(r["site"]), lean_str(r["targetLabel"]), lean_str(r["targetSub"]))

    def lst(xs, f):
        if not xs:
            return "[]"
        return "[\n      " + ",\n      ".join(f(x) for x in xs) + "]"

    st = summary["subdivision_status"]
    out = [
        "-- Generated by tools/constitution.py from the National Assembly / Ministry of Law",
        "-- and Justice edition of the Constitution of the Islamic Republic of Pakistan,",
        "-- \"As amended upto the Twenty-Seventh Amendment\" (21 November 2025),",
        "-- cross-checked against the Pakistan Code PDF. Do not edit by hand.",
        "import PkLaw.Basic",
        "import PkLaw.Words",
        "",
        "/-!",
        "# PkLaw.Constitution: the Constitution of Pakistan, 1973",
        "",
        "%d body Articles (%d in force, %d omitted, %d repealed or ceased), the Annex, and %d" % (
            summary["body_articles"], summary["article_status"]["inForce"], summary["article_status"]["omitted"],
            summary["article_status"]["repealed"], summary["schedules"]),
        "Schedules (Sixth and Seventh omitted), with %d subdivisions (%d in force, %d omitted," % (
            summary["subdivisions"], st["inForce"], st["omitted"]),
        "%d repealed) as hierarchical paths: clause `\"2A\"`, paragraph `\"2/a\"`, sub-paragraph" % st["repealed"],
        "`\"2/a/i\"`, `\"<parent>/prov\"`, `\"<parent>/expl\"`, and `\"def:term\"` in Article 260.",
        "",
        "%d internal references: %d Article-only, %d clause/paragraph pinpoints of a named" % (
            summary["internal_refs"], summary["refs_by_form"]["article"], summary["refs_by_form"]["pinpoint"]),
        "Article, and %d bare clause/paragraph references to the citing Article itself." % (
            summary["refs_by_form"]["bare"]),
        "Footnotes, omission notes and references to other instruments are excluded.",
        "See results/constitution-sections.json for titles, footnotes of omitted",
        "subdivisions, verbatim contexts of every fault in both official editions, and",
        "the reconciliation against CONTENTS and the Pakistan Code PDF.",
        "-/",
        "",
        "namespace PkLaw",
        "",
        "set_option Elab.async false",
        "set_option maxRecDepth 20000",
        "",
    ]
    names = []
    for k in range(0, len(sections), CHUNK):
        nm = "constitution1973Sections%d" % (k // CHUNK)
        names.append(nm)
        out.append("def %s : List Section := [\n    %s]" % (nm, ",\n    ".join(sec(x) for x in sections[k:k + CHUNK])))
        out.append("")
    rnames = []
    for k in range(0, len(refs), REF_CHUNK):
        nm = "constitution1973Refs%d" % (k // REF_CHUNK)
        rnames.append(nm)
        out.append("def %s : List InternalRef := [\n    %s]" % (nm, ",\n    ".join(ref(r) for r in refs[k:k + REF_CHUNK])))
        out.append("")
    out.append("def constitution1973Defs : List String := [\n    %s]" % ",\n    ".join(lean_str(d) for d in defs))
    out.append("")
    out += [
        "/-- The Constitution of the Islamic Republic of Pakistan, 1973, as amended",
        "up to the Constitution (Twenty-seventh Amendment) Act, 2025. -/",
        "def constitution1973 : Instr where",
        '  code := "CONST-1973"',
        '  title := "Constitution of the Islamic Republic of Pakistan"',
        "  year := 1973",
        "  sections := " + " ++ ".join(names),
        "  defs := constitution1973Defs",
        "  internalRefs := " + (" ++ ".join(rnames) if rnames else "[]"),
        "  externalRefs := []",
        "  defRefs := []",
        "",
        "set_option maxRecDepth 20000 in",
        "theorem constitution1973_keys_nodup : (sectionKeys constitution1973).Nodup :=",
        "  Trees.KeyCheck.nodup_of_build _ (by decide +kernel)",
        "",
        "/-- Numbered subdivision paths repeated within one section. -/",
        "theorem constitution1973_dup_subs :",
        "    duplicateSubPaths constitution1973 = %s := by decide +kernel"
        % lst(dups, lambda d: "(%s, %s)" % (lean_str(d[0]), lean_str(d[1]))),
        "",
        "/-- References to an Article that the Constitution does not contain. -/",
        "theorem constitution1973_missing_sec :",
        "    internalMissingSectionFaults constitution1973 = %s := by decide +kernel" % lst(missing_sec, pair),
        "",
        "/-- References to an Article that is omitted or repealed. -/",
        "theorem constitution1973_omitted_sec :",
        "    internalOmittedSectionFaults constitution1973 = %s := by decide +kernel" % lst(omitted_sec, pair),
        "",
        "/-- Clause/paragraph references to an in-force Article that prints no such",
        "subdivision. -/",
        "theorem constitution1973_missing_sub :",
        "    internalMissingSubFaults constitution1973 = %s := by decide +kernel" % lst(missing_sub, triple),
        "",
        "/-- Clause/paragraph references to a subdivision that is omitted or repealed. -/",
        "theorem constitution1973_omitted_sub :",
        "    internalOmittedSubFaults constitution1973 = %s := by decide +kernel" % lst(omitted_sub, triple),
        "",
        "theorem constitution1973_defrefs : defRefFaults constitution1973 = [] := by decide +kernel",
        "",
    ]
    by = {x["label"]: x for x in sections if x["ctx"] == "body"}
    texts = sorted({c["target"] for c in certs if c["holds"]}, key=label_key)
    if texts:
        out += ["/-! ## Verbatim text certificates",
                "",
                "The operative text of each faulted target Article as extracted from the NA",
                "edition (footnotes removed), checked character by character with",
                "`PkLaw.Words`: a missing designation is printed nowhere in the Article in",
                "any form `Words.printsSubDesig` recognises, and an omitted one sits in an",
                "Article that prints an elision or omission notice. -/", ""]
    for lab in texts:
        out.append("/-- Article %s as printed from NA PDF p%d. -/" % (lab, by[lab]["pdf_page_index"] + 1))
        out.append("def constitution1973Text_%s : String :=\n  %s" % (lab, lean_str(by[lab]["text"])))
        out.append("")
    for c in certs:
        if not c["holds"]:
            continue
        nm = "constitution1973_cert_%s_%s_%s" % (c["site"].split(":")[1], c["target"],
                                                 c["sub"].replace("/", "_"))
        if c["kind"] == "absent":
            out.append("/-- `%s` cites subdivision `%s` of Article %s, whose text prints no `(%s)`. -/"
                       % (c["site"], c["sub"], c["target"], c["desig"]))
            out.append("theorem %s :\n    (Words.TextCert.mk %s %s \"sub\" constitution1973Text_%s).absent = true := by\n  decide +kernel"
                       % (nm, lean_str(c["site"]), lean_str(c["desig"]), c["target"]))
        else:
            out.append("/-- `%s` cites subdivision `%s` of Article %s, which the NA edition prints as an "
                       "elision row (status omitted). -/" % (c["site"], c["sub"], c["target"]))
            out.append("theorem %s :\n    Words.saysOmittedOrRepealed constitution1973Text_%s = true := by decide +kernel"
                       % (nm, c["target"]))
        out.append("")
    out.append("end PkLaw")
    os.makedirs(os.path.dirname(OUT_LEAN), exist_ok=True)
    with open(OUT_LEAN, "w", encoding="utf-8") as f:
        f.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
