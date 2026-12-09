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
body is reconciled against it. Run from the repository root:

    /usr/bin/python3 tools/constitution.py   # PyMuPDF lives in the system Python

The output is deterministic: re-running regenerates identical files.
"""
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
    __slots__ = ("page", "y", "x", "x1", "spans", "text", "raw")

    def __init__(self, page, y, x, x1, spans):
        self.page, self.y, self.x, self.x1, self.spans = page, y, x, x1, spans
        self.raw = "".join(s["text"] for s in spans)
        self.text = norm(self.raw)

    def __repr__(self):
        return "<p%d y%d %r>" % (self.page, self.y, self.text[:60])


def bold(span):
    return "Bold" in span["font"]


def raw_lines(page):
    out = []
    for b in page.get_text("dict")["blocks"]:
        if b["type"] != 0:
            continue
        for l in b["lines"]:
            sp = [s for s in l["spans"] if s["text"]]
            if any(s["text"].strip() for s in sp):
                out.append((l["bbox"], sp))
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
        pages.append({"body": body, "notes": notes, "foot": foot, "cut": cut})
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


def subs_of(lines, first_rest, col_x=163.0):
    """Subdivision markers in source order: ss:(1), cl:(a), scl:(i), prov,
    expl. A line opens a subdivision only when it is indented (leading
    space or x offset), so a wrapped '(b) of clause (3)' is not counted."""
    subs = []
    last_cl = None

    def take(text):
        nonlocal last_cl
        t = text.strip()
        if re.match(r"^\[?\s*Provided\b", t):
            subs.append("prov")
            return
        if re.match(r"^\[?\s*Explanation\b", t):
            subs.append("expl")
            return
        m = SUB_START.match(t)
        if not m:
            return
        tok, after = m.group(1), m.group(2)
        if re.match(r"^(of|and|or|to|in|shall|above|below|thereof)\b", after):
            return
        if re.fullmatch(r"\d+[A-Z]{0,2}", tok):
            subs.append("ss:(%s)" % tok)
            last_cl = None
            return
        nxt = chr(ord(last_cl[-1]) + 1) if last_cl and len(last_cl) == 1 else None
        romanish = tok in ROMAN or (len(tok) > 2 and tok[:-1] in ROMAN)
        if romanish and tok != nxt:
            subs.append("scl:(%s)" % tok)
            return
        subs.append("cl:(%s)" % tok)
        last_cl = tok

    MID = re.compile(r"(?<=[.:;\]])\s+(\[?\s*\(\d+[A-Z]{0,2}\)\s+[A-Z].*)")

    def scan(text, at_start):
        if at_start:
            take(text)
        # a numbered clause may also open mid-line after a closed sentence,
        # e.g. "...its procedure.] [(4) The Commission ..."
        for m in MID.finditer(text):
            take(m.group(1))

    if first_rest:
        scan(first_rest, True)
    for L in lines:
        # An amendment bracket opening a clause ("[(4) The Commission") is
        # often set flush left once its footnote marker is stripped.
        # Some pages set numbered clauses flush left (Article 91); accept a
        # flush "(N) Capital..." as a clause start, but never a flush "(a)".
        flush_clause = re.match(r"^\[?\s*\(\d+[A-Z]{0,2}\)\s*\]?\s+[A-Z\[\"]", L.text.lstrip()) is not None
        scan(L.text, leading_ws(L) >= 2 or L.x > col_x + 6 or L.text.lstrip().startswith("[(") or flush_clause)
    return subs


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


def extract_refs(text):
    """Yield (target, raw, context, external_instrument_or_None)."""
    for m in REF.finditer(text):
        raw = m.group(0)
        # trim a trailing separator the list regex may not consume
        after = text[m.end():m.end() + 120]
        ext = None
        ma = EXTERNAL_AFTER.match(after)
        if ma:
            ext = squash(ma.group("inst"))
        before = text[max(0, m.start() - 60):m.start()]
        ctx = text[max(0, m.start() - 70):min(len(text), m.end() + 70)]
        labels = []
        body = m.group(2)
        for im in ITEM_RE.finditer(body):
            lab = re.sub(r"[\s-]", "", im.group(1))
            labels.append(lab)
        for lab in labels:
            yield lab, raw, squash(ctx), ext


# --------------------------------------------------------------------------
# NA body walk
# --------------------------------------------------------------------------
def parse_na(doc):
    pages, warns = load_na(doc)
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
        # Drop Part / Chapter headings and lone bold heading lines.
        keep = []
        for L in lines:
            t = squash(L.text)
            if L is not lines[0] and all(bold(s) or not s["text"].strip() for s in L.spans):
                continue
            if re.fullmatch(r"(PART [IVXL]+|CHAPTER\s.*|[-_]+)", t, re.I):
                continue
            # wrapped small-caps Chapter headings ("AND ELECTION COMMISSION")
            if L is not lines[0] and any(7.9 < s["size"] < 8.5 and s["text"].strip() for s in L.spans) \
                    and heading_like(L):
                continue
            if re.fullmatch(r"\s*(\*\s*)+", t):
                keep.append(L)
                continue
            keep.append(L)
        text = join_lines(keep)
        text = re.sub(r"^[\[\s]*%s\s*\.\s*[-_]*\s*" % re.escape(lab), "", text)
        # first-line remainder (after the label) for subdivision detection
        first = re.sub(r"^[\[\s]*%s\s*\.\s*[-_]*\s*" % re.escape(lab), "", keep[0].text.strip())
        subs = subs_of(keep[1:], first)
        # The print sets clause (1) as "(l)" (letter l) in a few Articles
        # (198, 206); read it as clause (1) when clause (2) follows.
        if subs and subs[0] == "cl:(l)" and "ss:(2)" in subs:
            subs[0] = "ss:(1)"
        # Marginal note: margin lines on the head page beside the article.
        articles.append({"label": lab, "page": lines[0].page, "y": lines[0].y,
                         "text": text, "subs": subs})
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
            "articles": articles, "annex": annex_lines, "schedules": sched_lines,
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


def parse_schedule(n, lines):
    """Split a Schedule into labelled entries. Labels restart per Schedule;
    Parts, Roman-numbered groups (First Schedule) and court headings (Fifth
    Schedule) qualify them. The Third Schedule is split at each oath heading
    (the caps / small-caps lines above its '[Article ...]' authority line)."""
    lines = lines[1:]
    elisions = sum(1 for L in lines if re.fullmatch(r"\[?\s*(\*\s*)+\]?", squash(L.text)))
    body = [L for L in lines if not re.fullmatch(r"\[?\s*(\*\s*)+\]?", squash(L.text))]
    if n == 3:
        starts = []
        for i, L in enumerate(body):
            if re.match(r"^\[\s*Articles?\b", squash(L.text)):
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
    for L in body:
        t = squash(L.text)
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
        text = join_lines(stream[i:j])
        text = re.sub(r"^\[?\s*%s\s*[.,]\s*" % re.escape(lab), "", text)
        arts.append({"label": lab, "text": text, "page": stream[i].page})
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


def main():
    na_path = os.path.join(SRC, NA_PDF)
    pc_path = os.path.join(SRC, PC_PDF)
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

    sections = []   # dicts with ctx,label,omitted,subs + metadata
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
            "ctx": "body", "label": lab, "omitted": omitted,
            "subs": [] if omitted else list(a["subs"]),
            "title": e["title"], "marginal_note": a.get("marginal_note", ""),
            "part": e["part"], "part_title": na["part_titles"].get(e["part"]),
            "chapter": e["chapter"],
            "fundamental_right": e["part"] == "II" and (e["chapter"] or "").startswith("1."),
            "status": cstat, "body_status": bstat,
            "pdf_page_index": a["page"],
            "omission_note": a["text"] if omitted else None,
            "text": a["text"] if not omitted else "",
        })

    # Definitions (Article 260)
    a260 = next(x for x in sections if x["label"] == "260")
    defs = defs_of(a260["text"])
    a260["subs"] = a260["subs"] + ["def:" + d for d in defs]

    # ---------------- Annex ----------------
    annex_text = join_lines(na["annex"][1:])
    sections.append({"ctx": "annex", "label": "Objectives Resolution", "omitted": False,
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
            sections.append({"ctx": "sch%d" % n, "label": "Schedule", "omitted": True, "subs": [],
                             "title": sc["title"], "text": "", "omission_note": note})
            sched_summary.append({"n": n, "omitted": True, "contents_title": sc["title"],
                                  "body_omission_line": note, "entries": 0})
            continue
        if n == 5:
            lines = [L for L in lines if not re.search(r"\[(Sixh|Sixth|Seventh) Schedule\]", squash(L.text))]
        title_lines, entries, elisions = parse_schedule(n, lines)
        sections.append({"ctx": "sch%d" % n, "label": "Schedule", "omitted": omitted, "subs": [],
                         "title": sc["title"], "text": join_lines(title_lines),
                         "pdf_page_index": lines[0].page})
        for en in entries:
            txt = join_lines(en["lines"])
            sections.append({"ctx": "sch%d" % n, "label": en["label"], "omitted": False,
                             "subs": subs_of(en["lines"][1:], "", 163.0) if n in (2, 5) else [],
                             "text": txt, "pdf_page_index": en["lines"][0].page})
        sched_summary.append({"n": n, "omitted": omitted, "contents_title": sc["title"],
                              "entries": len(entries), "elision_rows": elisions,
                              "labels": [en["label"] for en in entries]})

    # ---------------- internal references ----------------
    index_of = {}
    for i, sct in enumerate(sections):
        if sct["ctx"] == "body":
            index_of.setdefault(sct["label"], i)
    refs, external = [], []
    pre_text = join_lines(na["preamble"])
    sites = [("frontmatter", pre_text)] + [
        ("%s:%s" % (x["ctx"], x["label"]), x["text"]) for x in sections if not x["omitted"]]
    for site, text in sites:
        for target, raw, ctx, ext in extract_refs(text):
            if ext:
                external.append({"site": site, "target": target, "instrument": ext,
                                 "raw": raw, "context": ctx})
                continue
            pos = index_of.get(target, len(sections))
            refs.append({"site": site, "target": target, "pos": pos, "raw": raw, "context": ctx})

    def tgt(r):
        return sections[r["pos"]] if r["pos"] < len(sections) else None
    internal_faults = [r for r in refs if tgt(r) is None or tgt(r)["label"] != r["target"]]
    omitted_faults = [r for r in refs if tgt(r) is not None and tgt(r)["label"] == r["target"]
                      and tgt(r)["omitted"]]

    # ---------------- Pakistan Code cross-check ----------------
    pc_contents, pc_sched, pc_arts = parse_pc(fitz.open(pc_path))
    pcl = [e["label"] for e in pc_contents]
    pbl = [a["label"] for a in pc_arts]
    na_labels = [x["label"] for x in sections if x["ctx"] == "body"]
    na_status = {x["label"]: x["omitted"] for x in sections if x["ctx"] == "body"}
    pc_status = {e["label"]: e["status"] != "active" for e in pc_contents}
    pc_refs = {}
    for a in pc_arts:
        if pc_status.get(a["label"]):
            continue
        pc_refs[a["label"]] = sorted(t for t, _, _, ext in extract_refs(a["text"]) if not ext)
    na_refs = {}
    for r in refs:
        if r["site"].startswith("body:"):
            na_refs.setdefault(r["site"][5:], []).append(r["target"])
    ref_diffs = []
    for lab in na_labels:
        if na_status[lab]:
            continue
        a, b = sorted(na_refs.get(lab, [])), pc_refs.get(lab)
        if b is None:
            ref_diffs.append({"article": lab, "note": "no Pakistan Code body text parsed"})
        elif a != b:
            only_na = [x for x in set(a) if a.count(x) > b.count(x)]
            only_pc = [x for x in set(b) if b.count(x) > a.count(x)]
            ref_diffs.append({"article": lab, "only_NA": sorted(only_na), "only_PC": sorted(only_pc)})
    pc_by = {a["label"]: a for a in pc_arts}
    na_by = {x["label"]: x for x in sections if x["ctx"] == "body"}
    for dct in ref_diffs:
        lab = dct["article"]
        for side, txt in (("NA", na_by[lab]["text"]), ("PC", pc_by.get(lab, {}).get("text", ""))):
            ctxs = []
            for t_ in dct.get("only_" + side, []):
                ctxs += [c for tg, _, c, _ in extract_refs(txt) if tg == t_]
            dct["context_" + side] = ctxs
    # Evidence for each omitted-Article reference: the citing Article's text
    # as printed in both editions, with 1-based PDF page numbers.
    for r in omitted_faults:
        lab = r["site"].split(":", 1)[1]
        r["evidence"] = {
            "NA_pdf_page": na_by[lab]["pdf_page_index"] + 1 if r["site"].startswith("body:") else None,
            "NA_text": na_by[lab]["text"] if r["site"].startswith("body:") else None,
            "PC_pdf_page": pc_by[lab]["page"] + 1 if lab in pc_by else None,
            "PC_text": pc_by[lab]["text"] if lab in pc_by else None,
            "target_status": na_by[r["target"]]["omission_note"],
        }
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
        "articles_with_identical_internal_ref_multisets": sum(
            1 for lab in na_labels if not na_status[lab] and sorted(na_refs.get(lab, [])) == pc_refs.get(lab)),
        "articles_compared": sum(1 for lab in na_labels if not na_status[lab]),
        "ref_differences": ref_diffs,
    }

    # ---------------- outputs ----------------
    active = [x for x in sections if x["ctx"] == "body" and not x["omitted"]]
    omitted_body = [x for x in sections if x["ctx"] == "body" and x["omitted"]]
    summary = {
        "body_articles": len(active) + len(omitted_body),
        "active_articles": len(active), "omitted_articles": len(omitted_body),
        "omitted_labels": [x["label"] for x in omitted_body],
        "fundamental_rights_articles": [x["label"] for x in active if x["fundamental_right"]],
        "schedules": len(sched_summary),
        "schedules_omitted": [s_["n"] for s_ in sched_summary if s_["omitted"]],
        "sections_total": len(sections), "defs": len(defs), "internal_refs": len(refs),
        "internal_faults": len(internal_faults), "omitted_ref_faults": len(omitted_faults),
        "external_article_refs_excluded": len(external),
    }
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
                          "pages": fitz.open(pc_path).page_count,
                          "publisher": "Pakistan Code, Ministry of Law and Justice (Word export)",
                          "use": "independent cross-check of CONTENTS, body labels, omissions and internal references"},
        },
        "conventions": {
            "ctx": "body for Articles (Preamble refs use site 'frontmatter'); annex for the Objectives "
                   "Resolution; schN for the Nth Schedule. Each Schedule has a 'Schedule' section for its "
                   "heading and authority note, followed by its entries.",
            "ranges": "'Articles 8 to 28' records the two cited endpoints, not the Articles between them.",
            "external": "'Article N of <another instrument>' (e.g. 'of the Interim Constitution') is excluded "
                        "from internalRefs and listed under external_article_refs.",
            "omitted": "omitted := true only where CONTENTS marks the whole Article [Omitted]/[Repealed]/"
                        "[Cease to inforce] AND the body prints only an omission notice, a bare bracketed "
                        "title, or an elision row.",
            "pos": "Index of the body Article with that label in sections (body labels are unique); "
                   "sections.length when no body Article has the label.",
            "omitted_ref_sites": "Refs are extracted only from non-omitted sections; omission notes are "
                                 "editorial, not operative text.",
            "subs": "ss:(N) numbered clause, cl:(a) paragraph, scl:(i) sub-paragraph, prov proviso, expl "
                    "Explanation, def:term (Article 260 only). Omitted clauses printed only as asterisks are "
                    "not listed. A leading '(l)' printed with the letter l is read as clause (1) when clause "
                    "(2) follows (Articles 198, 206).",
        },
        "summary": summary,
        "layout_warnings": na["warns"],
        "contents": contents,
        "contents_schedules": na["sched_contents"],
        "reconciliation": recon,
        "schedules": sched_summary,
        "defs": defs,
        "sections": [{k: v for k, v in x.items() if k != "text"} for x in sections],
        "internalRefs": refs,
        "internal_faults": internal_faults,
        "omitted_ref_faults": omitted_faults,
        "external_article_refs": external,
        "pakistan_code_crosscheck": cross,
    }
    os.makedirs(os.path.dirname(OUT_JSON), exist_ok=True)
    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(doc, f, indent=1, ensure_ascii=False)
        f.write("\n")

    write_lean(sections, defs, refs, internal_faults, omitted_faults, summary)
    print(json.dumps(summary, indent=1))
    print("reconciliation:", json.dumps(recon, ensure_ascii=False))
    print("crosscheck:", json.dumps({k: v for k, v in cross.items()
                                     if k not in ("ref_differences", "pc_schedules")}, ensure_ascii=False))
    print("ref differences NA vs PC:", len(ref_diffs))


CHUNK = 40

# Axiom-free Nodup certificate: insert a scrambled hash of each key into a
# binary search tree, failing on an equal code. One search path per key
# instead of all pairs, and Nat comparisons instead of String comparisons, so
# the kernel check stays small (all-pairs `decide` on ~520 keys exhausts RAM).
KEYCHECK_LEAN = r"""namespace KeyCheck

/-- An unbalanced binary search tree of natural-number codes. -/
inductive Tree where
  | leaf : Tree
  | node : Tree → Nat → Tree → Tree

/-- Membership in a tree. -/
def Tree.Mem (y : Nat) : Tree → Prop
  | .leaf => False
  | .node l k r => Tree.Mem y l ∨ y = k ∨ Tree.Mem y r

/-- Every code in a left subtree is below its root; no code in a right
subtree is. -/
def Tree.Ord : Tree → Prop
  | .leaf => True
  | .node l k r =>
    (∀ y, Tree.Mem y l → y < k) ∧ (∀ y, Tree.Mem y r → ¬ y < k) ∧ Tree.Ord l ∧ Tree.Ord r

/-- Insert a code, or `none` if the search path meets an equal code. -/
def insert? (x : Nat) : Tree → Option Tree
  | .leaf => some (.node .leaf x .leaf)
  | .node l k r =>
    if x < k then
      match insert? x l with
      | some l' => some (.node l' k r)
      | none => none
    else if k < x then
      match insert? x r with
      | some r' => some (.node l k r')
      | none => none
    else none

/-- A scrambled polynomial hash. Only `code x ≠ code y → x ≠ y` is used,
so collisions can make `build` fail but never make it lie; the scramble
keeps the tree shallow for keys that arrive in sorted runs. -/
def code (s : String) : Nat :=
  (s.data.foldl (fun acc c => (acc * 257 + c.toNat) % 2305843009213693951) 0
    * 2177342782468422681) % 2305843009213693951

/-- Insert every key's code in order; `false` as soon as one is present. -/
def build : Tree → List String → Bool
  | _, [] => true
  | t, x :: xs =>
    match insert? (code x) t with
    | none => false
    | some t' => build t' xs

theorem ne_of_lt' {a b : Nat} (h : a < b) : a ≠ b :=
  fun e => Nat.lt_irrefl b (e ▸ h)

theorem insert?_spec (x : Nat) : ∀ (t t' : Tree), Tree.Ord t → insert? x t = some t' →
    ¬ Tree.Mem x t ∧ (∀ y, Tree.Mem y t' ↔ y = x ∨ Tree.Mem y t) ∧ Tree.Ord t' := by
  intro t
  induction t with
  | leaf =>
    intro t' _ h
    rw [insert?] at h
    cases Option.some.inj h
    refine ⟨fun hm => hm, fun y => ⟨fun hm => ?_, fun hm => ?_⟩, ?_⟩
    · rcases hm with hm | hm | hm
      · exact False.elim hm
      · exact Or.inl hm
      · exact False.elim hm
    · rcases hm with hm | hm
      · exact Or.inr (Or.inl hm)
      · exact False.elim hm
    · exact ⟨fun _ hm => False.elim hm, fun _ hm => False.elim hm, True.intro, True.intro⟩
  | node l k r ihl ihr =>
    intro t' hord h
    obtain ⟨hl, hr, ol, orr⟩ := hord
    rw [insert?] at h
    rcases Nat.decLt x k |>.em with hlt | hlt
    · rw [if_pos hlt] at h
      cases hi : insert? x l with
      | none =>
        rw [hi] at h
        exact Option.noConfusion h
      | some l' =>
        rw [hi] at h
        cases Option.some.inj h
        obtain ⟨nl, ml, ol'⟩ := ihl l' ol hi
        refine ⟨fun hm => ?_, fun y => ⟨fun hm => ?_, fun hm => ?_⟩, ?_⟩
        · rcases hm with hm | hm | hm
          · exact nl hm
          · exact ne_of_lt' hlt hm
          · exact hr x hm hlt
        · rcases hm with hm | hm | hm
          · rcases (ml y).1 hm with e | hm
            · exact Or.inl e
            · exact Or.inr (Or.inl hm)
          · exact Or.inr (Or.inr (Or.inl hm))
          · exact Or.inr (Or.inr (Or.inr hm))
        · rcases hm with e | hm | hm | hm
          · exact Or.inl ((ml y).2 (Or.inl e))
          · exact Or.inl ((ml y).2 (Or.inr hm))
          · exact Or.inr (Or.inl hm)
          · exact Or.inr (Or.inr hm)
        · refine ⟨fun y hy => ?_, hr, ol', orr⟩
          rcases (ml y).1 hy with e | hy
          · cases e
            exact hlt
          · exact hl y hy
    rw [if_neg hlt] at h
    rcases Nat.decLt k x |>.em with hgt | hgt
    · rw [if_pos hgt] at h
      cases hi : insert? x r with
      | none =>
        rw [hi] at h
        exact Option.noConfusion h
      | some r' =>
        rw [hi] at h
        cases Option.some.inj h
        obtain ⟨nr, mr, or'⟩ := ihr r' orr hi
        refine ⟨fun hm => ?_, fun y => ⟨fun hm => ?_, fun hm => ?_⟩, ?_⟩
        · rcases hm with hm | hm | hm
          · exact hlt (hl x hm)
          · exact ne_of_lt' hgt hm.symm
          · exact nr hm
        · rcases hm with hm | hm | hm
          · exact Or.inr (Or.inl hm)
          · exact Or.inr (Or.inr (Or.inl hm))
          · rcases (mr y).1 hm with e | hm
            · exact Or.inl e
            · exact Or.inr (Or.inr (Or.inr hm))
        · rcases hm with e | hm | hm | hm
          · exact Or.inr (Or.inr ((mr y).2 (Or.inl e)))
          · exact Or.inl hm
          · exact Or.inr (Or.inl hm)
          · exact Or.inr (Or.inr ((mr y).2 (Or.inr hm)))
        · refine ⟨hl, fun y hy => ?_, ol, or'⟩
          rcases (mr y).1 hy with e | hy
          · cases e
            exact hlt
          · exact hr y hy
    · rw [if_neg hgt] at h
      exact Option.noConfusion h

theorem build_spec : ∀ (xs : List String) (t : Tree), Tree.Ord t → build t xs = true →
    (∀ z, z ∈ xs → ¬ Tree.Mem (code z) t) ∧ xs.Nodup := by
  intro xs
  induction xs with
  | nil =>
    intro _ _ _
    exact ⟨fun _ hz => (nomatch hz), List.Pairwise.nil⟩
  | cons x xs ih =>
    intro t ht h
    rw [build] at h
    cases hi : insert? (code x) t with
    | none =>
      rw [hi] at h
      exact Bool.noConfusion h
    | some t1 =>
      rw [hi] at h
      obtain ⟨nx, m1, o1⟩ := insert?_spec (code x) t t1 ht hi
      obtain ⟨n1, nd⟩ := ih t1 o1 h
      refine ⟨fun z hz => ?_, List.Pairwise.cons (fun z hz e => ?_) nd⟩
      · cases hz with
        | head => exact nx
        | tail _ hz => exact fun hm => n1 z hz ((m1 (code z)).2 (Or.inr hm))
      · cases e
        exact n1 x hz ((m1 (code x)).2 (Or.inl rfl))

/-- `build` succeeding from the empty tree certifies `Nodup`. Deciding it
follows one search path per key instead of comparing all pairs. -/
theorem nodup_of_build (xs : List String) (h : build .leaf xs = true) : xs.Nodup :=
  (build_spec xs .leaf True.intro h).2

end KeyCheck
"""


def write_lean(sections, defs, refs, internal_faults, omitted_faults, summary):
    def sec(x):
        return "{ ctx := %s, label := %s, omitted := %s, subs := [%s] }" % (
            lean_str(x["ctx"]), lean_str(x["label"]), "true" if x["omitted"] else "false",
            ", ".join(lean_str(s_) for s_ in x["subs"]))

    def ref(r):
        return "(%s, %s, %d)" % (lean_str(r["site"]), lean_str(r["target"]), r["pos"])

    def pair(r):
        return "(%s, %s)" % (lean_str(r["site"]), lean_str(r["target"]))

    out = [
        "-- Generated by tools/constitution.py from the National Assembly / Ministry of Law",
        "-- and Justice edition of the Constitution of the Islamic Republic of Pakistan,",
        "-- \"As amended upto the Twenty-Seventh Amendment\" (21 November 2025),",
        "-- cross-checked against the Pakistan Code PDF. Do not edit by hand.",
        "import PkLaw.Basic",
        "",
        "/-!",
        "# PkLaw.Constitution: the Constitution of Pakistan, 1973",
        "",
        "%d body Articles (%d in force, %d omitted), the Annex, and %d Schedules" % (
            summary["body_articles"], summary["active_articles"], summary["omitted_articles"],
            summary["schedules"]),
        "(Sixth and Seventh omitted). Internal references are Article citations in",
        "operative text; footnotes and references to other instruments are excluded.",
        "See results/constitution-sections.json for titles, Parts, verbatim contexts",
        "and the reconciliation against CONTENTS and the Pakistan Code PDF.",
        "-/",
        "",
        "namespace PkLaw",
        "",
        "set_option Elab.async false",
        "",
        KEYCHECK_LEAN,
    ]
    names = []
    for k in range(0, len(sections), CHUNK):
        nm = "constitution1973Sections%d" % (k // CHUNK)
        names.append(nm)
        out.append("def %s : List Section := [\n    %s]" % (nm, ",\n    ".join(sec(x) for x in sections[k:k + CHUNK])))
        out.append("")
    rnames = []
    for k in range(0, len(refs), 100):
        nm = "constitution1973Refs%d" % (k // 100)
        rnames.append(nm)
        out.append("def %s : List (String × String × Nat) := [\n    %s]" % (nm, ",\n    ".join(ref(r) for r in refs[k:k + 100])))
        out.append("")
    out.append("def constitution1973Defs : List String := [\n    %s]" % ",\n    ".join(lean_str(d) for d in defs))
    out.append("")
    out.append("/-- The Constitution of the Islamic Republic of Pakistan, 1973, as amended")
    out.append("up to the Constitution (Twenty-seventh Amendment) Act, 2025. -/")
    out.append("def constitution1973 : Instr where")
    out.append('  code := "CONST-1973"')
    out.append('  title := "Constitution of the Islamic Republic of Pakistan"')
    out.append("  year := 1973")
    out.append("  sections := " + " ++ ".join(names))
    out.append("  defs := constitution1973Defs")
    out.append("  internalRefs := " + (" ++ ".join(rnames) if rnames else "[]"))
    out.append("  externalRefs := []")
    out.append("  defRefs := []")
    out.append("")
    out.append("set_option maxRecDepth 20000 in")
    out.append("theorem constitution1973_keys_nodup : (sectionKeys constitution1973).Nodup :=")
    out.append("  KeyCheck.nodup_of_build _ (by decide)")
    out.append("")
    out.append("theorem constitution1973_internal :\n    internalFaults constitution1973 = [%s] := by decide"
               % ", ".join(pair(r) for r in internal_faults))
    out.append("")
    out.append("theorem constitution1973_omitted :\n    omittedRefFaults constitution1973 = [%s] := by decide"
               % ", ".join(pair(r) for r in omitted_faults))
    out.append("")
    out.append("end PkLaw")
    os.makedirs(os.path.dirname(OUT_LEAN), exist_ok=True)
    with open(OUT_LEAN, "w", encoding="utf-8") as f:
        f.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
