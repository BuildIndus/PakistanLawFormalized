#!/usr/bin/env python3
"""Extract provisions and conservative, occurrence-level citations from Pakistan Code PDFs.

Uses Poppler's layout text, not OCR. Contents are an independent checksum, never
synthetic provisions. Missing PDFs remain known titles in the federal index.
"""
import argparse
import csv
import hashlib
import json
import random
import re
import subprocess
import sys
import unicodedata
import fitz
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from datetime import datetime, timezone
from pathlib import Path
from classify_external import norm_title


def flat(s):
    return " ".join(s.split())


def uniq(xs):
    return list(dict.fromkeys(xs))


TRANSLATE = str.maketrans({"\u037e": ";", "“": '"', "”": '"', "‘": "'", "’": "'",
                           "\xa0": " ", "\xad": "", "\u200b": "", "‐": "-", "‑": "-"})
YEAR = r"(?:1[6789]|20)\d{2}"
NUMBER = r"(?:[IVXLCDM]+|\d{1,3})"
ID = re.compile(r"^\s*(?:\d{1,2}\s*\[?|\[)?\s*(?P<type>Act|Ordinance|Regulation|"
                r"President'?s\s+Order|P\.\s*O\.|Order)\s*(?:(?:No\.?|Number)\s*)?"
                rf"(?P<num>{NUMBER})\s+(?:of|OR)\s+(?P<year>{YEAR})\b", re.I)
LABEL = r"\d{1,3}(?:[-‐‑–]?[A-Z]{1,5})?"
SEC = re.compile(rf'''^\s*(?:(?:\d{{1,2}}\s*)?[\["']\s*)*\.?(?P<paren>\()?(?P<label>{LABEL})(?(paren)\))'''
                 rf"(?:(?:\.?\s+(?:to|and|&)\s+|[-–])(?P<end>{LABEL}))?"
                 rf"(?:\s*[.,．:]|\(1\)\.|\s+(?=[A-Z][A-Za-z0-9 ,()'\"/-]{{2,70}}\s*[:—–]))\s*(?P<title>.*)$")
CONTENTS = re.compile(r"^(?:(?:TABLE|ARRANGEMENT)\s+OF\s+)?(?:CONTENTS|CONTETNS|SECTIONS)\.?$", re.I)
SCHEDULE = re.compile(r"^(?:(?:THE\s+)?(?:(?:FIRST|SECOND|THIRD|FOURTH|FIFTH|SIXTH|"
                      r"SEVENTH|EIGHTH|NINTH|TENTH|ELEVENTH|TWELFTH|THIRTEENTH|FOURTEENTH|"
                      r"FIFTEENTH|SIXTEENTH|SEVENTEENTH)\s+)?(?:SCHEDULE|APPENDIX|ANNEXURE|FORM)"
                      r"(?:[\s–—-]+[A-Z\d]{1,5})?|Schedule[\s–—-]+[IVX\d]+)\s*[\]]?$")
FOOT = re.compile(r"^\s*(?:\d{1,3}\s*[.)]?\s*|\*\s+)(?:Subs\.|Ins\.|Omitted\b|Rep\.|Added\b|"
                  r"Amended\b|Substituted\b|Inserted\b|For the words|The words?|Original\b|See\s+|"
                  r"Cl\.|Proviso\b|Explanation\b|New section|Clause\b|w\.\s*e\.\s*f\.|ibid\.|"
                  r"Repealed\b|Vide\b|Section\s+\d+\s+(?:was |has been )?(?:inserted|omitted|subs)|"
                  r"The original\b|This (?:section|Act|clause) was|Numbered\b)", re.I)
RULE = re.compile(r"^\s*(?:_{8,}|─{8,}|—{8,}|-{10,})\s*$")
FOOTER = re.compile(r"^(?:Page\s+\d+\s+(?:of|/)\s+\d+|Updated (?:till|up to).*|"
                    r"(?:RGN\s+)?(?:Date|Uploaded\s+on)\s*[:.]?\s*\d{1,2}[./-]\d{1,2}[./-]\d{2,4}.*)$", re.I)
STARS = re.compile(r"^\s*\d*\s*[\[\]*.\s—_-]+\s*$")
DELETION = r"Omitted\b|Repealed\b|Rep\.(?=\s|$)|Rep(?=\s+by\b)"
BARE_DELETION = re.compile(rf"^\[?\s*(?:{DELETION})\s*[\].;:-]*$", re.I)
OMIT = re.compile(rf"^(?:\d+\s*)?\[?\s*(?P<kind>{DELETION})(?:\s+by\s+[^\[\]]+|,\s*ibid\.?)?"
                  r"\s*[\].;:-]*$", re.I)


def clean_pages(raw, footnotes=None):
    pages = raw.translate(TRANSLATE).split("\f")
    if pages and not pages[-1].strip():
        pages.pop()
    unfiltered = [p.splitlines() for p in pages]
    repeated = Counter()
    for lines in unfiltered:
        top = [l.strip() for l in lines if l.strip()][:2]
        repeated.update(set(top))
    cleaned = []
    for page_num, lines in enumerate(unfiltered, 1):
        # Footnotes may have no printed rule. Recover separate marker lines
        # and the *first* note in a block even if its wording is idiosyncratic.
        cut = len(lines)
        skip_mid_notes = set()
        for i, line in enumerate(lines):
            if i < min(4, len(lines) // 3):
                continue
            tail = next((v.strip() for v in lines[i+1:i+6] if v.strip()), "")
            if RULE.fullmatch(line) and (i > len(lines)*.38 and
                    (re.match(r"^\d{1,3}(?![\d.])|\*", tail) or not tail or FOOTER.match(tail))):
                cut = i
                break
            is_note = FOOT.match(line) or (
                re.fullmatch(r"\s*\d{1,3}\s*", line) and FOOT.match(line.strip() + " " + tail))
            if is_note and not SEC.match(line) and not re.fullmatch(
                    rf"\s*{LABEL}\s+(?:Omitted|Repealed)[.\s]*(?:\d{{1,3}})?",line,re.I):
                # Check if operative sections resume below a mid-page reprinted footnote
                # (e.g. Standards of Weights and Measures Act p. 11 before ss. 40–41).
                resumes = next((j for j in range(i + 1, len(lines))
                                if (sm := SEC.match(lines[j])) and not sm["paren"]
                                and re.match(r"^[A-Z]", sm["title"].strip())
                                and not FOOT.match(lines[j])), None)
                if resumes is not None:
                    j = i
                    while j < resumes:
                        s_j = lines[j].strip()
                        if not s_j:
                            break
                        if re.match(r"^\(\d+\)\s+[A-Z]", s_j):
                            break
                        skip_mid_notes.add(j)
                        j += 1
                    continue
                cut = i
                # Earlier notes separated from the body by a vertical gap.
                for k in range(i-1, max(-1, i-42), -1):
                    if re.match(r"^\s*(?:\d{1,2}(?:[A-Z][a-z]|\s+[A-Z]|\s*$)|\*\s*$)", lines[k]) and (
                            k >= 2 and not lines[k-1].strip() and not lines[k-2].strip()):
                        cut = k
                        break
                break
        if footnotes is not None:
            note = None
            for line in lines[cut:]:
                s = line.strip()
                if not s or RULE.fullmatch(line) or FOOTER.fullmatch(s) or s.isdigit():
                    continue
                if m := re.match(r"^(\d{1,3}|\*{1,3})\s*[.)]?\s+(.*)", s):
                    # Numbered quoted provisions stay in the prior note.
                    if not SEC.match(s) and (note is None or FOOT.match(s)):
                        note = dict(page=page_num, num=m[1], text=m[2], anchor_section="")
                        footnotes.append(note)
                        continue
                if note is not None:
                    note["text"] += " " + s
        # A continuation table's repeated caption may wrap across several
        # lines; the numbered column key marks its end, not a new provision.
        header=set()
        for i,line in enumerate(lines[:6]):
            if repeated[line.strip()]>=2 and re.match(r"^\s*(?:Serial|S\.?)\s*No\b",line,re.I):
                for j in range(i+1,min(i+9,len(lines))):
                    if re.fullmatch(r"\s*\(1\)(?:\s*\(\d+\)){1,}\s*",lines[j]):
                        header.update(range(i,j+1))
                        break
        out = []
        for k, line in enumerate(lines[:cut]):
            if k in skip_mid_notes:
                continue
            s = line.strip()
            if k in header or not s or FOOTER.fullmatch(s) or RULE.fullmatch(line) or re.fullmatch(r"\d+|[.*_]{1,3}", s):
                continue
            line = re.sub(r"\s+(?:RGN\s+)?(?:Date|Uploaded\s+on)\s*[:.]?\s*\d{1,2}[./-]\d{1,2}[./-]\d{2,4}\b.*$", "", line, flags=re.I)
            s = line.strip()
            if not s:
                continue
            if "_"*8 in s and re.match(r"^(?:Chapter|Schedule|Part)\b", s, re.I):
                continue
            if k < 5 and repeated[s] >= 3 and not (
                    SEC.match(s) or CONTENTS.fullmatch(s) or SCHEDULE.fullmatch(s) or
                    re.fullmatch(r'\[?(?:PART|DIVISION|CHAPTER)[ -]+[A-Z0-9]+\]?',s,re.I)):
                continue
            # Leave e.g. "section 1[...]" intact. A naked number followed
            # by a bracketed enactment is a marker, not the section label.
            line = re.sub(r"(?<!\w)(\d{1,2})(?=\[)",
                          lambda m: m[0] if re.search(r"(?:section|article|rule|clause)\s+$",
                                                      line[:m.start()], re.I) else "", line)
            out.append(line)
        cleaned.extend(out)
    return cleaned, len(pages)


def labels(m, expand=True):
    first = re.sub(r"[-‐‑–]", "", m["label"])
    end = re.sub(r"[-‐‑–]", "", m["end"]) if m["end"] else ""
    if expand and end:
        if first.isdigit() and end.isdigit() and 0 <= int(end) - int(first) <= 100:
            return [str(k) for k in range(int(first), int(end) + 1)]
        ma = re.fullmatch(r"(\d+)([A-Z])", end)
        if first.isdigit() and ma and ma[1] == first:
            return [first] + [f"{first}{chr(c)}" for c in range(ord("A"), ord(ma[2]) + 1)]
    return [first]


def boundary(lines):
    toc = next((i for i,s in enumerate(lines[:200]) if CONTENTS.fullmatch(s.strip())), None)
    first_one=None
    for i,l in enumerate(lines[:5000]):
        if toc is not None and i<=toc:continue
        # Never treat a "1. Short title" inside a Schedule (e.g. ORD-XXXIV-1977 p.4)
        # as the start of the main statutory body when an enactment ID/preamble already
        # appeared after the ToC. Do NOT break on schedule names listed inside the ToC itself.
        if first_one is not None and schedule_caption(l.strip()):
            if any(re.match(r"^(?:Preamble\.?\s*)?(?:WHEREAS\b|It is hereby enacted\b)", q.strip(), re.I)
                   or (ID.match(q.strip()) and q.strip().startswith(("ACT", "ORDINANCE", "ORDER", "REGULATION"))
                       and (k == 0 or not re.search(r"\b(?:of|under|by|in)\s*$", lines[first_one + k].strip(), re.I)))
                   for k, q in enumerate(lines[first_one+1:i])):
                break
        one=re.match(r"^\s*(?:\[+)?[1l][.,\s]+\s*(Short title|Title and extent|Title, commencement)\b",l,re.I)
        if not one:continue
        if first_one is None:
            if re.search(r"\bthis (?:Act|Ordinance|Code|Order)\b|\.\s*[—–_]|\(1\)",l,re.I):
                break
            first_one=i
        elif any(re.match(r'^\s*2[.,\s]+\s*\w',q) for q in lines[first_one:i]):
            window=lines[max(first_one+1,i-55):i]
            ids=[k for k,l in enumerate(window) if (match:=ID.match(l.strip())) and
                 not l.strip()[match.end():].strip(" ].,")]
            id_at=i-len(window)+ids[-1] if ids else i
            return toc if toc is not None else -1,id_at
    if toc is None:
        # Some Ministry editions have the entire contents list but no
        # extractable CONTENTS glyphs. The repeat of section 1 across the
        # enactment number/preamble proves that the first list isn't the law.
        front = next((i for i,l in enumerate(lines[:2400]) if ID.match(l) or
                      re.match(r"^(?:Preamble[.:]\s*)?WHEREAS\b",l.strip(),re.I)),None)
        if front is not None and any(re.match(r'^\s*1[.,\s]+\s*\w',s) for s in lines[:front]) and any(
                re.match(r'^\s*(?:\[)?1[.,\s]+\s*\w',s) for s in lines[front:front+140]):
            return -1,front
        return None,0
    # The ministry normally reprints the title and official number. Some
    # manuals instead reprint just the preamble or operative section 1.
    first = None
    for i in range(toc+1, len(lines)):
        s = lines[i].strip()
        if ID.match(s) or re.match(r"^(?:Preamble\.?\s*)?(?:WHEREAS\b|It is hereby enacted\b)", s, re.I):
            return toc, i
        m = SEC.match(s)
        if m and m['label'] == "1":
            if first is None:
                first = flat(m["title"]).lower()
            elif first[:12] == flat(m['title']).lower()[:12] or re.search(
                    r"\bthis (?:Act|Ordinance|Order|Code)\b", s, re.I):
                return toc, i
    # No identifiable operative text: never scan a contents-only document.
    return toc, len(lines)


def heading(text, toc_head):
    h = re.split(r"(?<=\.)\s*(?:[—–−‒_-]+|\(?[1a]\)|(?=[A-Z]))|"
                 r"\s*[—–−‒]{1,2}\s*|\.\s+\(|\.{1,2}__+|;\s*|:\s*\(", text, maxsplit=1)[0]
    h = h.strip(" ._—-[]")
    if toc_head and (not h or len(h) > 240):
        return toc_head
    return h[:240]


def deletion_status(word):
    return "omitted" if word.lower().startswith("omit") else "repealed"


def section_status(text):
    text = flat(text)
    if m := OMIT.fullmatch(text):
        return deletion_status(m["kind"])
    if STARS.fullmatch(text) and "*" in text:
        return "omitted"
    # Historical editions retain a bracketed former heading followed by an
    # editorial repeal citation. Do not infer repeal from an inline deletion.
    if m := re.fullmatch(rf"\[?[^]]{{1,400}}\]\s*[.—_-]*\s*\[?\s*(?P<kind>{DELETION})"
                         r"(?:\s+by\b.{1,500}|,\s*ibid\.?)[\].;:-]*", text, re.I):
        return deletion_status(m["kind"])
    return "inForce"


CHAPTER_ID = r"(?:[IVXLCDM]+|\d{1,3})[A-Z]?"
CHAPTER = re.compile(rf"^\[?\s*CHAPTER\s+(?P<chapter>{CHAPTER_ID})\b(?P<tail>.*)$", re.I)
CHAPTER_RANGE = re.compile(
    rf"^\[\s*Chapters?\s+(?P<first>{CHAPTER_ID})(?:\s+to\s+(?P<last>{CHAPTER_ID}))?"
    rf"\s+(?:(?:has|have)\s+been\s+)?(?P<kind>{DELETION})", re.I)
CHAPTER_DELETE = re.compile(rf"^\[?\s*(?P<kind>{DELETION})(?:\s+by\b|\s*[\].;:-]*$)", re.I)
CHAPTER_NOTE = "@@CHAPTER_DELETION "


def chapter_number(label):
    value, suffix = re.fullmatch(r"(?:([IVXLCDM]+|\d{1,3}))([A-Z]?)", label.upper()).groups()
    if value.isdigit():
        return int(value), suffix
    values = [{"I": 1, "V": 5, "X": 10, "L": 50, "C": 100, "D": 500, "M": 1000}[c]
              for c in value]
    return sum(-x if x < y else x for x, y in zip(values, values[1:] + [0])), suffix


def chapter_notices(lines, start):
    """Find explicit operative chapter deletions, preserving their scope and citation."""
    changes = {}
    resume = start
    for i in range(start, len(lines)):
        if i < resume:
            continue
        s = lines[i].strip()
        if schedule_caption(s):
            break
        end = i + 1
        if m := CHAPTER_RANGE.match(s):
            first, last, kind = m["first"], m["last"] or m["first"], m["kind"]
            while end < min(i + 5, len(lines)) and "]" not in lines[end - 1]:
                if SEC.match(lines[end]) or CHAPTER.match(lines[end].strip()):
                    break
                end += 1
            if "]" not in lines[end - 1]:
                continue
        elif m := CHAPTER.match(s):
            first = last = m["chapter"]
            tail = m["tail"].strip(" ._—–-")
            # Optional former chapter caption, then an editorial notice on
            # the same line or immediately below the chapter heading.
            if tail.startswith("[") and not CHAPTER_DELETE.match(tail) and "]" not in tail:
                while end < min(i + 4, len(lines)) and "]" not in tail:
                    if SEC.match(lines[end]) or CHAPTER.match(lines[end].strip()):
                        break
                    tail += " " + lines[end].strip()
                    end += 1
            tail = re.sub(r"^\[(?!Omitted\b|Repealed\b|Rep\.)[^]]+\]\s*", "", tail, flags=re.I)
            note = tail
            if not note and end < len(lines):
                note = lines[end].strip().removeprefix(CHAPTER_NOTE)
                end += 1
            if not (d := CHAPTER_DELETE.match(note)):
                continue
            kind = d["kind"]
            while (end < min(i + 5, len(lines)) and not lines[end - 1].rstrip().endswith((".", "]"))
                   and lines[end].lstrip()[:1].isalpha()
                   and not CHAPTER.match(lines[end].strip()) and not schedule_caption(lines[end].strip())):
                end += 1
        else:
            continue
        resume = end
        changes[i] = (end, dict(first=first.upper(), last=last.upper(), status=deletion_status(kind),
                                text=flat(" ".join(line.removeprefix(CHAPTER_NOTE) for line in lines[i:end]))))
    return changes


DEF = re.compile(r'''["']([A-Za-z][\w '/&.-]{0,72}?)["']\s*,?\s*(?:shall\s+)?(?:means?|includes?)\b''', re.I)

SUB_MARK = re.compile(r"(?:^|[.;]\s*|,\s*-\s*|[\uf02d─⸻⸺⎯―—–−_:]\s*|[.]\s*-|(?<=\))\s+(?=\([a-z])|"
                      r"(?<=[A-Za-z])\s+(?=\(1\)\s+[A-Z]))"
                      r'''[\s\["']*\(\s*\[?\s*(\d{1,3}[A-Za-z]{0,3}|[a-z]{1,8}|I)\s*\]?\s*\)''')
ROMAN_SUB = re.compile(r"(?=[ivxl])(?:l?x{0,3}|xl)(?:ix|iv|v?i{0,3})(?:[ab])?$")
SPECIAL_SUB = re.compile(r"(?:^|\[|[:;]\s*)\s*(Provided\s+(?:further\s+|also\s+)?that\b|Explanation\b)",re.I)
SUB_DELETION = "@@SUBDELETION "


def subdivision_status(body):
    if re.fullmatch(r"[\s.\[\]\d—–_-]*\*[\s.*\[\]—–_-]*",body):
        return 'omitted'
    notice=re.fullmatch(r"\s*[\[. —_-]*(Omitted\b|Repealed\b|Rep\.?)(?:\s+(?:by|vide|through)\b[^]]*)?[\s\].;,—–_-]*",body,re.I)
    return ('omitted' if notice[1].lower()=='omitted' else 'repealed') if notice else 'inForce'


def roman_int(s):
    s = re.sub(r"[ab]$", "", s.lower())
    vals = {"i": 1, "v": 5, "x": 10, "l": 50, "c": 100}
    if not s or any(c not in vals for c in s):
        return None
    nums = [vals[c] for c in s]
    return sum(-x if x < y else x for x, y in zip(nums, nums[1:] + [0]))


def subdivisions(pieces, definitions=False):
    """Use layout boundaries for definitions of designators, not their uses in prose.
    Offsets are in the same flattened operative string that citations() reads.
    Preserves duplicate numbered subdivision occurrences so Lean duplicateSubPaths
    reflects actual printed repetitions rather than a deduplicated dictionary."""
    lines=[flat(p) for p in pieces if p.strip()]
    text=' '.join(p for p in lines if not p.startswith(SUB_DELETION))
    marks=[];special=[];offset=0;deletions={}
    for line in lines:
        if line.startswith(SUB_DELETION):
            value,status,*check=line[len(SUB_DELETION):].split()
            if check and not any(value in range_values(m[0]) and ' of section ' not in text[m.end():m.end()+14].lower()
                                 for m in re.finditer(rf"\bomission of sub[\s-]*sections?\s*{PIN_ATOM}(?:{PIN_JOIN}{PIN_ATOM})*",text,re.I)):
                continue
            deletions[len(marks)]=status
            marks.append((offset,offset,value))
            continue
        for m in SUB_MARK.finditer(line):
            pos=offset+m.start(1)-1
            # A wrapped reference can start a physical PDF line with "(2)".
            if re.search(r"\b(?:sections?|clauses?|paragraphs?|rules?|articles?|items?|entries|serial no\.)\s*\[?$",
                         text[max(0,pos-28):pos],re.I):
                continue
            val = m[1]
            # Uppercase "(I)" is only an OCR/typeset glyph for "(1)" when no numeric subsection
            # is open yet (e.g. Merchant Shipping s.13: "(I) ... (a)-(d) ... (2)").
            if val == 'I':
                if any(v[0].isdigit() for _, _, v in marks):
                    continue
                val = '1'
            marks.append((pos,offset+m.end(),val))
        if not marks:
            # Handle missing opening parenthesis on first subsection right after heading
            # (e.g. ORD-XXXII-1960 s.6: "Power to ... . 1) In the event of war...").
            m_open = re.search(r"(?:^|[.—–\-])\s*(1)\)\s+(?=[A-Z])", line)
            if m_open:
                marks.append((offset + m_open.start(1), offset + m_open.end(1) + 1, "1"))
        if lines and re.match(r'^Short title\b',lines[0],re.I):
            # In some Gazette short-title provisions the following two
            # subsections use "2." and "3." rather than "(2)" and "(3)".
            m=re.match(r'^\s*([23])[.]\s+(?:It extends|It shall come into force)\b',line,re.I)
            if m and marks and marks[-1][2]==str(int(m[1])-1):
                marks.append((offset,offset+m.end(1)+1,m[1]))
        for m in SPECIAL_SUB.finditer(line):
            special.append((offset+m.start(1),'prov' if m[1].lower().startswith('provided') else 'expl','inForce'))
        offset+=len(line)+1
    ss=sub_num=letter=roman=outer_roman=''; locations=[]; entries=[]; terms=[]
    nested_num_defs = False
    # Detect top-level Roman-numbered definition lists like Securities Act s.2 ((i)..(lxviii))
    # so inner "(1)/(a)/(b)" sub-lists do not hijack subsequent top-level Roman clauses.
    top_roman_mode = bool(marks and marks[0][2] == 'i' and any(v == 'ii' for _, _, v in marks[1:12]))
    top_roman_val = 0
    # Detect implicit unnumbered first subsection: no "(1)" precedes the first
    # numeric mark "(2)", and substantive operative prose opens the section before "(2)"
    # (including sections whose opening clauses "(a)..(k)" sit before "(2)").
    first_num = next(((pos, val) for pos, _, val in marks if val[0].isdigit()), None)
    if (not top_roman_mode and first_num and first_num[1] == '2' and first_num[0] > 40
        and re.search(r"\b(?:shall|may|means|includes|consists|comprises|constitutes|applies|is|are|has|have)\b",
                      text[:first_num[0]], re.I)):
        ss='1';locations.append((0,'1'));entries.append((0,'1','inForce'))
    for i,(start,end,value) in enumerate(marks):
        # A misprinted digit one has no numeric parent and is followed by
        # subsection (2), possibly after (1)'s own lettered clauses.
        if value=='l' and not ss and (not letter or i==0):
            nxt=next((v for _,_,v in marks[i+1:] if v[0].isdigit()),None)
            if nxt=='2':value='1'
        # Conversely, OCR "(1)" immediately after clause "(k)" inside an already-open
        # numeric subsection is lowercase letter "l" (e.g. Admiralty s.3(2), University Acts).
        if value=='1' and ss and letter=='k':
            value='l'
        # Companies Act s.2(1): subsection (1) introduces a numbered list of
        # definitions "(1) 'advocate' ...", "(2) 'alter' ...", ..., "(74) ...".
        if definitions and value=='1' and ss=='1' and not sub_num and not letter and not roman and not nested_num_defs:
            after_mark = text[end:end+120]
            if re.match(r'''^\s*["'][A-Za-z]''', after_mark):
                nested_num_defs = True
        rv = roman_int(value) if ROMAN_SUB.fullmatch(value) else None
        is_top_roman_step = (
            top_roman_mode and rv is not None and
            (top_roman_val == 0 and rv == 1 or (top_roman_val > 0 and top_roman_val < rv <= top_roman_val + 4))
            and not (len(value) == 1 and letter and ord(value) == ord(letter) + 1)
        )
        if is_top_roman_step:
            ss = sub_num = letter = outer_roman = ''
            roman = value
            top_roman_val = rv
        elif value[0].isdigit():
            if nested_num_defs:
                # Stay nested under subsection (1) while numbered definitions continue;
                # exit only on subsection (2) that is NOT a quoted definition.
                after_mark = text[end:end+120]
                if value == '2' and not re.match(r'''^\s*["'][A-Za-z]''', after_mark) and not re.match(r'''^\s*\[?\s*\*''', after_mark):
                    nested_num_defs = False
                    ss=value.upper();sub_num=letter=roman=outer_roman=''
                else:
                    sub_num=value.upper();letter=roman=outer_roman=''
            else:
                ss=value.upper();sub_num=letter=roman=outer_roman=''
        elif (ROMAN_SUB.fullmatch(value) and
              not (len(value)==len(letter)==1 and ord(value)==ord(letter)+1) and
              not (value == 'l' and roman not in ('xlix', 'xlviii')) and
              (value=='i' or roman or (len(value)>1 and value not in ('xx','xxx')))):
            if outer_roman and value!='i':
                outer_roman=letter=''
            roman=value
        else:
            if roman and not letter:
                previous=text[marks[i-1][1]:start] if i else ''
                # An independent direction after a finished roman list
                # introduces its own coordinate (a), (b) (Companies s.244).
                outer_roman='' if re.search(r';\s*(?:the|such|a)\b[^;]{0,90}\b(?:shall|must|may)\b[^;]*$',previous,re.I) else roman
            letter=value;roman=''
        path='/'.join(x for x in (ss,sub_num,outer_roman,letter,roman) if x)
        locations.append((start,path))
        stop=marks[i+1][0] if i+1<len(marks) else len(text)
        if special:
            stop=next((p for p,_,_ in special if end<=p<stop),stop)
        entries.append((start,path,deletions.get(i) or subdivision_status(text[end:stop].strip())))
    # Attach provisos/explanations under their active subsection when one is open,
    # keeping distinct subsections' provisos separately addressable (e.g. 1/prov vs 3/prov).
    scoped_special = []
    loc_idx = 0
    active_ss = ''
    for pos, kind, st_val in sorted(special, key=lambda r: r[0]):
        while loc_idx < len(locations) and locations[loc_idx][0] <= pos:
            first_comp = locations[loc_idx][1].split('/')[0]
            if first_comp[:1].isdigit():
                active_ss = first_comp
            loc_idx += 1
        sp_path = f"{active_ss}/{kind}" if active_ss else kind
        scoped_special.append((pos, sp_path, st_val))
    if definitions:
        for m in DEF.finditer(text):
            term=flat(m[1]); terms.append(term)
            scoped_special.append((m.start(),'def:'+term,'inForce'))
    # Preserve all numbered subdivision occurrences (including genuine printed duplicates);
    # deduplicate only unnumbered special markers (prov/expl/def:).
    out = []
    seen_unnumbered = set()
    for _, path, status in sorted(entries + scoped_special, key=lambda row: row[0]):
        term_comp = path.rsplit('/', 1)[-1]
        is_unnumbered = term_comp in ('prov', 'expl') or term_comp.startswith('def:')
        if is_unnumbered:
            if path in seen_unnumbered:
                continue
            seen_unnumbered.add(path)
        out.append(dict(path=path, status=status))
    return out, locations, terms

def schedule_caption(s):
    # Mixed-case hyphenated headings ("Schedule-I", "Schedule-II") must not end
    # with a sentence period (ruling out wrapped prose like "...in\nSchedule-II.").
    raw_stripped = s.strip()
    if re.match(r"^Schedule[\s–—-]", raw_stripped) and raw_stripped.endswith("."):
        return ""
    # Brackets are often literal amendment marks around the schedule number.
    q=re.split(r"\.\s*(?:[—–_-]+|\[)",s,maxsplit=1)[0]
    q=re.sub(r"[\[\]]", "", q).strip(" .").strip()
    if not SCHEDULE.fullmatch(q):
        return ""
    # Accept mixed-case headings only when explicitly hyphenated ("Schedule-I")
    # with no sentence period, not bare prose words or wrapped citations.
    if q != q.upper() and not re.fullmatch(r"Schedule-[IVX\d]+", q):
        return ""
    return q


def schedule_ordinal(s):
    ordinals=("FIRST SECOND THIRD FOURTH FIFTH SIXTH SEVENTH EIGHTH NINTH TENTH "
              "ELEVENTH TWELFTH THIRTEENTH FOURTEENTH FIFTEENTH SIXTEENTH SEVENTEENTH").split()
    for n,word in enumerate(ordinals,1):
        if re.search(rf'\b{word}\s+SCHEDULE',s,re.I):return n
    m=re.search(r'\bSCHEDULE[\s–—-]+([IVX]+|\d+)$',s,re.I)
    if m:
        if m[1].isdigit():return int(m[1])
        values={'I':1,'V':5,'X':10};a=[values[x] for x in m[1].upper()]
        return sum(-x if x<y else x for x,y in zip(a,a[1:]+[0]))
    return None


def head_agrees(title,body):
    words=lambda x:re.findall('[a-z0-9]+',x.casefold())[:4]
    a,b=words(title),words(body)
    return bool(a and b and (a[:2]==b[:2] or (len(a)==1 and a[0]==b[0])))


def manual_sections(lines):
    """The establishment manual is a compilation of numbered instructions
    inside chapters, not one Act with thousands of interpolated sections."""
    blocks=[];sections=[];chapter=0;active=None
    for s in lines:
        s=s.strip()
        h=re.fullmatch(r'CHAPTER[\s–-]+0*(\d+)',s,re.I)
        if h:
            chapter=int(h[1]);active=None
            continue
        m=re.match(r"(?:Sl\.?\s*No\.?\s*(\d+(?:\.\d+)*)\s*[:.]?\s*(.*)|(\d+\.\d+)\s+([A-Z].*))$",s,re.I)
        if not chapter:continue
        if m:
            label=m[1] or m[3]; head=m[2] or m[4] or ''
            if not re.search(r'\.{3,}|\d+\s*-\s*\d+\s*$',head):
                active=len(blocks)
                sections.append(dict(ctx=f'ch{chapter}',label=label,heading=head[:200],status="inForce",omitted=False,subs=[]))
                blocks.append([head])
            else:active=None
        elif active is not None:blocks[active].append(s)
    for rec,pieces in zip(sections,blocks):
        rec['subs'],rec['_locations'],_=subdivisions(pieces)
    return sections,[flat(' '.join(parts)) for parts in blocks],[],[],0


def structure(lines, split=None, chapter_changes=None, source_texts=None):
    if any("ESTACODE"==s.strip().upper() for s in lines[:12]) and any(
            "compilation" in s.lower() for s in lines[:150]):
        return manual_sections(lines)
    toc, start = split if split is not None else boundary(lines)
    if chapter_changes is None:
        chapter_changes = chapter_notices(lines, start)
    toc_heads, toc_chapters = {}, {}
    chapter = None
    if toc is not None:
        for i in range(toc+1, start):
            line = lines[i]
            if schedule_caption(line.strip()):
                break
            if match := CHAPTER.match(line.strip()):
                chapter = chapter_number(match["chapter"])
            m = SEC.match(line)
            if not m:
                bare=re.match(rf"^\s*({LABEL})\s+((?:[A-Z]|\[(?:Omitted|Repealed)\b)[^\n]+)$",line)
                if bare:m=SEC.match(bare[1]+". "+bare[2])
            if m:
                row_chapter = chapter
                # Some contents put an omitted chapter's section range just
                # before its heading, followed by an explicit deletion banner.
                if m["end"] and (status:=section_status(m["title"])) != "inForce" and i+2 < start:
                    next_chapter = CHAPTER.match(lines[i+1].strip())
                    if next_chapter and section_status(lines[i+2]) == status:
                        row_chapter = chapter_number(next_chapter["chapter"])
                for lab in labels(m, expand=True):
                    toc_heads.setdefault(lab, flat(m['title']).strip(" ."))
                    toc_chapters.setdefault(lab, row_chapter)
    operative_labels=set()
    for l in lines[start:]:
        if schedule_caption(l.strip()):break
        if (actual:=SEC.match(l)) and actual['title'] and re.match(r"""^[\[("'A-Za-z*]""",actual['title']):
            operative_labels.update(labels(actual))
    ctx, nsch = "body", 0
    records, blocks, defs, source_heads = [], [], [], []
    current, previous, seen = None, "", set()
    hist, divisions, nested_rule, range_groups = [], {}, False, []
    def begin(label,head,status=None,source=None,synthesized=False):
        rec = dict(ctx=ctx,label=label,heading="",status=status,subs=[])
        if synthesized:
            rec["synthesized_from_toc"] = True
        records.append(rec)
        blocks.append([head])
        source_heads.append(source if source is not None else head)
        return len(records)-1
    resume = start
    for i in range(start, len(lines)):
        if i < resume:
            continue
        if i in chapter_changes:
            resume, change = chapter_changes[i]
            current = None
            first, last = chapter_number(change['first']), chapter_number(change['last'])
            for lab, ch in toc_chapters.items():
                if ch is not None and first <= ch <= last and lab not in operative_labels and (ctx,lab) not in seen:
                    begin(lab, toc_heads[lab], status=change['status'], synthesized=True)
                    seen.add((ctx,lab))
            continue
        line = lines[i]
        s = line.strip()
        if s.startswith(CHAPTER_NOTE):
            continue
        if s.startswith('@@DELETION '):
            # This marker can only be supplied by the PDF layout pass when a
            # raised note number adjoins an otherwise blank operative line.
            # The note names the omitted section. Independently require the
            # contents to identify the same label as omitted, not active.
            restored=SEC.match(s.removeprefix('@@DELETION '))
            if restored and ctx=='body':
                for lab in labels(restored, expand=True):
                    if (re.match(r"^\[?\s*(?:Omitted|Repealed)\b",toc_heads.get(lab,''),re.I)
                            and (ctx,lab) not in seen and lab not in operative_labels):
                        begin(lab, restored["title"])
                        seen.add((ctx,lab))
                        hist.append(int(re.match(r'\d+',lab)[0]))
                        current=None
            continue
        sch=schedule_caption(s)
        if sch and records:
            if sch.casefold() == previous:
                continue
            nsch = schedule_ordinal(sch) or nsch+1
            ctx, previous, current = f"sch{nsch}", sch.casefold(), None
            divisions={};nested_rule=False
            continue
        if ctx!='body':
            q=s.strip('[] ').strip()
            unit=re.match(r"^(Part\b|Division|Order|Section)\s*[-–—:]*\s*([IVXLCDM]+|\d+|[A-Z0-9]+)\b(.*)$",q,re.I)
            if unit and (unit[1].lower()!='section' or unit[2].isalpha()) and (
                    unit[1].lower()!='order' or re.fullmatch(r"[IVXLCDM]+[A-Z]?|\d+[A-Z]?", unit[2])) and (
                    not unit[3].strip() or re.match(r"^[.:—–-]",unit[3]) or re.match(r"^Section[-–]",q)):
                rank={'part':0,'division':1,'order':1,'section':2}[unit[1].lower()]
                divisions={k:v for k,v in divisions.items() if k<rank}
                divisions[rank]=unit[1].lower()+unit[2].upper()
                nested_rule=False
                current=begin('/'.join(divisions.values()),unit[3].strip(' .:—–-'),source=s)
                continue
            roman=re.match(r"^([IVX]+)\.\s+(Ordinary Powers|Additional Powers|Powers of)\b",q,re.I)
            if roman:
                # An editorial '[Omitted]' after a Schedule part heading
                # describes the part, and isn't an operative cross-reference.
                current=None;continue
            item=re.match(r"^\s*\[?\((\d+[A-Z]*|[a-z]{1,8})\)\s*(.+)",s)
            if item and current is not None:
                last=records[current]['label'].split('/')[-1]
                # Keep parenthesized sub-rules "(2)" subordinate to an open numbered
                # rule inside CPC Orders (e.g. Order IX rule 13(2) stays in orderIX/13).
                if (last[:1].isdigit() and (item[1].isalpha() or divisions.get(1, '').startswith('order')) or
                    re.match(r'^of (?:section|sub[- ]?section|clause|this|the)\b',item[2],re.I)):
                    item=None
            if item and divisions and not nested_rule:
                current=begin('/'.join([*divisions.values(),item[1]]),item[2],source=s);continue
        # PECA prints some inserted sections as "(2G) Powers..." while the
        # official contents prints "2G. Powers...". Require non-empty heading agreement
        # so an empty TOC row never hijacks a subsection like ORD-XXV-1961 "(3) [* * *]".
        pm=re.match(rf"^\[?\(({LABEL})\)\s+(.+)",s)
        if pm and len(toc_heads.get(pm[1], "").strip()) >= 4 and flat(pm[2]).lower().startswith(toc_heads[pm[1]].lower()[:10]):
            line=pm[1]+". "+pm[2]
        # Gazette text layers confuse lowercase L / uppercase I and digit 1,
        # or enclose the label in its own editorial brackets. Use the actually
        # printed heading to corroborate, never instantiate a contents row.
        line=re.sub(r"^(?:(?:\d{1,3}[a-z]?\s*,\s*)+\d{0,3}[a-z]?\s*(?=\[)|\*+(?=\s*\d))","",line.strip())
        line=re.sub(r"^\[+\((?=\d{1,3}[A-Z]+\.\s+[A-Z])", "[",line)
        if ctx=='body' and not hist and toc_heads.get('1','').casefold() == "short title" and re.match(
                r"^Short title[.,]\s+This (?:Act|Ordinance) (?:may|shall) be called\b",s,re.I):
            line="1. "+line
        # The section number is explicit, even where the typeset edition
        # leaves its full stop out of an otherwise purely asterisk row, or wraps
        # it as "[(3)* * * *]" (SUPARCO Ordinance ss. 3-6, 21-22). Keep unbracketed
        # subsection deletions like "(3) [* * *]" inside their enclosing section.
        if ctx=='body' and (star:=re.fullmatch(rf"(\[?\s*\(?)({LABEL})\)?\s*([*.\s\]]+)",line)) and "*" in star[3]:
            prefix_tok = star[1].strip()
            star_num = int(re.match(r"\d+", star[2])[0])
            if not prefix_tok.endswith("(") or (
                prefix_tok.startswith("[(")
                and star[2] in toc_heads
                and bool(re.search(r"omitted|repeal|\*", toc_heads[star[2]], re.I))
                and bool(hist)
                and star_num == hist[-1] + 1
            ):
                line=star[2]+". "+star[3]
        if ctx=='body' and hist and (expected:=toc_heads.get(str(hist[-1]+1))):
            # Some historic PDFs print the operative heading with no numeric
            # label at all. Require its complete distinctive contents heading,
            # the correct sequence, and an operative punctuation boundary.
            fragment=re.split(r'[.—–]',s,maxsplit=1)[0].strip()
            if len(fragment)>25 and not fragment.isupper() and fragment.casefold()==expected.casefold():
                line=str(hist[-1]+1)+'. '+line
        odd=re.match(r"^[\[\s]*([\dIl][\dIlA-Z]{0,8})(?:\.|\]|\s+\[|\s+)\s*(.+)",line)
        if odd:
            variants={odd[1],odd[1].replace("l","1"),odd[1].replace("I","1"),
                      odd[1].replace("l","1").replace("I","1")}
            for v in sorted(variants):
                h=toc_heads.get(v,"").lower().strip("[]")[:20].rstrip(" .")
                if h and flat(odd[2]).lower().lstrip("[").startswith(h):
                    line=v+". "+odd[2];break
        m = SEC.match(line)
        # Never treat a wrapped cross-reference ("...of section\n24. ...") as a new section heading.
        if m and current is not None and ctx == "body" and blocks[current]:
            prev_tail = blocks[current][-1].rstrip()
            if re.search(r"\b(?:under|of|in|to|by|from|see)\s+sections?$", prev_tail, re.I):
                m = None
        if (m and current is not None and re.match(r'''^\s*["']\s*\d''',line)
                and AMEND_DIRECTION.search(flat(" ".join(blocks[current][-4:])))):
            # A numbered replacement printed in quotation marks belongs to
            # the host amendment, not to the host's sequence of sections.
            m=None
        if m and m['paren']:
            m_num = int(re.match(r'\d+', m['label'])[0])
            ok_seq = (not hist) or (m_num == hist[-1] + 1) or (m_num == hist[-1] and m['label'][-1].isalpha())
            if (ctx!='body' or not ok_seq
                or (m['label'] in toc_heads and not head_agrees(toc_heads[m['label']], m['title']))):
                m=None
        if m:
            title_status=section_status(m['title']) if m['end'] else 'inForce'
            labs = labels(m)
            # Prevent page numbers, decimal table entries, and embedded
            # enumerations in illustrations from becoming fake provisions.
            if re.match(r"^\d(?:\d|\.)", m['title']):
                m = None
            elif ctx=="body" and labs[0] in toc_heads and not head_agrees(toc_heads[labs[0]],m['title']) and (
                    re.match(r"^\[?\d+[,;:)\s\[]|^(?:It shall|It extends|This Act shall)",m['title']) or
                    re.match(r'^[a-z]',m['title']) or
                    hist and abs(int(re.match(r'\d+',labs[0])[0])-hist[-1])>2 and
                    not re.search(r"\.\s*[—–_-]|\[\s*(?:Omitted|Repealed|\*)",m['title'],re.I)):
                m=None
            elif ctx == 'body' and (ctx,labs[0]) in seen and (
                    not hist or hist[-1]!=int(re.match(r'\d+',labs[0])[0]) or
                    not re.search(r'\.[—–_-]|[.—]\s*\(1\)',m['title'])):
                m=None
            elif ctx == "body" and hist:
                num = int(re.match(r"\d+", labs[0])[0])
                operative=bool(re.match(r"^[A-Z]",m['title']) and re.search(r"\.\s*[—–_-]",m['title']))
                if labs[0] not in toc_heads and (num < hist[-1] or num > hist[-1]+
                        (12 if operative or not toc_heads else 1)):
                    m = None
        if m:
            if ctx!='body':
                nested_rule=bool(re.match(r'^\s*\(1\)',m['title']) or
                                 re.search(r"\b(?:rules|following|namely|as follows)\s*[:—-]$",m['title'],re.I))
            first = len(records)
            for lab in labs:
                seen.add((ctx,lab))
                if ctx == "body":
                    hist.append(int(re.match(r"\d+",lab)[0]))
                current=begin('/'.join([*divisions.values(),lab]) if divisions else lab,m['title'],
                              status=title_status if title_status != "inForce" else None,source=s)
            if title_status != "inForce":
                current = None
            elif len(labs)>1:
                range_groups.append((first,len(records)))
        elif current is not None:
            blocks[current].append(s)
    texts = []
    for first,end in range_groups:
        status = section_status(" ".join(blocks[end-1]))
        if status != "inForce":
            for rec in records[first:end]:
                rec["status"] = status
    for rec, pieces, source in zip(records, blocks, source_heads):
        # Exclude chapter banners (common after the last sentence of a section).
        while len(pieces)>1 and (pieces[-1].isupper() or re.fullmatch(r"[.\s_*—\[\]]+",pieces[-1]) and "*" not in pieces[-1]):
            pieces.pop()
        printed_pieces=[p for p in pieces if not p.startswith(SUB_DELETION)]
        text = flat(" ".join(printed_pieces))
        texts.append(text)
        toc_head = toc_heads.get(rec["label"], "") if rec["ctx"]=="body" else ""
        rec["heading"] = heading(text, toc_head)
        rec["status"] = rec["status"] or section_status(text)
        rec["omitted"] = rec["status"] != "inForce"
        if source_texts is not None:
            source_texts.append(flat(" ".join([source, *printed_pieces[1:]])) if not rec["omitted"] else "")
        if rec["omitted"]:
            continue
        definitions=re.match(r"^(?:Definitions?|Interpretations?)\b",rec["heading"],re.I)
        rec['subs'],rec['_locations'],terms=subdivisions(pieces,definitions)
        defs.extend(terms)
    # A numbered item is independently addressable by its historical schedule
    # site. It is also a child of its printed Part/Division in the path tree.
    parents={};children=defaultdict(dict)
    for i,rec in enumerate(records):
        if not rec['ctx'].startswith('sch'):continue
        label=rec['label'];head,_,child=label.rpartition('/')
        parent=parents.get((rec['ctx'],head))
        if parent is not None:
            values=children[parent]
            status=rec.get('status','omitted' if rec['omitted'] else 'inForce')
            if values.get(child)!='inForce':values[child]=status
            for sub in rec['subs']:
                path=child+'/'+sub['path']
                if values.get(path)!='inForce':values[path]=sub['status']
        parents[rec['ctx'],label]=i
    for i,extra in children.items():
        known={s['path'] for s in records[i]['subs']}
        records[i]['subs'].extend(dict(path=p,status=v) for p,v in extra.items() if p not in known)
    return records, texts, list(toc_heads), uniq(defs), start


TYPE = {"act":"ACT","ordinance":"ORD","regulation":"REG","order":"PO",
        "president's order":"PO","presidents order":"PO","p.o.":"PO","code":"ACT"}


def identify(st, lines=(), start=0):
    official=TYPE.get((st['act_type'] or '').lower())
    for l in lines[max(0,start-5):start+60]:
        m = ID.match(l.strip())
        if m and not l.strip()[m.end():].strip(" ].,"):
            typ=TYPE.get(flat(m['type']).lower(),'PO')
            if official and official!=typ:continue
            st["act_number"] = flat(m[0]).lstrip("0123456789[ ")
            return f"{typ}-{m['num'].upper()}-{m['year']}"
    m = re.fullmatch(rf"\s*(?:[A-Za-z. ]+No\.?\s*)?({NUMBER})\s+of\s+({YEAR})\s*", st["act_number"] or "", re.I)
    k = TYPE.get((st['act_type'] or '').lower())
    if m and k:
        return f"{k}-{m[1].upper()}-{m[2]}"
    slug = re.sub(r"[^a-z0-9]+","-",st["title"].lower()).strip("-")
    return f"PK-{st['year'] or 'UNDATED'}-{slug.upper()}"


def metadata(x):
    st = {k:x.get(k) or "" for k in ("title","act_number","act_type","pdf_file","pdf_url","detail_url","sha256")}
    # Repair legacy CP1252 0x92 replacement chars in archived titles (e.g. Women's Rights).
    if "\ufffd" in st["title"]:
        st["title"] = st["title"].replace("\ufffd", "'")
    st.update(year=x.get("year_from_title") or 0,slug=x.get("id") or re.sub(r"\W+","-",st["title"].lower()).strip("-"),
              pages=0, image_only_pages=0, extraction_status="error",contents_sections=[],sections=[],defs=[],internalRefs=[],externalRefs=[],constitutionRefs=[],defRefs=[],chapter_omissions=[],section_texts={},footnotes=[])
    if not st['year']:
        ym = re.search(YEAR,st['act_number'] or st['title'])
        st['year'] = int(ym[0]) if ym else 0
    return st


def file_sha256(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


_COVER_STOP = {"the","of","and","act","ordinance","order","code","pakistan","west","federal",
               "amendment","amendments","rules","regulations","to","in","for","a","an","on","by","with"}


def printed_cover_title(raw_first_pages):
    """Extract an explicit printed statute title (joining wrapped header lines)."""
    lines = [flat(l).strip(" .[]") for l in raw_first_pages.splitlines()[:35]]
    for i, s in enumerate(lines):
        if re.search(rf"\b(?:Act|Ordinance|Order|Code)\s*,?\s*{YEAR}\b", s, re.I) and 10 <= len(s) <= 140:
            if not re.match(r"^(?:An\s+Act|An\s+Ordinance|WHEREAS|Page\s+\d+|1\.)", s, re.I):
                parts = [s]
                for j in range(i - 1, max(-1, i - 3), -1):
                    prev = lines[j]
                    if not prev or re.match(r"^(?:Page\s+\d+|CONTENTS|SECTIONS|\d+)$", prev, re.I):
                        break
                    parts.insert(0, prev)
                return flat(" ".join(parts))
    return ""


def is_wrong_pdf_attachment(manifest_title, printed_title):
    """Detect an upstream misattached PDF whose printed title names a completely unrelated statute."""
    if not printed_title:
        return False
    clean_m = re.sub(r"\s*\((?:as amended|updated|under review|same as on|as on|amended up to)[^)]*\)", "", manifest_title, flags=re.I)
    mt = {w for w in re.findall(r"[a-z]{4,}", clean_m.lower()) if w not in _COVER_STOP}
    pt = {w for w in re.findall(r"[a-z]{4,}", printed_title.lower()) if w not in _COVER_STOP}
    if len(mt) < 2 or len(pt) < 2:
        return False
    # Allow minor spelling variants (e.g. Insolvancy vs Insolvency, SugarCane vs Sugar-Cane) via 4-char prefix
    for a in mt:
        for b in pt:
            if a == b or a[:4] == b[:4] or a in b or b in a:
                return False
    return True


def extract(job):
    root,x=job
    st=metadata(x)
    st['code']=identify(st)
    if not x.get('is_valid_pdf'):
        err = x.get('error')
        err_msg = err.get('error', '') if isinstance(err, dict) else str(err or '')
        if '404' in err_msg:
            st['extraction_status']='upstream_404'
            return st,[]
        if err:
            return st,[]
        raise ValueError(f"Manifest row {st['code']} has is_valid_pdf=False without an upstream error")
    if not st['pdf_file']:
        raise ValueError(f"Manifest row {st['code']} has is_valid_pdf=True without pdf_file")
    path = Path(root)/st['pdf_file']
    if not path.is_file():
        raise FileNotFoundError(f"Expected archived PDF missing on disk for {st['code']}: {path}")
    if not st['sha256']:
        raise ValueError(f"Manifest row {st['code']} has is_valid_pdf=True without sha256")
    actual_sha = file_sha256(path)
    if actual_sha != st['sha256']:
        raise ValueError(f"PDF SHA-256 mismatch for {st['pdf_file']}: manifest {st['sha256']} != disk {actual_sha}")
    res=subprocess.run(["pdftotext","-layout","-enc","UTF-8",str(path),"-"],capture_output=True,timeout=240)
    if res.returncode:
        raise RuntimeError(f"{st['slug']}: pdftotext exit {res.returncode}")
    raw=res.stdout.decode('utf-8',errors='replace')
    raw_pages = raw.split('\f')
    if raw_pages and not raw_pages[-1].strip():
        raw_pages.pop()
    st['pages'] = len(raw_pages)
    # Count image-only pages (embedded image + negligible non-header/footer text) BEFORE
    # the scanned_or_empty early return so wholly scanned PDFs (e.g. ORD-X-2025) are counted.
    gazette_hdr = re.compile(r"^(?:\[?PART\s+[IVX]+\]?\s*)?(?:\d+\s+)?THE\s+GAZETTE\s+OF\s+PAKISTAN\b.*$", re.I)
    with fitz.open(path) as img_doc:
        img_only = 0
        for pg_i, pg in enumerate(img_doc):
            if pg.get_images(full=False):
                pg_txt = raw_pages[pg_i] if pg_i < len(raw_pages) else ""
                non_footer = " ".join(
                    l.strip() for l in pg_txt.splitlines()
                    if l.strip() and not FOOTER.fullmatch(l.strip()) and not gazette_hdr.fullmatch(l.strip())
                )
                if sum(c.isalnum() for c in non_footer) < 25:
                    img_only += 1
        st["image_only_pages"] = img_only
    if sum(c.isalnum() for c in raw)<150:
        st['extraction_status']='scanned_or_empty'
        return st,[]
    # Check for upstream misattached PDF (e.g. ROPA 1976 serving Sardari Abolition Act PDF)
    cover = printed_cover_title("\n".join(raw_pages[:2]))
    if is_wrong_pdf_attachment(st["title"], cover):
        st["extraction_status"] = "upstream_wrong_pdf"
        st["pdf_printed_title"] = cover
        return st, []
    st['extraction_status']='native_text'
    notes=st['footnotes']
    lines,st['pages']=clean_pages(typeset_text(path,raw,notes),notes)
    notes.sort(key=lambda note: note['page'])
    split=boundary(lines)
    chapter_changes=chapter_notices(lines,split[1])
    st['chapter_omissions']=[note for _,note in chapter_changes.values()]
    source_texts=[]
    st['sections'],texts,st['contents_sections'],st['defs'],start=structure(lines,split,chapter_changes,source_texts)
    body = []
    resume = start
    for i in range(start, len(lines)):
        if i in chapter_changes:
            resume = chapter_changes[i][0]
        if i >= resume and not lines[i].startswith((SYNTH, CHAPTER_NOTE, SUB_DELETION)):
            if schedule_caption(lines[i].strip()):
                break
            body.append(lines[i].strip())
    st['section_texts']['__body__'] = "\n".join(body)
    by_site=defaultdict(list)
    for rec,text in zip(st['sections'],source_texts or texts):
        by_site[rec['ctx']+':'+rec['label']].append(text)
    st['section_texts'].update({site:"\n".join(parts) for site,parts in by_site.items()})
    st['code']=identify(st,lines,start)
    return st,texts


# A stripped page-bottom note that expressly records a whole-section deletion,
# e.g. FBR's "Section 152A omitted by the Finance Act, 2021. The omitted ...".
OMITTED_NOTE = re.compile(
    rf"^(?:The\s+)?Sections?\s+(?P<labs>[\"']?{LABEL}[\"']?(?:\s*(?:,|and|to|&)\s*[\"']?{LABEL}[\"']?)*)"
    r"\s+(?:(?:shall be|was|were|has been|have been)\s+)?omitted\b(?P<by>(?:\s+(?:by|through|vide)\s+[^.;:]+)?)"
    rf"|^Omitted\s+(?P<by2>(?:by|through|vide)\s+[^.;:]+)[.,;]?\s+The omitted section\s+(?P<lab2>{LABEL})\b", re.I)
SYNTH = "@@DELETION "
BLANK = re.compile(r"\[\s*(?:\.{1,4}|…)?\s*\]")


def deleted_sub(note):
    """Require the page note to identify the unit, its label, and its deletion.
    Do not inherit a historical deletion from a note about substituted text."""
    note=flat(note.translate(TRANSLATE))
    unit=r"(?:sub[\s-]*(?:section|clause)|clause|paragraph)"
    label=r"\(\s*([0-9]{1,3}[A-Za-z]{0,3}|[a-z]{1,8})\s*\)"
    if m:=re.match(rf"^(?:The\s+)?{unit}\s*{label}\s+(?:(?:was|is|has been)\s+)?(omitted|repealed)\b",note,re.I):
        value,action=m.groups()
    elif m:=re.match(rf"^(Omitted|Repealed)\s+(?:by|vide|through)\b[^.;:]{{1,140}}[.;:]\s*(?:The\s+)?(?:omitted|repealed)\s+{unit}\s*{label}",note,re.I):
        action,value=m.groups()
    else:return ''
    # Notes occasionally contradict their own quotation (ITO p.364 calls
    # quoted (5) “the omitted sub-section (4)”). Leave that blank unresolved.
    q=re.search(rf"""(?:as follows|as under)\s*[:.—\s-]*["']\s*{label}""",note,re.I)
    needs_check=bool(q and q[1].casefold()!=value.casefold())
    if needs_check:value=q[1]
    return (SUB_DELETION+(value.upper() if value[0].isdigit() else value.lower())+' '+action.lower()
            + (' corroborate' if needs_check else ''))


def omitted_lines(note):
    """Placeholder section lines for an explicit whole-section omission note."""
    m = OMITTED_NOTE.match(flat(note.translate(TRANSLATE)).strip(" .:"))
    if not m:
        return []
    by = re.sub(r"\s*,\s*(?:the\s+)?omitted\b.*|\s+dated\b.*", "", flat(m["by"] or m["by2"] or ""), flags=re.I).strip(" ,")
    by = re.sub(r"^(?:through|vide)\b", "by", by, flags=re.I)
    tail = f" [Omitted {by}.]" if by else " [Omitted.]"
    if m["lab2"]:
        return [SYNTH + m["lab2"] + "." + tail]
    labs = re.sub(r"[\"'\s]", "", m["labs"])
    out = []
    for part in re.split(r",|and|&", labs):
        part = re.sub(r"[-‐‑–]", "", part)
        if "to" in part:
            a, b = part.split("to", 1)
            out.append(f"{a} to {b}.{tail}")
        elif part:
            out.append(part + "." + tail)
    return [SYNTH + x for x in out]


NOTE_WORDS = re.compile(r"\b(?:Subs|Ins|Rep|Cl|Ss?)\.|\b(?:omitted|inserted|added|substituted|repealed|"
                        r"re-?numbered|amended|deleted|see|vide|ibid|w\.\s*e\.\s*f)\b", re.I)


def note_number(row, body, width):
    """A small or raised figure at the left edge of a note row (sorted by x)."""
    m = re.match(r"\s*(\d{1,3}|\*{1,3})(?![\d,])\s*(.*)", row[0][4], re.S)
    if not m or row[0][1] >= .3*width:
        return None
    raised = len(row) > 1 and row[1][0] - row[0][0] >= 2
    return m if row[0][3] <= .8*body or (raised and row[0][3] < .9*body) else None


def footnote_band(page, spans, body):
    """(top, bottom) of the page-bottom note block, or None. Notes need not be
    printed below the 9-point threshold (colonial reprints set 10pt notes under
    12pt text), so recognize the block by geometry and wording: a run of
    note-sized rows, under a rule or from the first note, that holds at least
    one raised note number followed by amendment wording."""
    H, W = page.rect.height, page.rect.width
    small = lambda s: s[3] < .92*body
    furniture = lambda s: re.fullmatch(r"\s*(?:Page|of|\d{1,4}|[.\s_—-]+)\s*", s[4]) or FOOTER.fullmatch(s[4].strip())
    rows = []  # a raised note number joins the row of its note text
    for s in sorted(spans, key=lambda s: s[0]):
        if rows and s[0] - rows[-1][0][0] <= 4.6:
            rows[-1].append(s)
        else:
            rows.append([s])
    def notelike(row):
        text = [s for s in row if not furniture(s)]
        return sum(len(s[4]) for s in text if small(s)) >= .5*sum(len(s[4]) for s in text)
    def numbered(row):
        row = sorted(row, key=lambda s: s[1])
        m = note_number(row, body, W)
        rest = (m[2] if m else "") + " " + " ".join(s[4] for s in row[1:])
        return bool(m and not BARE_DELETION.fullmatch(rest.strip()) and
                    not re.match(r"\s*(?:\[|\d{1,3}[A-Z]{0,3}\.\s)", rest) and "**" not in rest and
                    NOTE_WORDS.search(rest[:160]))
    rules = sorted({round(r.y1, 1) for dr in page.get_drawings() for r in [dr["rect"]]
                    if r.height < 2.5 and r.width >= 50 and r.y0 > .4*H})
    for y in rules:
        run = []
        for row in rows:
            if row[-1][0] <= y:
                continue
            if not notelike(row):
                break
            run.append(row)
        end = rows[rows.index(run[-1])+1][0][0] - .5 if run and run[-1] is not rows[-1] else H + 1
        # A table's ruled rows are not a note block: the separator is the last rule.
        if any(map(numbered, run)) and not any(y < z < end for z in rules):
            return y, end
    # Unruled block: the bottom run of note-sized rows from the first note.
    top = None
    for row in reversed(rows):
        if not notelike(row):
            break
        if numbered(row):
            top = min(s[0] for s in row) - .5
    return (top, H + 1) if top is not None else None


def page_lines(page, body, threshold, note_anchors=None):
    spans=[]
    for b in page.get_text("dict",flags=fitz.TEXTFLAGS_DICT & ~fitz.TEXT_PRESERVE_IMAGES)['blocks']:
        for l in b.get('lines',()):
            for v in l['spans']:
                if v['text'].strip():
                    spans.append((v['origin'][1],v['bbox'][0],v['bbox'][2],v['size'],v['text'],v['flags']))
    zone=footnote_band(page,spans,body)
    inzone=lambda s:zone is not None and zone[0]<s[0]<zone[1]
    rows=[]
    for s in sorted(filter(inzone,spans),key=lambda s:s[0]):
        if re.fullmatch(r"[.\s]*",s[4]):continue
        if rows and s[0]-rows[-1][0][0]<=4.6:rows[-1].append(s)
        else:rows.append([s])
    # Follow the longest consecutive note-number chain down one left edge;
    # figures from quoted historical text do not start a new note.
    heads=[]
    stars={}
    for i,row in enumerate(rows):
        row.sort(key=lambda s:s[1])
        q=note_number(row,body,page.rect.width)
        if q and q[1].isdigit():
            heads.append((i,int(q[1]),row[0][1]))
        elif q and q[2].strip():
            stars[i]=q[1]
    best=[]
    for k,(i,num,x) in enumerate(heads):
        chain=[(i,num)]
        for j,n2,x2 in heads[k+1:]:
            if n2==chain[-1][1]+1 and abs(x2-x)<6:chain.append((j,n2))
        if len(chain)>len(best):best=chain
    starts={**stars, **{i:str(n) for i,n in best}}
    notes={};n=None
    for i,row in enumerate(rows):
        text=flat(" ".join(s[4] for s in row))
        if FOOTER.fullmatch(text) or text.isdigit():
            continue
        if i in starts:
            n=starts[i]
            notes[n]=note_number(row,body,page.rect.width)[2]+" "+" ".join(s[4] for s in row[1:])
        elif n:
            notes[n]+=" "+" ".join(s[4] for s in row)
    body_spans=[s for s in spans if not inzone(s)]
    runs=[(s[0],s[1],s[2],s[4],None) for s in body_spans if s[3]>=threshold and not s[5]&1]
    markers=[s for s in body_spans if s[3]<=.8*body and
             re.fullmatch(r"\s*\d{1,3}(?:\s*,\s*\d{1,3}[a-z]?)*\s*",s[4])]
    # FBR prints a deleted section as a numbered blank "[ ]" and names it
    # only in its (stripped) note: keep that as an omitted-section line.
    for m in markers:
        synth=[x for k in re.findall(r"\d+",m[4]) for x in omitted_lines(notes.get(k,""))]
        if not synth:continue
        for i,r in enumerate(runs):
            if 0<=r[0]-m[0]<6 and -2<=r[1]-m[2]<6 and BLANK.match(r[3].strip()):
                row=" ".join(x[3] for x in runs if abs(x[0]-r[0])<=2.4)
                if re.fullmatch(r"[\s\[\].,;:—–-]*",BLANK.sub("",row)):
                    runs[i]=r[:4]+(synth,)
                break
    lines=[]
    def assemble(group):
        ordered=sorted(group,key=lambda r:r[1])
        synth=[x for r in ordered if r[4] for x in r[4]]
        if synth:return synth
        buf="";end=None
        for y,x,x2,t,_ in ordered:
            if end is not None and x-end>1 and buf and not buf.endswith(' '):buf+=' '
            buf+=t;end=x2
        if '[' in buf and re.fullmatch(r"[\s\[\].…]+",buf):
            links={n for y,x,_,v,_ in ordered if v.lstrip().startswith('[') for m in markers
                   if 0<y-m[0]<6 and -1<=x-m[2]<2 for n in re.findall(r"\d+",m[4])}
            deleted={d for n in links if (d:=deleted_sub(notes.get(n,'')))}
            if len(deleted)==1:
                return [buf,*deleted]
        h = SEC.match(buf)
        # Parenthesized "[(2). ..." is a subsection, never a whole-section anchor (Zakat p.16).
        is_sec_anchor = bool(h and not h["paren"])
        if is_sec_anchor and note_anchors is not None:
            # Match superscripts preceding "[12.", following unbracketed "369A6.", or before "125. 8[Omitted]".
            y0, x0 = ordered[0][:2]
            y_end = max(r[0] for r in ordered)
            x_end = ordered[0][2]
            linked = set()
            for mark in markers:
                if 0 < y0 - mark[0] < 6 and (-1 <= x0 - mark[2] < 2 or -1 <= mark[1] - x_end < 12):
                    linked.update(re.findall(r"\d+", mark[4]))
                elif "[" in buf and 0 < y_end - mark[0] < 6:
                    for ry, rx, _, rt, _ in ordered:
                        if rt.lstrip().startswith("[") and 0 < ry - mark[0] < 6 and -1 <= rx - mark[2] < 3:
                            linked.update(re.findall(r"\d+", mark[4]))
            for n in linked:
                note_anchors[n].add(labels(h)[0])
        elif buf.lstrip().startswith("[") and (STARS.fullmatch(buf) and "*" in buf):
            y, x = ordered[0][:2]
            linked = set()
            for mark in markers:
                if 0 < y - mark[0] < 6 and -1 <= x - mark[2] < 2:
                    linked.update(re.findall(r"\d+", mark[4]))
            if lines and (chapter := CHAPTER.match(lines[-1].strip())) and not chapter["tail"].strip(" .]"):
                changes = [flat(notes.get(n, "")) for n in linked if CHAPTER_DELETE.match(flat(notes.get(n, "")))]
                if len(changes) == 1:
                    return [CHAPTER_NOTE + changes[0]]
        return [buf]
    groups=[];current=[];base=None
    for run in sorted(runs,key=lambda r:r[:2]):
        if base is None or run[0]-base>2.4:
            if current:groups.append(current)
            base=run[0];current=[]
        current.append(run)
    if current:groups.append(current)
    # In limitation tables a whole statutory citation can wrap inside the
    # description column. Reading across baselines interleaves two unrelated
    # cells into that citation. Use the printed column divider, not spaces.
    heading=next((r for r in runs if r[3].strip().lower().rstrip('.')=='period of limitation'),None)
    divider=0
    if heading:
        divider=max((d['rect'].x0 for d in page.get_drawings() if d['rect'].width<2
                     and d['rect'].height>5 and d['rect'].y0<=heading[0]<=d['rect'].y1
                     and d['rect'].x0<heading[1]),default=0)
    lines=[];row=[];other=[];original=[]
    def finish_row():
        cell=flat(' '.join(row))
        if (END_TITLE.search(cell) and INTERNAL.search(cell)
                and not (END_TITLE.search(original[0]) and INTERNAL.search(original[0]))):
            lines.append(flat(' '.join([cell,*other])))
        else:
            lines.extend(original)
        row.clear();other.clear();original.clear()
    for group in groups:
        if divider:
            first=[r for r in group if r[1]<divider]; rest=[r for r in group if r[1]>=divider]
            lead=flat(' '.join(assemble(first)))
            numbered=bool(re.match(r"^\[?\d+[A-Z]?\s*\.",lead))
            if row and (numbered or any(re.match(r"\s*(?:Part|Page|Division)\b",r[3],re.I) for r in group)):
                finish_row()
            if numbered or row:
                row.extend(assemble(first));other.extend(assemble(rest))
                original.extend(assemble(group))
                continue
        lines.extend(assemble(group))
    if row:finish_row()
    # A current heading takes precedence over the older deletion note, e.g.
    # s. 236Y in the Income Tax Ordinance.
    printed={labels(m)[0] for l in lines if (m:=SEC.match(l)) and m["title"]
             and section_status(m["title"])=="inForce"}
    lines=[l for l in lines if not (l.startswith(SYNTH) and
           (m:=SEC.match(l.removeprefix(SYNTH))) and set(labels(m, expand=True)) <= printed)]
    return lines, notes


def typeset_text(path, raw, footnotes=None):
    """Keep operative-size spans, dropping superscripts and the Ministry's
    small-font editorial apparatus. Reassemble runs by baseline (not PDF object
    order), including section labels and headings in separate layout blocks."""
    with fitz.open(path) as d:
        freq=Counter()
        for p in range(0,len(d),max(1,len(d)//12)):
            for b in d[p].get_text("dict",flags=fitz.TEXTFLAGS_DICT & ~fitz.TEXT_PRESERVE_IMAGES)['blocks']:
                for l in b.get('lines',()):
                    for s in l['spans']:
                        if s['size']>=9:freq[round(s['size'],1)]+=len(s['text'].strip())
        if not freq:return raw
        body=freq.most_common(1)[0][0]
        threshold=min(9.2,.90*body)
        pages=[]
        for num,page in enumerate(d,1):
            anchors=defaultdict(set) if footnotes is not None else None
            lines,notes=page_lines(page,body,threshold,anchors)
            if footnotes is not None:
                footnotes.extend(dict(page=num,num=n,text=flat(t),
                                      anchor_section=next(iter(anchors[n])) if len(anchors[n])==1 else "")
                                 for n,t in notes.items() if t.strip())
            pages.append('\n'.join(lines))
        return '\f'.join(pages)+'\f'


def norm(s):
    s=unicodedata.normalize("NFKD", s)
    s="".join(ch for ch in s if not unicodedata.combining(ch))
    s=re.sub(r"\s*\((?:as amended|updated|under review|same as on|as on|amended up to)[^)]*\)", "", s, flags=re.I)
    s=re.sub(r"\s+[-–—]\s+(?![IVXLCDM]+\b)[A-Z]{2,8}(?=\s*\()", " ", s)
    s=re.sub(r"\((?:[A-Z]{2,8}|CrPC)\)", "", s)
    s=re.sub(r"(?<=[a-z])(?=[A-Z][a-z])", " ", s)
    s=re.sub(r"\bre[-‐‑–](?=organi[sz]ation\b)", "re", s, flags=re.I)
    s=re.sub(r"\b((?:re)?organ|author|national|central|standard|stabil|penal|privat|modern|computer|digit|civil)is(e[ds]?|ing|ation)\b", r"\1iz\2", s, flags=re.I)
    s=re.sub(r"\bvalidating(?=\s+act\b)", "validation", s, flags=re.I)
    return norm_title(s)


END_YEAR=re.compile(rf"\s+({YEAR})$")
ALIAS={
    "Pakistan Penal Code, 1860": ("Pakistan Penal Code","Penal Code","P.P.C."),
    "Code of Civil Procedure, 1908": ("Code of Civil Procedure","Civil Procedure Code","C.P.C."),
    "Code of Criminal Procedure, 1898": ("Code of Criminal Procedure","Criminal Procedure Code","Cr.P.C.","CrPC"),
    "Qanun-e-Shahadat Order, 1984": ("Qanun-e-Shahadat","Qanun-e-Shahadat Order","Qanun-i-Shahadat","Qanoon-e-Shahadat"),
    "Constitution of the Islamic Republic of Pakistan": ("Constitution of the Islamic Republic of Pakistan","the Constitution of the Islamic Republic of Pakistan","the Constitution"),
}
ALIASES={norm(a):norm(title) for title,aa in ALIAS.items() for a in aa}
ALIAS_RE=re.compile(r"(?<!\w)(?:"+"|".join(re.escape(a) for a in sorted(
    (a for aa in ALIAS.values() for a in aa),key=len,reverse=True))+rf")(?!\w)(?:,\s*{YEAR}\b)?",re.I)
END_TITLE=re.compile(rf"\b(Act|Ordinance|Regulation|Order|Code)s?\s*,?\s+({YEAR})\b",re.I)
TOKEN=re.compile(r"(?:[A-Z][\w'’/-]*|\((?![a-z0-9]{1,3}\))[^()]{1,100}\)|of|for|the|and|in|to|on|by|at|from|under|as|with|or|a|an|&)$")
ENACT=re.compile(rf"\s*,?\s*\(\s*(?:(?:W\.?\s*P\.?|West Pakistan|Punjab|Sindh?)\s+)?"
                 rf"(?:(Act|Ordinance|Ord\.?|Regulation|Order|P\.\s*O\.)\s+(?:No\.?\s*)?)?"
                 rf"({NUMBER})\s+of\s+({YEAR})\s*\)",re.I)


def _singular_title_key(nm):
    yr_m = END_YEAR.search(nm)
    yr = int(yr_m[1]) if yr_m else 0
    base = END_YEAR.sub("", nm)
    out = []
    for w in base.split():
        if len(w) > 4 and w.endswith("ies"):
            w = w[:-3] + "y"
        elif len(w) > 3 and w.endswith("s") and not w.endswith(("ss", "us", "is")):
            w = w[:-1]
        out.append(w)
    return tuple(out), yr


def _edit_dist_le1(a, b):
    if a == b:
        return True
    if abs(len(a) - len(b)) > 1:
        return False
    if len(a) == len(b):
        return sum(x != y for x, y in zip(a, b)) <= 1
    if len(a) > len(b):
        a, b = b, a
    i = j = diffs = 0
    while i < len(a) and j < len(b):
        if a[i] == b[j]:
            i += 1; j += 1
        else:
            diffs += 1
            if diffs > 1:
                return False
            j += 1
    return True


class Federal:
    """Keep ambiguity instead of resolving conflicting, yearless editions."""
    def __init__(self, statutes):
        self.names=defaultdict(list)
        self.base=defaultdict(list)
        self.singular=defaultdict(list)
        self.ids=defaultdict(list)
        self.status={s['code']:s['extraction_status'] for s in statutes}
        self.canonical={s['code']:norm(s['title']) for s in statutes}
        self.years={s['code']:s.get('year', 0) for s in statutes}
        self.sec_counts={s['code']:len(s.get('sections', ())) for s in statutes}
        self.body_paths={}
        for st in statutes:
            bp = defaultdict(set)
            for rec in st.get('sections', ()):
                if rec['ctx'] == 'body':
                    bp[rec['label']].update(v['path'] for v in rec['subs'])
            self.body_paths[st['code']] = bp
            if st['extraction_status'] == 'upstream_wrong_pdf':
                continue
            k=norm(st['title']); b=END_YEAR.sub("",k)
            for tab,key in [(self.names,k),(self.base,b)]:
                tab[key].append(st['code'])
            sk = _singular_title_key(k)
            if sk[1]:
                self.singular[sk].append(st['code'])
            m=re.fullmatch(r"(ACT|ORD|PO|REG)-([A-Z]+|\d+)-(\d{4})(?:-\d+)?",st['code'])
            if m:
                self.ids[m.groups()].append(st['code'])
        self.suff=defaultdict(list)
        for nm in self.names:
            terms=nm.split()
            if len(terms)>=3:
                self.suff[tuple(terms[-2:])].append((terms,nm))
        for arr in self.suff.values():
            arr.sort(key=lambda kv:-len(kv[0]))

    def single(self,arr):
        a=uniq(arr)
        valid=[x for x in a if self.status[x]=='native_text']
        if len(a)==1:return a[0]
        if len(valid)==1:return valid[0]
        # Multiple archive editions of the same statute (same normalized title and
        # identical parsed section count, e.g. consolidation + Gazette copy of
        # ICT Rights of Persons with Disability Act 2020 or POF Board Ord 1961):
        # resolve deterministically to the canonical serial code.
        if len(valid) > 1 and len({self.canonical[x] for x in valid}) == 1 and len({self.sec_counts[x] for x in valid}) == 1:
            canonical_codes = [x for x in valid if re.fullmatch(r"(?:ACT|ORD|PO|REG)-[^-]+-\d{4}", x)]
            return sorted(canonical_codes or valid)[0]
        return ""

    def resolve(self,title,number):
        name=norm(title)
        yr=END_YEAR.search(name)
        explicit_year = int(number.group(3)) if number else None
        if number:
            prefix,n,y=number.groups()
            spelled=self.single(self.names.get(name,()))
            if spelled and (not self.years.get(spelled) or self.years[spelled] == int(y)):
                return spelled
            p=(prefix or "").lower().replace(' ','')
            typ='ORD' if p in ('ord','ord.') else TYPE.get(p)
            if not typ:
                z=re.search(r"\b(Act|Ordinance|Regulation|Order)\s*,?\s+\d{4}$",title,re.I)
                typ=TYPE.get(z[1].lower()) if z else None
            # British, provincial, and federal numbers can coincide. Prefer
            # exact title and reject a mismatching named enactment on ID alone.
            if typ:
                matches=self.ids.get((typ,n.upper(),y),[])
                agrees=[v for v in matches if v in self.names.get(name,())]
                if self.single(agrees):return self.single(agrees)
                # Provincial series overlap federal serials. Accept a changed
                # year or historic regional prefix only with a matching core
                # title as well as the serial/year, never by serial alone.
                core=lambda nm: re.sub(r"^(?:west pakistan|provincial|pakistan|indian)\s+","",END_YEAR.sub("",nm))
                corroborated=[v for v in matches if core(self.canonical[v])==core(name)]
                if self.single(corroborated):return self.single(corroborated)
                # Statutes also cite short versions of the heading and vary
                # in pluralization or word spacing. Require concordant serial
                # plus the complete substantive short name, not just a year.
                def key(nm):
                    words=re.sub(r"\bwork place\b","workplace",core(nm)).split()
                    generic={'act','ordinance','regulation','order','code','and','of','the','in','at','to','for'}
                    res_w=[]
                    for w in words:
                        if w in generic: continue
                        if len(w) > 4 and w.endswith('ies'): w = w[:-3] + 'y'
                        elif w.endswith('s') and not w.endswith(('ss','us','is')): w = w[:-1]
                        res_w.append(w)
                    return res_w
                q=key(name)
                similar=[]
                for v in matches:
                    k=key(self.canonical[v])
                    if q and (q==k
                              or (len(q)>=3 and len(q)<=len(k) and k[-len(q):]==q)
                              or (len(q)>=2 and len(q)==len(k)
                                  and sum(not _edit_dist_le1(a, b) for a, b in zip(q, k)) == 0
                                  and sum(a != b for a, b in zip(q, k)) <= 1)):
                        similar.append(v)
                if self.single(similar):return self.single(similar)
                if yr and yr[1]!=y:return ""
                # Do not map an unindexed named statute to an unrelated
                # federal law merely because different serial series collide.
        alias=ALIASES.get(END_YEAR.sub("",name))
        if alias:
            # Never resolve a predecessor Code cited with an explicit serial year
            # (e.g. "Code of Civil Procedure (XIV of 1882)" or "(X of 1877)") to the 1908 Code.
            if explicit_year is not None and not alias.endswith(" " + str(explicit_year)):
                return ""
            if not yr or alias.endswith(" "+yr[1]):name=alias
        res = self.single(self.names.get(name,())) or ("" if yr else self.single(self.base.get(name,())))
        if not res and yr:
            res = self.single(self.singular.get(_singular_title_key(name), ()))
        if res and explicit_year is not None and self.years.get(res) and self.years[res] != explicit_year:
            return ""
        return res


def titles(text,index):
    found=[]
    for m in END_TITLE.finditer(text):
        # Look backward over title-like tokens. Stop before punctuation or
        # verbs in the governing sentence; prefer the longest index suffix.
        left=text[max(0,m.start()-300):m.start()]
        ws=list(re.finditer(r"\([^()]{1,100}\)|\S+",left))
        parts=[]
        for w in reversed(ws):
            token=w[0].strip("[]")
            if not TOKEN.fullmatch(token.rstrip(',')) or token in {"In","Under","Section","Whereas","Amendment","Amended","under"} or (
                    token.startswith('(') and re.search(rf"\bof\s+{YEAR}\b",token,re.I)) or re.match(r"Section[-–]",token,re.I):
                break
            parts.insert(0,(token,w.start()))
        # "this Act and the X Act" and "A Acts or the B Act" are not
        # compound names. Unlike a bare "and", the instrument noun makes
        # the boundary unambiguous.
        for j in range(len(parts)-1,1,-1):
            if (parts[j][0].lower()=='the' and parts[j-1][0].lower() in {'and','or'}
                    and re.fullmatch(r"(?:Acts?|Ordinances?|Orders?|Regulations?|Codes?),?",parts[j-2][0],re.I)):
                parts=parts[j+1:]
                break
        # Cross a comma only when the complete suffix is an indexed title.
        # Otherwise keep the conservative prose/title boundary.
        commas=[j for j,(w,_) in enumerate(parts) if w.endswith(',')]
        if commas:
            base=m.start()-len(left)
            for j,(_,pos) in enumerate(parts):
                if norm(text[base+pos:m.end()]) in index.names:
                    parts=parts[j:]
                    break
            else:
                parts=parts[commas[-1]+1:]
        while parts and (parts[0][0][0].islower() or parts[0][0] in {'The','For','Under','Of','In'}):
            parts.pop(0)
        if not parts:continue
        for j,(word,pos) in enumerate(parts[:-2]):
            if word.lower() in {'schedule','part','chapter'} and parts[j+1][0] in {'to','of'}:
                parts=parts[j+2:];break
        while parts and parts[0][0].lower()=='the':parts.pop(0)
        if not parts:continue
        start=m.start()-len(left)+parts[0][1]
        title=flat(text[start:m.end()]).strip("[]")
        key=norm(title)
        known=index.suff.get(tuple(key.split()[-2:]),[])
        for words,nm in known:
            if key==nm:break
            if key.endswith(" "+nm):
                # Never discard a geographic or historical prefix to force
                # an apparently successful federal-index hit.
                for token,pos in parts[1:]:
                    off=m.start()-len(left)+pos
                    if norm(text[off:m.end()])==nm:
                        prefix=flat(text[start:off])
                        if re.search(r"\b(?:the|under|by|to|in|and|of)$",prefix,re.I):
                            start,title=off,flat(text[off:m.end()])
                        break
                break
        if re.search(r"\.{2,}|\bthe whole\b",title,re.I):
            continue
        title=flat(title.replace('[','').replace(']',''))
        found.append((start,m.end(),title))
    for m in ALIAS_RE.finditer(text):
        if m[0].lower()=="the constitution" and ("Constitution" not in m[0] or
                    re.match(r"\s+of\s+(?!(?:the\s+)?(?:Islamic Republic|Pakistan))",text[m.end():],re.I)):
            continue
        if not any(a<m.end() and b>m.start() for a,b,_ in found):
            found.append((m.start(),m.end(),m[0]))
    out=[]
    for a,b,title in sorted(found):
        n=ENACT.match(text,b)
        out.append((a,n.end() if n else b,title,index.resolve(title,n)))
    return out


REFLABEL = r"(?:\d{1,3}|\d{1,2}l(?=[A-Z]))(?:[-‐‑–]?[A-Z]{1,5})?(?![\w.]\d|\w)"
PIN_ATOM = r"\(\s*(?:\d{1,3}[A-Za-z]{0,3}|[A-Za-z]{1,8})\s*\)"
SUB = rf"(?:\s*{PIN_ATOM}){{0,4}}"
ATOM=REFLABEL+SUB
JOIN=r"(?:\s*,\s*(?:(?:and|or)\s+)?|\s+(?:and|or|to)\s+|\s*[-–]\s*)"
TARGETS=re.compile(rf"(?:^|{JOIN})({REFLABEL})({SUB})")
PIN_KINDS=(r'sub[\s‐‑-]*sections?',r'sub[\s‐‑-]*clauses?',r'sub[\s‐‑-]*paragraphs?',r'clauses?',r'paragraphs?')
PIN_WORD='(?:'+'|'.join(PIN_KINDS)+')'
PIN_JOIN=r"(?:\s*\[?\s*,\s*(?:(?:and|or)\b[\]\s]*)?|\s+\[?(?:and|or|to)\b[\]\s]*)"
PIN_GROUP='(?:'+'|'.join(rf"{word}\s*\[?{PIN_ATOM}(?:{PIN_JOIN}(?:\[?\s*(?:in\s+)?{word}\s*)?\[?{PIN_ATOM}(?:\s*\])?)*"
                          for word in PIN_KINDS)+')'
PIN_LINK=r"(?:\]?\s*of\s+|\s*,\s*)"
PIN_CHAIN=re.compile(rf"(?:(?<![\w-])|(?<=under-)){PIN_GROUP}(?:{PIN_LINK}{PIN_GROUP})*",re.I)
PIN_PART=re.compile(PIN_GROUP,re.I)
INTERNAL=re.compile(rf"(?<![-\w])(?i:sections?)\s+(?P<list>{ATOM}(?:{JOIN}{ATOM})*)"
                    rf"(?P<tail>(?i:(?:\s*,\s*{PIN_GROUP}){{0,4}}))")
PIN_VALUE = re.compile(PIN_ATOM)


def pin_value(value):
    v=value.strip('() ')
    return v.upper() if v[0].isdigit() else v.lower()


def pin_parts(chain):
    return [(re.sub(r'[\s‐‑-]','',re.match(PIN_WORD,m[0],re.I)[0].lower()).rstrip('s'),m[0]) for m in PIN_PART.finditer(chain)]


_ROMAN_LIST = ["i","ii","iii","iv","v","vi","vii","viii","ix","x","xi","xii","xiii","xiv","xv",
               "xvi","xvii","xviii","xix","xx"]


def range_values(text, key=None):
    atoms=list(PIN_VALUE.finditer(text))
    vals=[]
    for i,a in enumerate(atoms):
        v=pin_value(a[0])
        if i and re.fullmatch(r'\s+to\s+',text[atoms[i-1].end():a.start()],re.I):
            prev=vals[-1]
            if prev.isdigit() and v.isdigit() and 0<=int(v)-int(prev)<=100:
                vals.extend(str(k) for k in range(int(prev)+1,int(v)))
            elif (key in ('subclause', 'subparagraph') or (prev == 'i' and v in ('v', 'x'))) and prev in _ROMAN_LIST and v in _ROMAN_LIST:
                pi, vi = _ROMAN_LIST.index(prev), _ROMAN_LIST.index(v)
                if pi < vi:
                    vals.extend(_ROMAN_LIST[pi + 1:vi])
            elif len(prev)==len(v)==1 and prev.isalpha() and v.isalpha() and prev<=v:
                vals.extend(chr(k) for k in range(ord(prev)+1,ord(v)))
            # Labels with suffixes have no universal successor. Keep the
            # explicit endpoints but do not invent absent intermediate labels.
        vals.append(v)
    return vals


def pin_paths(chain):
    """Pakistani designators name the child before the parent; paths do the reverse."""
    paths=['']; rank=0; detached=[]
    parts=pin_parts(chain)
    if re.search(r'\]\s*of\s+|\)\s*of\s+',chain,re.I):parts.reverse()
    for key,values in parts:
        depth={'subsection':1,'clause':2,'subclause':3,'paragraph':4,'subparagraph':5}[key]
        vals=range_values(values, key=key)
        # "clause (e) of sub-section (3) or/and (in) sub-section (5)" gives two
        # alternatives, not a claim that (5) contains its own clause (e).
        if len(parts)>1 and rank==0 and re.search(rf"\b(?:or|and)\s+(?:in\s+)?\[?{PIN_WORD}\b",values,re.I):
            detached=vals[1:];vals=vals[:1]
        # In "clauses (a) and (1) of sub-section (1)", digit "1" beside alphabetic
        # clauses is a typeset/OCR glyph for letter "(l)".
        if key=='clause' and '1' in vals and any(v.isalpha() for v in vals):
            vals=['l' if v=='1' else v for v in vals]
        if depth<=rank or key=='subsection' and any(not v[0].isdigit() for v in vals):
            return []
        rank=depth
        paths=[f'{p}/{v}' if p else v for p in paths for v in vals]
    return paths+detached


def pinpoint_prefixes(t):
    prefixes={}
    for p in PIN_CHAIN.finditer(t):
        of=re.match(r"(?:,?\s*as\s+the\s+case\s+may\s+be\s*)?\]?\s*\.?\s*of\s+(?=sections?\b)",t[p.end():p.end()+48],re.I)
        if of:
            prefixes[p.end()+of.end()]=(p.start(),pin_paths(p[0]))
    return prefixes


def section_designators(t,m,prefixes):
    """Each list member shares the citation span, but has its own target."""
    start,paths=prefixes.get(m.start(),(m.start(),['']))
    for i,q in enumerate(TARGETS.finditer(m['list'])):
        target=re.sub(r"[-‐‑–]","",q[1]).replace('l','1').lstrip('0') or '0'
        suffix=[pin_value(s) for s in PIN_VALUE.findall(q[2])]
        # After a complete prefix designator, a space-separated "(a)", a space-separated
        # "(1)" after an already-numbered subsection prefix, or next-paragraph "(2) The..."
        # is the next operative provision, not an outer parent of the target.
        end=m.end()
        if start<m.start() and q[2].startswith(' ') and len(suffix)==1:
            after_q = t[m.start('list') + q.end():m.start('list') + q.end() + 40]
            has_num_prefix = any(p[:1].isdigit() for p in paths)
            if suffix[0].isalpha() or (suffix[0][0].isdigit() and (has_num_prefix or re.match(r"^\s+[A-Z][a-z]", after_q))):
                suffix=[];end=m.start('list')+q.start(2)
        if (len(suffix)==2 and suffix[0]<suffix[1] and re.fullmatch(r"\s*\([a-z]\)\s+\([a-z]\)",q[2])
                and not any(ROMAN_SUB.fullmatch(v) for v in suffix)):
            # Two coordinate letters separated by space in a list of
            # sections (CrPC 131A), not a letter nested inside another.
            for leaf in suffix:yield start,end,target,leaf
            continue
        use_tail = bool(m['tail'] and q.end()==len(m['list']))
        if use_tail:
            # Never append a trailing ", sub-sections (1), (3)" that actually begins
            # the next citation ("...of section 11") or duplicates an already-prefixed subsection.
            after_tail = t[m.end():m.end()+48]
            if re.match(r"(?:\s*\(\d+\)|\s*(?:and|or|,)\s*\(\d+\))*\s+of\s+sections?\b", after_tail, re.I):
                use_tail = False
            elif start < m.start() and any(p[:1].isdigit() for p in paths) and re.search(r"\bsub[\s‐‑-]*sections?\b", m['tail'], re.I):
                use_tail = False
        for path in paths if i==0 else ['']:
            for tail in pin_paths(m['tail']) if use_tail else ['']:
                yield start,end,target,'/'.join(x for x in [*suffix,path,tail] if x)
EXTERNAL_OF=re.compile(r"^\s*[,;]?\s*of\b(?!\s+this\s+(?:Act|Ordinance|Order|Code|Regulation)\b)",re.I)
GOV=re.compile(r"\b(?:of|by|under|in|to|against|amendment of|amendment to)\s+(?:the\s+)?$",re.I)
GOV_UNDATED=re.compile(r"\b(?:[Ii]n|under|of|against)\s+the\s+(?:[A-Z][\w-]+\s+|of\s+|the\s+){1,10}"
                       r"(?:Code|Act|Ordinance|Regulation|Order)\s*,")
EXTERNAL_SUFFIX=re.compile(r"\bof\s+(?!this\b)(?:the\b|that\b|said\b|[A-Z])")
ANAPHORA=re.compile(r"\b(?:in|of|under)\s+(?:(?:the\s+)?(?:said|aforesaid|principal|repealed|amending)|that|the)\s+"
                    r"(?:Act|Code|Ordinance|Order|Regulation)\s*,",re.I)
AMENDING=re.compile(r"^(?:(?:Amendment|Insertion|Substitution|Omission|Addition|Repeal)\s+(?:of|in)|"
                    r"In\s+the\s+.{1,100}?(?:Act|Code|Order|Ordinance|Regulation)\b.{0,100}?[,;])",re.I)
DEFREF=re.compile(r'''(?i:\b(?:expression|term|words?)\s+)["']([A-Za-z][\w '/&.-]{0,72}?)["']''')
AMEND_DIRECTION=re.compile(r"\b(?:shall\s+(?:stand\s+|be\s+)|(?:words|sections?)\s+(?:are|is)\s+)"
                           r"(?:substituted|omitted|inserted|replaced|renumbered)\b",re.I)
SERIAL_SCOPE=re.compile(rf"\b(?:Act|Ordinance|Order|Regulation|Ord\.)\s+(?:No\.?\s*)?{NUMBER}"
                        rf"\s+of\s+{YEAR}\b",re.I)
LIST_GLUE=re.compile(r"\b(?:sub[\s-]*sections?|sections?|clauses?|paragraphs?|chapters?|orders?|schedules?|first|second|third|fourth|fifth|sixth|both|inclusive|respectively|"
                     r"namely|and|or|to|of|the|under|as the case may be|for the purposes? of)\b"
                     r"|\b[IVXLCDM]+\b|[0-9Il]+\d*(?:[-–]?[A-Z]{1,4}\b)?|\b[A-Z]\b|[\s,\[\](),*:._—–-]",re.I)


def snippet(t,a,b):
    return ("…" if a>125 else "")+t[max(0,a-125):min(len(t),b+125)]+("…" if b+125<len(t) else "")


def bare_designators(t,locations,masked,ranges):
    """Bare references have local scope only if no explicit host governs them."""
    loc=0; active=''; printed={path for _,path in locations}
    for m in PIN_CHAIN.finditer(t):
        a,b=m.span()
        raw_match = m[0]
        # Trim a next-paragraph "(5) The ..." accidentally glued via a typo comma
        # after "sub-section (3), (5) The tenure..." (ORD-CXIX-2002 s.24).
        if re.match(r"\s+[A-Z][a-z]", t[b:b+30]) and (tr := re.search(r",\s*\(\s*\d{1,3}[A-Za-z]?\s*\)$", raw_match)):
            raw_match = raw_match[:tr.start()]
            b = a + len(raw_match)
        while loc<len(locations) and locations[loc][0]<=a:
            active=locations[loc][1];loc+=1
        if any(lo<b and hi>a for lo,hi in masked):continue
        before=t[max(0,a-300):a];after=t[b:b+200]
        if (re.match(r"\s*(?:,?\s*as\s+the\s+case\s+may\s+be\s*)?[\],;.]?\s*(?:(?:respectively\s*,\s*)?of\b(?!\s+this\s+section\b)|thereof\b|ibid\b|above-mentioned\b)",after,re.I)
                or re.search(r"\b(?:that|this|said|aforesaid)\s+$",before,re.I)
                or re.match(rf"\s+(?:and|or)\s+(?:first\s+|second\s+)?proviso\s+to\s+{PIN_WORD}\s*{PIN_ATOM}\s+of\s+section\b",after,re.I)
                or re.search(r"\b(?:sections?|articles?|rules?|orders?)\s+\d+[A-Z]?(?:\s*[,(:\-]\s*|\s+)$",before,re.I)
                or re.search(r"\b(?:sections?|articles?|rules?)\s+\d+[A-Z]?\s+\[?(?:except(?:\s+(?:in|those\s+of|as\s+provided\s+in))?|excluding|including)\s+$",before,re.I)
                or re.match(r"\s*[,;]?\s*(?:(?:of|read with|under)\s+)?(?:the\s+)?(?:rules?|orders?|articles?)\b",after,re.I)
                or (re.search(r"\bparagraphs?\b", raw_match, re.I) and re.search(r"\bof\s+Articles?\s+\d", after.split(";")[0].split(".")[0], re.I))):
            continue
        # A shared trailing external qualifier may govern a list containing
        # both bare clauses and named sections. Do not guess at its scope.
        if (any(b<=x<b+460 and not LIST_GLUE.sub('',t[b:x]).strip() for x,y in ranges) or
            any(y<=a and a-y<240 and not re.search(r";|\.\s+(?=[A-Z])",t[y:a]) for x,y in ranges) or
            re.search(r"\b(?:said|principal|aforesaid|repealed)\s+(?:Act|Code|Ordinance)\b",before,re.I)):
            continue
        path_parts=active.split('/')
        ss=path_parts[0] if path_parts[0][:1].isdigit() else ''
        parts=pin_parts(raw_match)
        outer=(parts[-1] if re.search(r'\)\]?\s*of\s+',raw_match,re.I) else parts[0])[0]
        for path in pin_paths(raw_match):
            base=''
            first=path.split('/')[0]
            if outer=='clause':base='' if first[0].isdigit() else ss
            elif outer=='subclause':
                if ROMAN_SUB.fullmatch(first):
                    i=1 if ss else 0
                    if len(path_parts)<=i or not path_parts[i] or ROMAN_SUB.fullmatch(path_parts[i]):continue
                    base='/'.join(path_parts[:i+1])
                else:base=ss
            elif outer!='subsection':continue
            target='/'.join(p for p in (base,path) if p)
            if outer in ('clause','subclause') and base and target not in printed and any(
                    p==path or p.endswith('/'+path) for p in printed):
                # A previously numbered subsection owns a competing clause.
                # Without an explicit parent a local assignment is ambiguous.
                continue
            yield a,b,target


# An Article label is only constitutional when the instrument is named.
# "Article" is also used by schedules, treaties and other Orders.
ARTICLE_JOIN=r"(?:\s*,\s*(?:(?:and|or)\s+)?|\s+(?:and|or)\s+)"
CON_ART=re.compile(rf"\b(?i:articles?)\s+(?P<list>{ATOM}(?:{ARTICLE_JOIN}(?:(?i:article)\s+)?{ATOM})*)"
                   r"\s+(?i:of\s+(?:the\s+)?Constitution\b(?:\s+of\s+(?:the\s+Islamic\s+Republic\s+of\s+)?Pakistan\b)?)")
CON_COORD=re.compile(rf"\b(?i:articles?)\s+(?P<art>{ATOM})(?=\s+(?:and|or)\s+(?i:{PIN_WORD}\s*{PIN_ATOM}.{{0,80}}\barticles?\s+\d))")
OLD_CON=re.compile(r"^[\]\[,\s.(-]*(?:(?:of|of the year|as (?:adopted|enacted) in)\s+)?(?:1956|1962|1972)\b"
                   r"|^[\]\[,\s.(-]*(?:\d{4}\s+)?(?:interim\b|provisional\b|order\b|act\b|of\s+(?!1973\b))",re.I)


def extract_constitution_refs(st,texts):
    refs=[]
    for rec,t in zip(st['sections'],texts):
        if rec['omitted']:continue
        site=rec['ctx']+':'+rec['label']
        prefixes={}
        for p in PIN_CHAIN.finditer(t):
            of=re.match(r"\s+of\s+(?=articles?\b)",t[p.end():p.end()+32],re.I)
            if of:
                # Constitutional clauses are numbered; the PDF layer sometimes
                # renders digit one as lowercase L, e.g. Art. 62(1)(f).
                chain=re.sub(r"\bclause\s+\(l\)","clause (1)",p[0],flags=re.I)
                prefixes[p.end()+of.end()]=(p.start(),pin_paths(chain))
        for m in CON_ART.finditer(t):
            tail=t[m.end():]
            if OLD_CON.match(tail):continue
            year=re.match(r"^[\s,(\[]*(?:of\s+)?1973\b\)?",tail,re.I)
            if st['year'] and st['year']<1973 and not year:
                # A bare "the Constitution" in older legislation is ambiguous;
                # an amendment expressly naming 1973 remains admissible.
                continue
            start,paths=prefixes.get(m.start(),(m.start(),['']))
            proviso=re.search(r"\b(?:first |second )?proviso to\s+$",t[max(0,start-30):start],re.I)
            if proviso:start=max(0,start-30)+proviso.start()
            end=m.end()+(year.end() if year else 0)
            # Also capture an immediately preceding coordinated pinpointed Article
            # sharing the same "of the Constitution" qualifier (e.g. "clause (2) of
            # Article 178 and clause (1) of Article 179 of the Constitution").
            before_coord = t[max(0, start - 100):start]
            if re.search(r"\s+(?:and|or)\s+$", before_coord, re.I):
                left_slice = t[max(0, start - 100):start]
                for cm in CON_COORD.finditer(left_slice):
                    if re.fullmatch(r"\s+(?:and|or)\s+", left_slice[cm.end():], re.I):
                        c_abs = max(0, start - 100) + cm.start()
                        c_start, c_paths = prefixes.get(c_abs, (c_abs, ['']))
                        for c_item in re.finditer(rf"({REFLABEL})({SUB})", cm['art']):
                            c_suf = '/'.join(pin_value(v) for v in PIN_VALUE.findall(c_item[2]))
                            for c_path in c_paths:
                                refs.append(dict(site=site, target_article=re.sub('[-‐‑–]', '', c_item[1]),
                                    target_sub='/'.join(v for v in (c_suf, c_path) if v), raw=t[c_start:end],
                                    context=snippet(t, c_start, end)))
            for i,item in enumerate(re.finditer(rf"({REFLABEL})({SUB})",m['list'])):
                suffix='/'.join(pin_value(v) for v in PIN_VALUE.findall(item[2]))
                for path in paths if i==0 else ['']:
                    refs.append(dict(site=site,target_article=re.sub('[-‐‑–]','',item[1]),
                        target_sub='/'.join(v for v in (suffix,path,'prov' if proviso else '') if v),raw=t[start:end],context=snippet(t,start,end)))
    return refs


QUOTED_AMEND_OP = re.compile(r'"([^"]{1,400})"')
QUOTED_AMEND_PRE = re.compile(r"\b(?:for\s+the\s+words?|the\s+words?(?:\s*,\s*(?:figures?|commas?|brackets?|letters?|and))*\s*(?:and\s+(?:figures?|commas?|brackets?)\s*)?|words?\s+and\s+figures?)\s*$", re.I)
QUOTED_AMEND_POST = re.compile(r"^\s*(?:,?\s*(?:shall\s+(?:stand\s+|be\s+)?|were\s+|are\s+)(?:omitted|substituted|deleted|inserted)\b|the\s+words?\s+\")", re.I)


def quoted_amend_spans(t):
    """Spans of quoted textual-modification operands ('for the words \"...\" ... substituted/omitted')."""
    spans = []
    for m in QUOTED_AMEND_OP.finditer(t):
        pre = t[max(0, m.start() - 80):m.start()]
        post = t[m.end():m.end() + 80]
        if QUOTED_AMEND_PRE.search(pre) or QUOTED_AMEND_POST.match(post):
            spans.append((m.start(), m.end()))
    return spans


def citations(st,texts,index):
    defs={k.casefold():k for k in st['defs']}
    st['constitutionRefs']=extract_constitution_refs(st,texts)
    schedule_text=defaultdict(list);body_paths=defaultdict(set)
    for rec,t in zip(st['sections'],texts):
        if rec['ctx'].startswith('sch'):schedule_text[rec['ctx']].append(t)
        if rec['ctx']=='body':
            body_paths[rec['label']].update(v['path'] for v in rec['subs'])
    external_schedules=set()
    for ctx,parts in schedule_text.items():
        blob=' '.join(parts)
        if (AMEND_DIRECTION.search(blob) and re.search(r"\b(?:in|after|for|before)\s+(?:the\s+)?section\b",blob,re.I)
                or re.search(r"\b(?:Pakistan Penal Code|predicate offen[sc]es)\b",blob,re.I) and
                re.search(r"\b(?:offen[sc]es?|punishment|imprisonment|sections)\b",blob,re.I)):
            external_schedules.add(ctx)
    other_act_defined=any(re.search(r'''["'](?:the )?Act["']\s+means\s+(?:the\s+)?[A-Z]''',t,re.I) for t in texts)
    finance=bool(re.match(r'(?:the )?Finance (?:Act|Ordinance)',st['title'],re.I))
    for rec,t in zip(st['sections'],texts):
        locations=rec.pop('_locations',[])
        if rec['omitted'] or (rec['ctx']!='body' and len(re.findall(r'\bDitto\b',t,re.I))>2):
            continue
        site=rec['ctx']+":"+rec['label']
        q_amend = quoted_amend_spans(t)
        ext=titles(t,index)
        prefixes=pinpoint_prefixes(t)
        pre_by_end={};post_by_start={};all_internals=[]
        if ext:
            all_internals=list(INTERNAL.finditer(t))
            for idx_m, m in enumerate(all_internals):
                link=re.match(r"\s+of\s+(?:the\s+)?",t[m.end():],re.I)
                if link:pre_by_end[m.end()+link.end()]=(idx_m, m)
                post_by_start[m.start()]=m
        caption=re.split(r"[⸺⸻]",rec['heading'],maxsplit=1)[0].rstrip(" .")
        cap_end=len(caption) if (rec['ctx']=='body' and caption and t.startswith(caption) and
                                 re.match(r"\s*[.—–⸺⸻]+\s*\S",t[len(caption):])) else 0
        ranges=[]
        for a,b,title,code in ext:
            if any(lo <= a and b <= hi for lo, hi in q_amend): continue
            if code==st['code'] or norm(title)==norm(st['title']):continue
            # Self-citation in the short-title clause, even across brackets.
            if re.search(r"\b(?:called|cited as)\s+(?:the\s+)?(?:\bNo\.\s*\d+|[^.;:]){0,150}$",t[max(0,a-175):a],re.I):continue
            if b<=cap_end and 'constitution' not in title.lower():continue
            pre_pair=pre_by_end.get(a)
            if pre_pair:
                idx_m, pre = pre_pair
                # Walk backward over coordinated "section X or/and section Y of <Act>"
                # so the first member is not silently dropped (e.g. CrPC 156/199 -> PPC 497).
                chain_ms = [pre]
                j = idx_m - 1
                while j >= 0:
                    prev_m = all_internals[j]
                    cur_start = prefixes.get(chain_ms[0].start(), (chain_ms[0].start(), ()))[0]
                    between = t[prev_m.end():cur_start]
                    pat = (r"\s*(?:,\s*)?(?:and|or)\s+" if len(chain_ms) == 1
                           else r"\s*(?:,\s*(?:(?:and|or)\s+)?|\s+(?:and|or)\s+)")
                    if re.fullmatch(pat, between, re.I):
                        chain_ms.insert(0, prev_m)
                        j -= 1
                    else:
                        break
                items = []
                for cm in chain_ms:
                    items.extend((s, b, sec, sub) for s, _, sec, sub in section_designators(t, cm, prefixes))
            else:
                # "Under the X Act, 1925 (XXXIX of 1925), section 360 or
                # section 361" scopes both pinpoints to the same enactment.
                items=[]
                link=re.match(r"\s*,\s*(?=sections?\b)",t[b:],re.I)
                post=post_by_start.get(b+link.end()) if link else None
                while post and not re.match(r"\s+of\b",t[post.end():],re.I):
                    items.extend((a,e,sec,sub) for _,e,sec,sub in section_designators(t,post,prefixes))
                    link=re.match(r"(?:\s*,\s*(?:(?:and|or)\s+)?|\s+(?:and|or)\s+)(?=sections?\b)",t[post.end():],re.I)
                    post=post_by_start.get(post.end()+link.end()) if link else None
            target_bp = index.body_paths.get(code, {}) if code else {}
            for start,end,section,sub in items or [(a,b,'','')]:
                if sub and code and section:
                    avail = target_bp.get(section, ())
                    if avail and sub not in avail:
                        if sub.startswith('l/') and '1/' + sub[2:] in avail:
                            sub = '1/' + sub[2:]
                        else:
                            # Apply the same unique-numeric-parent fallback that internal refs get
                            # (e.g. "clause (t) of section 4 CrPC" -> 4(1)(t)).
                            opts = [p for p in avail if re.fullmatch(r'\d+[A-Z]*/' + re.escape(sub), p)]
                            if len(opts) == 1:
                                sub = opts[0]
                st['externalRefs'].append(dict(site=site,target_code=code,target_text=title,
                    target_section=section,target_sub=sub,resolved=bool(code),raw=t[start:end],context=snippet(t,start,end)))
            ranges.append((a,b))
        amending=bool(AMENDING.search(t) or (AMEND_DIRECTION.search(t) and (
                          finance or ranges and re.search(r"\b(?:in|for|after|before|new|following)\s+(?:the\s+)?(?:sub[- ]?)?section\b",t,re.I))) or
                      rec['ctx'] in external_schedules)
        other_sections=bool((other_act_defined or st['act_type'] in ('Rules','Order','Ordinance','Regulation')) and
                re.search(r"\b(?:sections?|provisions?)\s+of\s+the\s+Act\b",t,re.I))
        prefixes=pinpoint_prefixes(t)
        masked=list(q_amend)
        for m in INTERNAL.finditer(t):
            # Reserve spans even when an external/amending scope guard below
            # rejects the reference: its prefix is never a bare local use.
            masked.append((prefixes.get(m.start(),(m.start(),()))[0],m.end()))
            if any(lo <= m.start() and m.end() <= hi for lo, hi in q_amend): continue
            if norm(st['title']).startswith('qanun e shahadat') or rec['ctx'].startswith('ch'):
                # The provisions of the evidence Order are articles; a
                # "section" in its illustrations is not an internal article.
                continue
            after=t[m.end():m.end()+460]; pre=t[max(0,m.start()-320):m.start()]
            if m.end()<=cap_end:continue
            if (re.match(r"\s+inserted\s+(?:by|under)\b",after,re.I) and
                    re.search(r"\bwhich\s+(?:stands?|was|is)\s+(?:omitted|repealed)\b",after.split(';',1)[0],re.I)):
                continue
            if rec['ctx'].startswith('sch') and re.match(r"^\.\s+[A-Z]",after):
                # “Section 9. Immunities from taxation” in an annexed
                # instrument is a heading, not a reference to host s.9.
                continue
            proximal=re.match(r"^\s*of\s+this\s+(Act|Ordinance|Code|Order|Regulation)\b",after,re.I)
            if (EXTERNAL_OF.match(after) or amending or other_sections and not proximal or
                    (not proximal and (re.match(r'^\s+thereof\b',after,re.I) or
                     re.search(r'\b(?:said|aforesaid)\s+$',pre,re.I))) or
                    re.match(r"^\s*(?:\]|,)?\s*ibid\b",after,re.I) or
                    re.search(r"(?i)\bsub[\s-]$",pre) or re.match(r"^\s*(?:of|[-/]\d)",after,re.I) and not proximal):
                continue
            if not proximal:
                left=pre[-160:]
                if re.search(rf"\b(?:Act|Ordinance|Order|Regulation)\s+(?:No\.?\s*)?{NUMBER}\s+of\s+{YEAR}[\s,;]*$",left,re.I):
                    continue
                # Shared qualifiers scope the whole designator list, including
                # intervening 'both inclusive', clause numbers and brackets.
                spans=[(a,b) for a,b in ranges if m.end()<=a<m.end()+460]
                spans+=[(m.end()+q.start(),m.end()+q.end()) for q in SERIAL_SCOPE.finditer(after)]
                spans+=[(m.end()+q.start(),m.end()+q.end()) for q in EXTERNAL_SUFFIX.finditer(after)]
                if any(not LIST_GLUE.sub('',t[m.end():a]).strip() for a,b in spans):
                    continue
                if any(b<=m.start() and m.start()-b<120 and not LIST_GLUE.sub('',re.sub(
                        rf'\((?:[A-Za-z. ]+\s+)?{NUMBER}\s+of\s+{YEAR}\s*\)','',t[b:m.start()],flags=re.I)).strip()
                        for a,b in ranges):
                    continue
                if re.search(rf"\b(?:Act|Ordinance|Code|Order),?\s*{YEAR}\s*,?\s*"
                             rf"\(\s*[^)]{{0,35}}\bof\s+{YEAR}\s*\)\s*,?\s*$",pre,re.I):
                    continue
            clause=re.split(r"(?<=[.;!?])\s+(?=[A-Z])|;",pre)[-1]
            if not proximal and (ANAPHORA.search(clause) or GOV_UNDATED.search(clause) or
                    re.search(r"\b(?:same|that|said|principal|repealed|aforesaid)\s+(?:Act|Code|Ordinance)\b",pre,re.I)):
                continue
            if not proximal and norm(st['title']).startswith("code of criminal procedure") and re.search(
                    r"\b(?:offence|offences|rape|sexual abuse|punishable)\b[^.;]{0,210}$",clause,re.I):
                # A procedural Code often assumes its reader knows the offences
                # are under a different (substantive) Code, without naming it.
                continue
            if not proximal and any(b<=m.start() and m.start()-b<=320 and
                    not re.search(r";|\.\s+(?=[A-Z])",t[b:m.start()]) and
                    GOV.search(t[max(0,a-36):a]) for a,b in ranges):
                continue
            for a,b,target,path in section_designators(t,m,prefixes):
                available=body_paths.get(target,())
                if path and path not in available:
                    if path.startswith('l/') and '1/'+path[2:] in available:
                        path='1/'+path[2:]
                    else:
                        # A printed "clause (b) of section X" or "clause (50)(d) of section 2"
                        # may omit its unique parent subsection. Resolve only when one numeric
                        # parent matches; retain the literal citation in raw in all cases.
                        options=[p for p in available if re.fullmatch(r'\d+[A-Z]*/'+re.escape(path),p)]
                        if len(options)==1:path=options[0]
                st['internalRefs'].append(dict(site=site,target=target,target_sub=path,
                    ref_kind='section_sub' if path else 'section',raw=t[a:b],context=snippet(t,a,b)))
        if rec['ctx']=='body' and not amending and not other_sections:
            for a,b,path in bare_designators(t,locations,masked,ranges):
                st['internalRefs'].append(dict(site=site,target=rec['label'],target_sub=path,
                    ref_kind='bare_sub',raw=t[a:b],context=snippet(t,a,b)))
        for m in DEFREF.finditer(t):
            term=defs.get(m[1].casefold())
            if term and not re.match(r"\s*,?\s*(?:shall\s+)?(?:means?|includes?)\b",t[m.end():],re.I):
                st['defRefs'].append(dict(site=site,target=term,context=snippet(t,m.start(),m.end())))


def internal_strata(st):
    by_ctx_label=defaultdict(list)
    for s in st['sections']:
        paths=defaultdict(set)
        for v in s['subs']:
            paths[v['path']].add(v['status'])
        by_ctx_label[(s['ctx'], s['label'])].append((s['omitted'], paths))
    for r in st['internalRefs']:
        ctx='body' if r['ref_kind'] in ('section','section_sub') else r['site'].split(':',1)[0]
        options=by_ctx_label[(ctx, r['target'])]
        if not options:
            yield 'internal_fault',r
            continue
        live=[paths for omitted, paths in options if not omitted]
        if not live:
            yield 'omitted_ref',r
            continue
        sub=r['target_sub']
        if not sub:
            yield 'internal_ok',r
            continue
        statuses={st_val for paths in live for st_val in paths.get(sub, ())}
        yield ('sub_fault' if not statuses else 'sub_ok' if 'inForce' in statuses else 'sub_omitted'), r


def sample(path,statutes):
    if path.is_file():
        with path.open(encoding="utf-8", newline="") as existing:
            if any((row.get("verdict") or "").strip() for row in csv.DictReader(existing)):
                raise RuntimeError(f"Refusing to overwrite annotated precision sample {path}; pass a fresh --sample-out path")
    buckets=defaultdict(list)
    by_code={st['code']: st for st in statutes}
    target_secs={}
    for st in statutes:
        m = defaultdict(list)
        for s in st['sections']:
            paths = defaultdict(set)
            for v in s['subs']:
                paths[v['path']].add(v['status'])
            m[(s['ctx'], s['label'])].append((s['omitted'], paths))
        target_secs[st['code']] = m
    for st in statutes:
        for key,r in internal_strata(st):
            buckets[key].append((key,st['code'],st['title'],r['site'],r['target'],st['code'],r['target_sub'],r['ref_kind'],r['raw'],r['context']))
        for r in st['constitutionRefs']:
            key='const_ref'
            buckets[key].append((key,st['code'],st['title'],r['site'],r['target_article'],'',r['target_sub'],'article',r['raw'],r['context']))
        for r in st['externalRefs']:
            key='external_resolved' if r['resolved'] else 'external_unresolved'
            buckets[key].append((key,st['code'],st['title'],r['site'],r['target_text'],r['target_code'],r.get('target_sub',''),'external',r['raw'],r['context']))
            if r['resolved'] and r.get('target_section'):
                tc = r['target_code']
                tst = by_code.get(tc)
                if tst and tst['extraction_status'] == 'native_text' and tst['sections']:
                    opts = target_secs[tc].get(('body', r['target_section']), [])
                    sub = r.get('target_sub', '')
                    is_fault = False
                    if not opts:
                        is_fault = True
                    else:
                        live = [p for om, p in opts if not om]
                        if not live:
                            is_fault = True
                        elif sub and not any('inForce' in p.get(sub, ()) for p in live):
                            is_fault = True
                    if is_fault:
                        buckets['cross_fault'].append(('cross_fault',st['code'],st['title'],r['site'],r['target_section'],tc,sub,'cross',r['raw'],r['context']))
    rng=random.Random(20260401)
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("w",encoding="utf-8",newline="") as f:
        w=csv.writer(f, lineterminator="\n")
        w.writerow("sample_id,stratum,source_code,source_title,site,target,target_code,target_sub,ref_kind,raw,context,verdict,judge_note".split(","))
        n=0
        for k in ('internal_ok','internal_fault','omitted_ref','sub_ok','sub_fault','sub_omitted','const_ref','external_resolved','external_unresolved','cross_fault'):
            for r in rng.sample(buckets[k],min(40,len(buckets[k]))):
                n+=1
                w.writerow((f"PK-REF-{n:04}",*r,"",""))


def safe_extract(job):
    return extract(job)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--manifest",type=Path,default=Path('src-data/manifest.json'))
    ap.add_argument("--out",type=Path,default=Path('src-data/parse-cache.json'))
    ap.add_argument("--sample-out",type=Path,default=Path('src-data/precision-sample-unannotated.csv'))
    ap.add_argument("--texts-out",type=Path,help="Write cleaned operative texts keyed by statute and site (__body__ for the entire body)")
    ap.add_argument("--footnotes-out",type=Path,help="Write numbered amendment notes with one-based PDF page numbers")
    ap.add_argument("--limit",type=int,help="Test a deterministic landmark-inclusive slice")
    args=ap.parse_args()
    if args.limit is not None and args.out.resolve() == Path('src-data/parse-cache.json').resolve():
        ap.error("--limit requires a separate --out path so the production parse-cache.json is not overwritten")
    if args.sample_out.is_file():
        with args.sample_out.open(encoding="utf-8", newline="") as existing:
            if any((row.get("verdict") or "").strip() for row in csv.DictReader(existing)):
                raise RuntimeError(f"Refusing to overwrite annotated precision sample {args.sample_out}; pass a fresh --sample-out path")
    rows=json.loads(args.manifest.read_text())
    constit=lambda x: norm(x['title']).startswith("constitution of the islamic republic of pakistan")
    ix=[i for i,x in enumerate(rows) if not constit(x)]
    excluded=len(rows)-len(ix)
    if args.limit is None:
        selected=set(ix)
    else:
        priority=[i for i in ix if norm(rows[i]['title']).startswith((
            'code of civil procedure','code of criminal procedure','contract act 1872','companies act 2017',
            'pakistan penal code','income tax ordinance 2001','prevention of electronic crimes act',
            'federal excise act 2005','police act 1861','railways act 1890','motor vehicles act 1939',
            'offence of zina','state bank of pakistan act 1956','elephants preservation act 1879',
            'national anti money laundering and counter financing','countervailing duties act 2015',
            'national university of technology act 2018',
            'elections act 2017','qanun e shahadat','anti terrorism act 1997','abandoned properties management'))]
        priority.extend(i for i in ix if i not in priority and rows[i].get('error'))
        rest=[i for i in ix if i not in priority]
        random.Random(20260401).shuffle(rest)
        selected=set((priority+rest)[:args.limit])
    with ProcessPoolExecutor(max_workers=4) as pool:
        data=dict(zip(sorted(selected),pool.map(safe_extract,((args.manifest.parent,rows[i]) for i in sorted(selected)))))
    all_st=[]
    used=set()
    for i in ix:
        if i in data:
            st=data[i][0]
        else:
            st=metadata(rows[i])
            st['code']=identify(st)
        base=st['code']
        n=1
        while st['code'] in used:
            n+=1;st['code']=base+"-"+str(n)
        used.add(st['code']);all_st.append(st)
    index=Federal(all_st)
    statutes=[];section_texts={};footnotes={}
    for st,texts in data.values():
        notes=st.pop('footnotes',[])
        if args.footnotes_out:footnotes[st['code']]=notes
        body=st.pop('section_texts',{})
        if args.texts_out:section_texts[st['code']]=body
        citations(st,texts,index)
        statutes.append(st)
    summary={k:0 for k in ("native_text","scanned_or_empty","upstream_wrong_pdf","error","upstream_404","total_sections",
            "active_sections","omitted_sections","total_subdivisions","total_defs","total_internal_refs",
            "total_external_refs","resolved_external_refs","unresolved_external_refs","total_def_refs",
            "total_constitution_refs","section_sub_refs","bare_sub_refs")}
    summary.update(total_in_manifest=len(rows),excluded_constitution=excluded,parsed_statutes=len(statutes))
    for st in statutes:
        summary[st['extraction_status']]+=1
        for sec in st['sections']:
            summary['total_sections']+=1
            summary['omitted_sections' if sec['omitted'] else 'active_sections']+=1
            summary['total_subdivisions']+=len(sec['subs'])
        for target,field in [('total_defs','defs'),('total_internal_refs','internalRefs'),
                             ('total_external_refs','externalRefs'),('total_def_refs','defRefs'),
                             ('total_constitution_refs','constitutionRefs')]:
            summary[target]+=len(st[field])
        for r in st['internalRefs']:
            if r['ref_kind']!='section':summary[r['ref_kind']+'_refs']+=1
        for r in st['externalRefs']:
            summary['resolved_external_refs' if r['resolved'] else 'unresolved_external_refs']+=1
    args.out.parent.mkdir(parents=True,exist_ok=True)
    with args.out.open("w",encoding="utf-8") as f:
        json.dump(dict(generated_at=datetime.now(timezone.utc).isoformat(),source="pakistancode.gov.pk",
                       summary=summary,statutes=statutes),f,ensure_ascii=False,separators=(',',':'))
        f.write("\n")
    sample(args.sample_out,statutes)
    for path,sidecar in ((args.texts_out,section_texts),(args.footnotes_out,footnotes)):
        if path:
            path.parent.mkdir(parents=True,exist_ok=True)
            with path.open('w',encoding='utf-8') as f:
                json.dump(sidecar,f,ensure_ascii=False,separators=(',',':'))
                f.write('\n')
    print(json.dumps(summary))


if __name__=="__main__":
    main()
