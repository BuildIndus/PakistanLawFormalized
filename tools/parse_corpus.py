#!/usr/bin/env python3
"""Extract provisions and conservative, occurrence-level citations from Pakistan Code PDFs.

Uses Poppler's layout text, not OCR. Contents are an independent checksum, never
synthetic provisions. Missing PDFs remain known titles in the federal index.
"""
import argparse
import csv
import json
import random
import re
import subprocess
import sys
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
                rf"(?P<num>{NUMBER})\s+of\s+(?P<year>{YEAR})\b", re.I)
LABEL = r"\d{1,3}(?:[-‐‑–]?[A-Z]{1,5})?"
SEC = re.compile(rf'''^\s*(?:(?:\d{{1,2}}\s*)?[\["']\s*)*(?P<label>{LABEL})'''
                 rf"(?:(?:\s+(?:to|and)\s+|[-–])(?P<end>\d{{1,3}}))?[.,．]\s*(?P<title>.*)$")
CONTENTS = re.compile(r"^(?:(?:TABLE|ARRANGEMENT)\s+OF\s+)?(?:CONTENTS|SECTIONS)\.?$", re.I)
SCHEDULE = re.compile(r"^(?:THE\s+)?(?:(?:FIRST|SECOND|THIRD|FOURTH|FIFTH|SIXTH|"
                      r"SEVENTH|EIGHTH|NINTH|TENTH|ELEVENTH|TWELFTH|THIRTEENTH|FOURTEENTH|"
                      r"FIFTEENTH|SIXTEENTH|SEVENTEENTH)\s+)?(?:SCHEDULE|APPENDIX|ANNEXURE|FORM)"
                      r"(?:[\s–—-]+[A-Z\d]{1,5})?\s*[\]]?$")
FOOT = re.compile(r"^\s*(?:\d{1,3}\s*[.)]?\s*|\*\s+)(?:Subs\.|Ins\.|Omitted\b|Rep\.|Added\b|"
                  r"Amended\b|Substituted\b|Inserted\b|For the words|The words?|Original\b|See\s+|"
                  r"Cl\.|Proviso\b|Explanation\b|New section|Clause\b|w\.\s*e\.\s*f\.|ibid\.|"
                  r"Repealed\b|Vide\b|Section\s+\d+\s+(?:was |has been )?(?:inserted|omitted|subs)|"
                  r"The original\b|This (?:section|Act|clause) was|Numbered\b)", re.I)
RULE = re.compile(r"^\s*(?:_{8,}|─{8,}|—{8,}|-{10,})\s*$")
FOOTER = re.compile(r"^(?:Page\s+\d+\s+(?:of|/)\s+\d+|Updated (?:till|up to).*)$", re.I)
STARS = re.compile(r"^\s*\d*\s*[\[\]*.\s—_-]+\s*$")
OMIT = re.compile(r"^(?:\d+\s*)?\[?\s*(?:Omitted|Repealed|Rep\.)(?:\s+by\s+[^\[\]]+)?"
                  r"\s*[\].;:-]*$", re.I)


def clean_pages(raw):
    pages = raw.translate(TRANSLATE).split("\f")
    if pages and not pages[-1].strip():
        pages.pop()
    unfiltered = [p.splitlines() for p in pages]
    repeated = Counter()
    for lines in unfiltered:
        top = [l.strip() for l in lines if l.strip()][:2]
        repeated.update(set(top))
    cleaned = []
    for lines in unfiltered:
        # Footnotes may have no printed rule. Recover separate marker lines
        # and the *first* note in a block even if its wording is idiosyncratic.
        cut = len(lines)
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
                cut = i
                # Earlier notes separated from the body by a vertical gap.
                for k in range(i-1, max(-1, i-42), -1):
                    if re.match(r"^\s*(?:\d{1,2}(?:[A-Z][a-z]|\s+[A-Z]|\s*$)|\*\s*$)", lines[k]) and (
                            k >= 2 and not lines[k-1].strip() and not lines[k-2].strip()):
                        cut = k
                        break
                break
        out = []
        for k, line in enumerate(lines[:cut]):
            s = line.strip()
            if not s or FOOTER.fullmatch(s) or RULE.fullmatch(line) or re.fullmatch(r"\d+|[.*_]{1,3}", s):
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


def labels(m):
    first = re.sub(r"[-‐‑–]", "", m["label"])
    if m["end"] and first.isdigit() and 0 < int(m["end"])-int(first) < 600:
        return [str(k) for k in range(int(first), int(m["end"])+1)]
    return [first]


def boundary(lines):
    toc = next((i for i,s in enumerate(lines[:200]) if CONTENTS.fullmatch(s.strip())), None)
    first_one=None
    for i,l in enumerate(lines[:5000]):
        if toc is not None and i<=toc:continue
        one=re.match(r"^\s*(?:\[+)?1[.,\s]+\s*(Short title|Title and extent|Title, commencement)\b",l,re.I)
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


def omitted(text, toc_head):
    text = flat(text)
    if OMIT.fullmatch(text) or (STARS.fullmatch(text) and "*" in text):
        return True
    # Historical editions retain a bracketed former heading followed by an
    # editorial repeal citation. Do not infer repeal from an inline deletion.
    return bool(re.fullmatch(r"\[?[^]]{1,400}\]\s*[.—_-]*\s*(?:Rep\.|Repealed|Omitted)\s+by\b.{0,500}", text, re.I)
                and not re.search(r"\b(?:shall|may)\b", text, re.I))


DEF = re.compile(r'''["']([A-Za-z][\w '/&.-]{0,72}?)["']\s*,?\s*(?:shall\s+)?(?:means?|includes?)\b''', re.I)

def schedule_caption(s):
    # Brackets are often literal amendment marks around the schedule number.
    q=re.split(r"\.\s*(?:[—–_-]+|\[)",s,maxsplit=1)[0]
    q=re.sub(r"[\[\]]", "", q).strip(" .").strip()
    return q if SCHEDULE.fullmatch(q) else ""


def schedule_ordinal(s):
    ordinals=("FIRST SECOND THIRD FOURTH FIFTH SIXTH SEVENTH EIGHTH NINTH TENTH "
              "ELEVENTH TWELFTH THIRTEENTH FOURTEENTH FIFTEENTH SIXTEENTH SEVENTEENTH").split()
    for n,word in enumerate(ordinals,1):
        if re.search(rf'\b{word}\s+SCHEDULE',s):return n
    m=re.search(r'\bSCHEDULE[\s–—-]+([IVX]+|\d+)$',s)
    if m:
        if m[1].isdigit():return int(m[1])
        values={'I':1,'V':5,'X':10};a=[values[x] for x in m[1]]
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
                sections.append(dict(ctx=f'ch{chapter}',label=label,heading=head[:200],omitted=False,subs=[]))
                blocks.append([head])
            else:active=None
        elif active is not None:blocks[active].append(s)
    return sections,[flat(' '.join(parts)) for parts in blocks],[],[],0


def structure(lines):
    if any("ESTACODE"==s.strip().upper() for s in lines[:12]) and any(
            "compilation" in s.lower() for s in lines[:150]):
        return manual_sections(lines)
    toc, start = boundary(lines)
    toc_heads = {}
    if toc is not None:
        for line in lines[toc+1:start]:
            if schedule_caption(line.strip()):
                break
            m = SEC.match(line)
            if not m:
                bare=re.match(rf"^\s*({LABEL})\s+([A-Z][^\n]+)$",line)
                if bare:m=SEC.match(bare[1]+". "+bare[2])
            if m:
                for lab in labels(m):
                    toc_heads.setdefault(lab, flat(m['title']).strip(" ."))
    operative_labels=set()
    for l in lines[start:]:
        if schedule_caption(l.strip()):break
        if (actual:=SEC.match(l)) and actual['title'] and re.match(r"""^[\[("'A-Za-z*]""",actual['title']):
            operative_labels.update(labels(actual))
    ctx, nsch = "body", 0
    records, blocks, defs = [], [], []
    current, previous, seen = None, "", set()
    hist, divisions, nested_rule = [], {}, False
    def begin(label,head):
        records.append(dict(ctx=ctx,label=label,heading="",omitted=False,subs=[]))
        blocks.append([head])
        return len(records)-1
    for line in lines[start:]:
        s = line.strip()
        if s.startswith('@@DELETION '):
            # This marker can only be supplied by the PDF layout pass when a
            # raised note number adjoins an otherwise blank operative line.
            # The note names the omitted section. Independently require the
            # contents to identify the same label as omitted, not active.
            restored=SEC.match(s.removeprefix('@@DELETION '))
            if restored and ctx=='body':
                for lab in labels(restored):
                    if (re.match(r"^\[?\s*(?:Omitted|Repealed)\b",toc_heads.get(lab,''),re.I)
                            and (ctx,lab) not in seen and lab not in operative_labels):
                        begin(lab,"[Omitted]")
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
            unit=re.match(r"^(Part|Division|Section)\s*[-–—:]*\s*([A-Z0-9]+)\b(.*)$",q,re.I)
            if unit and (unit[1].lower()!='section' or unit[2].isalpha()) and (not unit[3].strip() or re.match(r"^[.:—–-]",unit[3]) or
                         re.match(r"^Section[-–]",q)):
                rank={'part':0,'division':1,'section':2}[unit[1].lower()]
                divisions={k:v for k,v in divisions.items() if k<rank}
                divisions[rank]=unit[1].lower()+unit[2].upper()
                nested_rule=False
                current=begin('/'.join(divisions.values()),unit[3].strip(' .:—–-'))
                continue
            roman=re.match(r"^([IVX]+)\.\s+(Ordinary Powers|Additional Powers|Powers of)\b",q,re.I)
            if roman:
                # An editorial '[Omitted]' after a Schedule part heading
                # describes the part, and isn't an operative cross-reference.
                current=None;continue
            item=re.match(r"^\s*\[?\((\d+[A-Z]*|[a-z])\)\s*(.+)",s)
            if item and divisions and not nested_rule:
                current=begin('/'.join([*divisions.values(),item[1]]),item[2]);continue
        # PECA prints some inserted sections as "(2G) Powers..." while the
        # official contents prints "2G. Powers...". Require heading agreement.
        pm=re.match(rf"^\[?\(({LABEL})\)\s+(.+)",s)
        if pm and pm[1] in toc_heads and flat(pm[2]).lower().startswith(toc_heads[pm[1]].lower()[:10]):
            line=pm[1]+". "+pm[2]
        # Gazette text layers confuse lowercase L / uppercase I and digit 1,
        # or enclose the label in its own editorial brackets. Use the actually
        # printed heading to corroborate, never instantiate a contents row.
        line=re.sub(r"^(?:(?:\d{1,3}[a-z]?\s*,\s*)+\d{0,3}[a-z]?\s*(?=\[)|\*+(?=\s*\d))","",line.strip())
        line=re.sub(r"^\[+\((?=\d{1,3}[A-Z]+\.\s+[A-Z])", "[",line)
        if ctx=='body' and hist and (expected:=toc_heads.get(str(hist[-1]+1))):
            # Some historic PDFs print the operative heading with no numeric
            # label at all. Require its complete distinctive contents heading,
            # the correct sequence, and an operative punctuation boundary.
            fragment=re.split(r'[.—–]',s,maxsplit=1)[0].strip()
            if len(fragment)>25 and fragment.casefold()==expected.casefold():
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
        if m:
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
            for lab in labs:
                seen.add((ctx,lab))
                if ctx == "body":
                    hist.append(int(re.match(r"\d+",lab)[0]))
                current=begin('/'.join([*divisions.values(),lab]) if divisions else lab,m['title'])
        elif current is not None:
            blocks[current].append(s)
    texts = []
    for rec, pieces in zip(records, blocks):
        # Exclude chapter banners (common after the last sentence of a section).
        while len(pieces)>1 and (pieces[-1].isupper() or re.fullmatch(r"[.\s_*—\[\]]+",pieces[-1]) and "*" not in pieces[-1]):
            pieces.pop()
        text = flat(" ".join(pieces))
        texts.append(text)
        toc_head = toc_heads.get(rec["label"], "") if rec["ctx"]=="body" else ""
        rec["heading"] = heading(text, toc_head)
        rec["omitted"] = omitted(text,toc_head)
        if rec["omitted"]:
            continue
        subs=[]
        for p in pieces:
            markers = re.findall(r"(?:^|[—–−_:]\s*|\.\s+|\[\s*)\s*\((\d+[A-Za-z]?|[a-z]{1,4})\)",p)
            for v in markers:
                kind = "ss" if v[0].isdigit() else "scl" if re.fullmatch(r"i{1,3}|iv|vi{0,3}|ix|x{1,3}",v) else "cl"
                subs.append(f"{kind}:({v})")
            if re.match(r"^\s*\[?Provided\s+(?:further\s+|also\s+)?that\b",p,re.I):
                subs.append("prov")
            if re.match(r"^\s*\[?Explanation\b",p,re.I):
                subs.append("expl")
        if re.match(r"^(?:Definitions?|Interpretation|Interpretations)\b",rec["heading"],re.I):
            for term in DEF.findall(text):
                term=flat(term)
                subs.append("def:"+term); defs.append(term)
        rec["subs"] = uniq(subs)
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
    st.update(year=x.get("year_from_title") or 0,slug=x.get("id") or re.sub(r"\W+","-",st["title"].lower()).strip("-"),
              pages=0, extraction_status="error",contents_sections=[],sections=[],defs=[],internalRefs=[],externalRefs=[],defRefs=[])
    if not st['year']:
        ym = re.search(YEAR,st['act_number'] or st['title'])
        st['year'] = int(ym[0]) if ym else 0
    return st


def extract(job):
    root,x=job
    st=metadata(x)
    st['code']=identify(st)
    if not st['pdf_file'] or not (Path(root)/st['pdf_file']).is_file():
        if '404' in str(x.get('error')):
            st['extraction_status']='upstream_404'
        return st,[]
    path = Path(root)/st['pdf_file']
    res=subprocess.run(["pdftotext","-layout","-enc","UTF-8",str(path),"-"],capture_output=True,timeout=240)
    if res.returncode:
        print(f"{st['slug']}: pdftotext exit {res.returncode}",file=sys.stderr)
        return st,[]
    raw=res.stdout.decode('utf-8',errors='replace')
    st['pages']=raw.count('\f')
    if sum(c.isalnum() for c in raw)<150:
        st['extraction_status']='scanned_or_empty'
        return st,[]
    st['extraction_status']='native_text'
    lines,st['pages']=clean_pages(typeset_text(path,raw))
    st['sections'],texts,st['contents_sections'],st['defs'],start=structure(lines)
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
        m = re.match(r"\s*(?:\d{1,3}|\*{1,3})(?![\d,])\s*(.*)", row[0][4])
        rest = (m[1] if m else "") + " " + " ".join(s[4] for s in row[1:])
        return bool(m and row[0][3] <= .8*body and row[0][1] < .3*W and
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


def page_lines(page, body, threshold):
    spans=[]
    for b in page.get_text("dict",flags=fitz.TEXTFLAGS_DICT & ~fitz.TEXT_PRESERVE_IMAGES)['blocks']:
        for l in b.get('lines',()):
            for v in l['spans']:
                if v['text'].strip():
                    spans.append((v['origin'][1],v['bbox'][0],v['bbox'][2],v['size'],v['text'],v['flags']))
    zone=footnote_band(page,spans,body)
    inzone=lambda s:zone is not None and zone[0]<s[0]<zone[1]
    # Notes ascend down the page from one left edge; numbers inside a quoted
    # former text are indented or out of sequence and continue the note.
    notes={};n=None;base=None;left=None
    for s in sorted(filter(inzone,spans),key=lambda s:(s[0],s[1])):
        if re.fullmatch(r"[.\s]*",s[4]):continue
        if base is None or s[0]-base>4.6:
            base=s[0]
            q=re.match(r"\s*(\d{1,3})(?![\d,])\s*(.*)",s[4],re.S) if s[3]<=.8*body else None
            if q and (left is None or abs(s[1]-left)<6) and (n is None or int(q[1])>int(n)):
                left=s[1];n=q[1];notes[n]=q[2];continue
        if n:notes[n]+=" "+s[4]
    body_spans=[s for s in spans if not inzone(s)]
    runs=[(s[0],s[1],s[2],s[4],None) for s in body_spans if s[3]>=threshold and not s[5]&1]
    # FBR prints a deleted section as a numbered blank "[ ]" and names it
    # only in its (stripped) note: keep that as an omitted-section line.
    for m in body_spans:
        if m[3]>.8*body or not re.fullmatch(r"\s*\d{1,3}(?:\s*,\s*\d{1,3}[a-z]?)*\s*",m[4]):continue
        synth=[x for k in re.findall(r"\d+",m[4]) for x in omitted_lines(notes.get(k,""))]
        if not synth:continue
        for i,r in enumerate(runs):
            if 0<=r[0]-m[0]<6 and -2<=r[1]-m[2]<6 and BLANK.match(r[3].strip()):
                row=" ".join(x[3] for x in runs if abs(x[0]-r[0])<=2.4)
                if re.fullmatch(r"[\s\[\].,;:—–-]*",BLANK.sub("",row)):
                    runs[i]=r[:4]+(synth,)
                break
    def assemble(group):
        synth=[x for r in sorted(group,key=lambda r:r[1]) if r[4] for x in r[4]]
        if synth:return synth
        buf="";end=None
        for y,x,x2,t,_ in sorted(group,key=lambda r:r[1]):
            if end is not None and x-end>1 and buf and not buf.endswith(' '):buf+=' '
            buf+=t;end=x2
        return [buf]
    lines=[];current=[];base=None
    for run in sorted(runs,key=lambda r:r[:2]):
        if base is None or run[0]-base>2.4:
            if current:lines.extend(assemble(current))
            base=run[0];current=[]
        current.append(run)
    if current:lines.extend(assemble(current))
    return lines, notes


def typeset_text(path, raw):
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
        return '\f'.join('\n'.join(page_lines(p,body,threshold)[0]) for p in d)+'\f'


def norm(s):
    s=re.sub(r"\s*\((?:as amended|updated|under review|same as on|as on|amended up to)[^)]*\)", "", s, flags=re.I)
    s=re.sub(r"\((?:[A-Z]{2,8}|CrPC)\)", "", s)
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


class Federal:
    """Keep ambiguity instead of resolving conflicting, yearless editions."""
    def __init__(self, statutes):
        self.names=defaultdict(list)
        self.base=defaultdict(list)
        self.ids=defaultdict(list)
        self.status={s['code']:s['extraction_status'] for s in statutes}
        self.canonical={s['code']:norm(s['title']) for s in statutes}
        for st in statutes:
            k=norm(st['title']); b=END_YEAR.sub("",k)
            for tab,key in [(self.names,k),(self.base,b)]:
                tab[key].append(st['code'])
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
        return ""

    def resolve(self,title,number):
        name=norm(title)
        yr=END_YEAR.search(name)
        if number:
            prefix,n,y=number.groups()
            spelled=self.single(self.names.get(name,()))
            if spelled:return spelled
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
                    return [w[:-1] if w.endswith('s') and not w.endswith('ss') else w for w in words if w not in generic]
                q=key(name)
                similar=[]
                for v in matches:
                    k=key(self.canonical[v])
                    if q and (q==k or len(q)>=3 and len(q)<=len(k) and k[-len(q):]==q):
                        similar.append(v)
                if self.single(similar):return self.single(similar)
                if yr and yr[1]!=y:return ""
                # Do not map an unindexed named statute to an unrelated
                # federal law merely because different serial series collide.
        alias=ALIASES.get(END_YEAR.sub("",name))
        if alias:
            if not yr or alias.endswith(" "+yr[1]):name=alias
        return self.single(self.names.get(name,())) or ("" if yr else self.single(self.base.get(name,())))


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
            if not TOKEN.fullmatch(token) or token in {"In","Under","Section","Whereas","Amendment","Amended","under"} or (
                    token.startswith('(') and re.search(rf"\bof\s+{YEAR}\b",token,re.I)) or re.match(r"Section[-–]",token,re.I):
                break
            parts.insert(0,(token,w.start()))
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


REFLABEL = r"\d{1,3}(?:[-‐‑–]?[A-Z]{1,5})?(?![\w.]\d|\w)"
SUB = r"(?:\s*\([0-9a-zA-Z]{1,4}\)){0,4}"
ATOM=REFLABEL+SUB
JOIN=r"(?:\s*,\s*(?:(?:and|or)\s+)?|\s+(?:and|or|to)\s+|\s*[-–]\s*)"
INTERNAL=re.compile(rf"(?<![-\w])(?i:sections?)\s+(?P<list>{ATOM}(?:{JOIN}{ATOM})*)")
TARGETS=re.compile(rf"(?:^|{JOIN})({REFLABEL}){SUB}")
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


def citations(st,texts,index):
    defs={k.casefold():k for k in st['defs']}
    schedule_text=defaultdict(list)
    for rec,t in zip(st['sections'],texts):
        if rec['ctx'].startswith('sch'):schedule_text[rec['ctx']].append(t)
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
        if rec['omitted'] or (rec['ctx']!='body' and len(re.findall(r'\bDitto\b',t,re.I))>2):
            continue
        site=rec['ctx']+":"+rec['label']
        ext=titles(t,index)
        ranges=[]
        for a,b,title,code in ext:
            if code==st['code'] or norm(title)==norm(st['title']):continue
            # Self-citation in the short-title clause, even across brackets.
            if re.search(r"\b(?:called|cited as)\s+(?:the\s+)?[^.;:]{0,120}$",t[max(0,a-155):a],re.I):continue
            pre=re.search(rf"(?<![-\w])(?i:sections?)\s+({REFLABEL}){SUB}\s+(?i:of\s+(?:the\s+)?)$",t[max(0,a-100):a])
            start=a if not pre else max(0,a-100)+pre.start()
            st['externalRefs'].append(dict(site=site,target_code=code,target_text=title,
                target_section=re.sub("[-‐‑–]","",pre[1]) if pre else "",resolved=bool(code),raw=t[start:b],context=snippet(t,start,b)))
            ranges.append((a,b))
        amending=bool(AMENDING.search(t) or (AMEND_DIRECTION.search(t) and (
                          finance or ranges and re.search(r"\b(?:in|for|after|before|new|following)\s+(?:the\s+)?(?:sub[- ]?)?section\b",t,re.I))) or
                      rec['ctx'] in external_schedules)
        other_sections=bool((other_act_defined or st['act_type'] in ('Rules','Order','Ordinance','Regulation')) and
                re.search(r"\b(?:sections?|provisions?)\s+of\s+the\s+Act\b",t,re.I))
        for m in INTERNAL.finditer(t):
            if norm(st['title']).startswith('qanun e shahadat') or rec['ctx'].startswith('ch'):
                # The provisions of the evidence Order are articles; a
                # "section" in its illustrations is not an internal article.
                continue
            after=t[m.end():m.end()+460]; pre=t[max(0,m.start()-320):m.start()]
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
            for q in TARGETS.finditer(m['list']):
                st['internalRefs'].append(dict(site=site,target=re.sub(r"[-‐‑–]","",q[1]).lstrip('0') or '0',
                                         raw=m[0],context=snippet(t,m.start(),m.end())))
        for m in DEFREF.finditer(t):
            term=defs.get(m[1].casefold())
            if term and not re.match(r"\s*,?\s*(?:shall\s+)?(?:means?|includes?)\b",t[m.end():],re.I):
                st['defRefs'].append(dict(site=site,target=term,context=snippet(t,m.start(),m.end())))


def sample(path,statutes):
    buckets=defaultdict(list)
    for st in statutes:
        sections={}
        for s in st['sections']:
            sections[s['label']]=s['omitted'] and sections.get(s['label'], True)
        for r in st['internalRefs']:
            key=('internal_fault' if r['target'] not in sections else
                 'omitted_ref' if sections[r['target']] else 'internal_ok')
            buckets[key].append((key,st['code'],st['title'],r['site'],r['target'],st['code'],r['raw'],r['context']))
        for r in st['externalRefs']:
            key='external_resolved' if r['resolved'] else 'external_unresolved'
            buckets[key].append((key,st['code'],st['title'],r['site'],r['target_text'],r['target_code'],r['raw'],r['context']))
    rng=random.Random(20260401)
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("w",encoding="utf-8",newline="") as f:
        w=csv.writer(f)
        w.writerow("sample_id,stratum,source_code,source_title,site,target,target_code,raw,context,verdict,judge_note".split(","))
        n=0
        for k in ('internal_ok','internal_fault','omitted_ref','external_resolved','external_unresolved'):
            for r in rng.sample(buckets[k],min(40,len(buckets[k]))):
                n+=1
                w.writerow((f"PK-REF-{n:04}",*r,"",""))


def safe_extract(job):
    try:
        return extract(job)
    except (OSError,subprocess.TimeoutExpired) as e:
        print(f"{job[1]['title']}: {e}",file=sys.stderr)
        st=metadata(job[1]);st['code']=identify(st)
        return st,[]


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--manifest",type=Path,default=Path('src-data/manifest.json'))
    ap.add_argument("--out",type=Path,default=Path('src-data/parse-cache.json'))
    ap.add_argument("--sample-out",type=Path,default=Path('results/precision-sample.csv'))
    ap.add_argument("--limit",type=int,help="Test a deterministic landmark-inclusive slice")
    args=ap.parse_args()
    rows=json.loads(args.manifest.read_text())
    constit=lambda x: norm(x['title'])=="constitution of the islamic republic of pakistan"
    ix=[i for i,x in enumerate(rows) if not constit(x)]
    excluded=len(rows)-len(ix)
    if args.limit is None:
        selected=set(ix)
    else:
        priority=[i for i in ix if rows[i].get('error') or norm(rows[i]['title']).startswith((
            'code of civil procedure','code of criminal procedure','contract act 1872','companies act 2017',
            'pakistan penal code','income tax ordinance 2001','prevention of electronic crimes act',
            'elections act 2017','qanun e shahadat','anti terrorism act 1997','abandoned properties management'))]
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
    statutes=[]
    for st,texts in data.values():
        citations(st,texts,index)
        statutes.append(st)
    summary={k:0 for k in ("native_text","scanned_or_empty","error","upstream_404","total_sections",
            "active_sections","omitted_sections","total_subdivisions","total_defs","total_internal_refs",
            "total_external_refs","resolved_external_refs","unresolved_external_refs","total_def_refs")}
    summary.update(total_in_manifest=len(rows),excluded_constitution=excluded,parsed_statutes=len(statutes))
    for st in statutes:
        summary[st['extraction_status']]+=1
        for sec in st['sections']:
            summary['total_sections']+=1
            summary['omitted_sections' if sec['omitted'] else 'active_sections']+=1
            summary['total_subdivisions']+=len(sec['subs'])
        for target,field in [('total_defs','defs'),('total_internal_refs','internalRefs'),
                             ('total_external_refs','externalRefs'),('total_def_refs','defRefs')]:
            summary[target]+=len(st[field])
        for r in st['externalRefs']:
            summary['resolved_external_refs' if r['resolved'] else 'unresolved_external_refs']+=1
    args.out.parent.mkdir(parents=True,exist_ok=True)
    with args.out.open("w",encoding="utf-8") as f:
        json.dump(dict(generated_at=datetime.now(timezone.utc).isoformat(),source="pakistancode.gov.pk",
                       summary=summary,statutes=statutes),f,ensure_ascii=False,separators=(',',':'))
        f.write("\n")
    sample(args.sample_out,statutes)
    print(json.dumps(summary))


if __name__=="__main__":
    main()
