#!/usr/bin/env python3
"""Trace fault rows to explicit amendment evidence in headings and footnotes."""

import argparse
import csv
import json
import re
from collections import Counter, defaultdict
from pathlib import Path


FAULT_FILES = {
    "faults-internal.csv": "missing_section",
    "faults-omitted.csv": "omitted_section",
    "faults-subdivisions.csv": "",
    "faults-cross-section.csv": "",
}
FAULT_FIELDS = (
    "fault_file", "source_code", "site", "target_code", "target_section",
    "target_sub", "fault_kind",
)
PROVENANCE_FIELDS = (
    "origin_role", "match_strength", "action", "amending_instrument",
    "amending_year", "amending_section", "effective_date", "evidence_text",
)
TARGET_ROLE = "target_omitted_or_repealed"
SOURCE_ROLE = "enclosing_citing_section_amended"
TARGET_ACTIONS = {"omitted", "repealed"}
SOURCE_ACTIONS = {"inserted", "substituted"}
FOOTNOTE_STRENGTHS = ("exact_footnote_label", "exact_page_superscript_anchor")
UNTRACED = dict.fromkeys(PROVENANCE_FIELDS, "") | {
    "origin_role": "untraced",
    "match_strength": "untraced",
}

ACTION_RE = re.compile(
    r"\b(?P<action>omitted\.?|om\.|repealed\.?|rep\.|substituted\.?|subs?\.|"
    r"inserted\.?|ins\.|amended\.?|amdt\.)\s+(?:by|vide|through)\s+",
    re.I,
)
ACTIONS = {
    "om": "omitted", "rep": "repealed", "sub": "substituted",
    "subs": "substituted", "ins": "inserted", "amdt": "amended",
}
YEAR = r"(?:17|18|19|20)\d{2}"
INSTRUMENT_KIND = r"(?:Act\.?|Ordinance|Ord\.|Order|Regulation|Decree)"
SERIAL = r"[IVXLCDM]+|\d+"
SERIAL_INSTRUMENT = re.compile(
    rf"(?:(?:(?:President['’]s\s+|Presidential\s+)?{INSTRUMENT_KIND}\s*|"
    rf"P\.\s*O\.\s*)(?:No\.?\s*)?)?(?:{SERIAL})\s+of\s+(?P<year>{YEAR})\b",
    re.I,
)
NAMED_INSTRUMENT = re.compile(
    rf"[A-Za-z](?:[^.;:\[\]]|\b(?:Amdt|No)\.){{0,215}}?\b{INSTRUMENT_KIND}"
    rf"\s*[,.\-–—]?\s*(?P<year>{YEAR})\b",
    re.I,
)
PAREN_SERIAL = re.compile(
    rf"\s*(?P<serial>\(\s*(?:Sindh?\s+)?(?:{INSTRUMENT_KIND}\s+(?:No\.?\s*)?)?"
    rf"(?:{SERIAL})\s+of\s+(?P<year>{YEAR})\s*\))",
    re.I,
)
AMENDING_SECTION = re.compile(
    r"(?<!\w)(?P<kind>s\.|ss\.|section(?:s)?\b)\s*"
    r"(?P<label>\d+[A-Za-z]*(?:\s*\([A-Za-z0-9]+\))*"
    r"(?:\s*(?:[-–—−]|\bto\b|\band\b|,)\s*\d+[A-Za-z]*(?:\s*\([A-Za-z0-9]+\))*)*)",
    re.I,
)
EFFECTIVE_DATE = re.compile(
    r"\bw\s*\.?\s*e\s*\.?\s*f\s*\.?\s*[,:\-]?\s*"
    r"(?:(?P<numeric>\d{1,2}\s*[-–—−/.]\s*\d{1,2}\s*[-–—−/.]\s*\d{2,4})\b|"
    r"(?:the\s*)?(?P<day>\d{1,2})(?:st|nd|rd|th)?\s+(?:day\s+of\s+)?"
    rf"(?P<month>[A-Za-z]+)[,\s]+(?P<year>{YEAR})\b)",
    re.I,
)
MONTHS = ("January February March April May June July August September October "
          "November December").lower().split()

LABEL = r"\d+[A-Za-z]{0,4}"
SUB_LABEL = r"\(\s*[A-Za-z0-9]+\s*\)"
UNIT = r"(?:sub[- ]?sections?|sub[- ]?clauses?|sub[- ]?articles?|clauses?|paragraphs?)"
SECTION_WORD = r"(?:(?:sections?|articles?)\s+|ss?\.\s*)"
SEPARATOR = r"(?:\s*(?:,\s*(?:and\s+)?|[-–—−])\s*|\s+(?:and|to)\s+)"
SECTION_SUBJECT = re.compile(
    rf"{SECTION_WORD}(?P<labels>{LABEL}(?:{SEPARATOR}{LABEL})*)"
    rf"(?P<subs>(?:\s*{SUB_LABEL})*)",
    re.I,
)
SUBJECT_PART = re.compile(rf"(?P<kind>{UNIT})\s*(?P<label>{SUB_LABEL})\s+of\s+", re.I)
BARE_SUBJECT = re.compile(rf"(?P<kind>{UNIT})\s*(?P<label>{SUB_LABEL})", re.I)
LEADING_BRACKETS = re.compile(r"^[\s\[(*†‡.—–_-]*(?:the\s+)?", re.I)
AMENDMENT_AUX = re.compile(r"\s+(?:(?:has|have)\s+been|was|were|is|are)$", re.I)


def effective_date(text):
    match = EFFECTIVE_DATE.search(text)
    if not match:
        return ""
    if match["numeric"]:
        return re.sub(r"\s*[-–—−/.]\s*", "-", match["numeric"])
    month = match["month"].lower()
    if month not in MONTHS:
        return ""
    return f"{int(match['day'])}-{MONTHS.index(month) + 1}-{match['year']}"


def amendments(text):
    """Yield the clause prefix and parsed citation for each explicit edit."""
    matches = list(ACTION_RE.finditer(text))
    for index, match in enumerate(matches):
        end = matches[index + 1].start() if index + 1 < len(matches) else len(text)
        citation = text[match.end():end]
        citation = re.sub(r"^\s*(?:the\b[\s,]*)?", "", citation, flags=re.I)
        instrument = SERIAL_INSTRUMENT.match(citation) or NAMED_INSTRUMENT.match(citation)
        if not instrument:
            continue
        remainder = citation[instrument.end():]
        serial = PAREN_SERIAL.match(remainder)
        instrument_name = instrument[0]
        if serial and serial["year"] == instrument["year"]:
            instrument_name += " " + re.sub(
                r"\(\s*([^)]*?)\s*\)", r"(\1)", serial["serial"]
            )
            remainder = remainder[serial.end():]
        # Do not collect citations or dates from a later editorial sentence.
        remainder = re.split(r"\.\s+(?=[A-Z][a-z]{2,}\b)", remainder, maxsplit=1)[0]
        section = AMENDING_SECTION.search(remainder)
        section_text = ""
        if section:
            plural = section["kind"].lower() in ("ss.", "sections")
            section_text = ("ss. " if plural else "s. ") + " ".join(section["label"].split())
        action = match["action"].lower().rstrip(".")
        yield text[:match.start()], {
            "action": ACTIONS.get(action, action),
            "amending_instrument": " ".join(instrument_name.split()),
            "amending_year": int(instrument["year"]),
            "amending_section": section_text,
            "effective_date": effective_date(remainder),
        }


def label_spans(labels):
    """Parse exact labels and ranges without inventing alphanumeric interiors."""
    for part in re.split(r"\s*(?:,\s*(?:\band\b)?|\band\b)\s*", labels.upper(), flags=re.I):
        ends = re.split(r"\s*(?:\bto\b|[-–—−])\s*", part, flags=re.I)
        if 1 <= len(ends) <= 2 and all(re.fullmatch(LABEL, end) for end in ends):
            yield ends[0], ends[-1]


def sub_path(value):
    """Read either the generator's slash paths or parenthesized designators."""
    value = re.sub(r"\b(?:ss|cl|scl|subcl):", "", value.strip(), flags=re.I)
    if re.fullmatch(rf"(?:\s*{SUB_LABEL}\s*/?)+", value):
        return tuple(re.findall(r"\(\s*([A-Za-z0-9]+)\s*\)", value.lower()))
    return tuple(part.strip().lower() for part in value.split("/")) if value else ()


def parse_subject(prefix, anchor_section=""):
    """A subdivision label needs a parent section to identify it corpus-wide."""
    subject = LEADING_BRACKETS.sub("", prefix).rstrip(" \t\r\n,.:—–-]")
    subject = AMENDMENT_AUX.sub("", subject)
    anchor = str(anchor_section).strip().upper()
    if not subject and re.fullmatch(LABEL, anchor):
        return ((anchor, anchor),), ()
    sub_parts = []
    while match := SUBJECT_PART.match(subject):
        sub_parts.extend(sub_path(match["label"]))
        subject = subject[match.end():]
    match = SECTION_SUBJECT.fullmatch(subject)
    if match:
        spans = tuple(label_spans(match["labels"]))
        return spans, sub_path(match["subs"]) + tuple(reversed(sub_parts))
    bare = BARE_SUBJECT.fullmatch(subject)
    if bare and re.fullmatch(LABEL, anchor):
        return ((anchor, anchor),), sub_path(bare["label"]) + tuple(reversed(sub_parts))
    return (), ()


def covers(spans, label):
    return any(
        label in (start, end) or (
            start.isdigit() and end.isdigit() and label.isdigit()
            and int(start) < int(label) < int(end)
        )
        for start, end in spans
    )


def unique_evidence(candidates, role, strength):
    """Repeated copies agree; competing citations at the same tier do not."""
    distinct = {}
    for fields, text in candidates:
        key = tuple(v.casefold() if isinstance(v, str) else v for v in fields.values())
        distinct.setdefault(key, (fields, text))
    if len(distinct) != 1:
        return None
    fields, text = next(iter(distinct.values()))
    return {
        **fields, "origin_role": role, "match_strength": strength, "evidence_text": text[:240],
    }


def inline_evidence(heading, label, subdivision, removal_status):
    for prefix, fields in amendments(heading):
        if fields["action"] not in TARGET_ACTIONS:
            continue
        spans, subs = parse_subject(prefix, label)
        # Prefer an explicit subject. Otherwise the parser's bracket boundary
        # links an editorial clause to the heading, not to a provision it names.
        if spans:
            if not covers(spans, label) or subdivision[:len(subs)] != subs:
                continue
        elif not re.fullmatch(r"[\s\[(*†‡.—–_-]*", prefix):
            if not (removal_status and re.search(r"[\[\]][\s\[(*†‡.—–_-]*$", prefix)):
                continue
        yield fields, heading if len(heading) <= 240 else heading[len(prefix):]


def trace_footnotes(notes, label, subdivision, actions, role):
    for strength in FOOTNOTE_STRENGTHS:
        candidates = (
            (fields, text) for spans, subs, fields, text, level in notes
            if level == strength and fields["action"] in actions
            and covers(spans, label) and subdivision[:len(subs)] == subs
        )
        # A weaker anchor must not resolve competing explicit label matches.
        if candidates := list(candidates):
            return unique_evidence(candidates, role, strength)
    return None


def index_inputs(cache, footnotes, constitution=None):
    statutes = cache["statutes"] if isinstance(cache, dict) else cache
    sections = defaultdict(list)
    for statute in statutes:
        for section in statute["sections"]:
            sections[statute["code"], section["label"].strip().upper()].append(section)
    note_index = defaultdict(list)
    # Include CONST-1973 target-side omission notes so federal->Constitution faults
    # (e.g. Arts. 184, 191A omitted by 27th Amdt 2025; Art. 247 by 25th Amdt 2018)
    # resolve to the constitutional target amendment before falling back to citing edits.
    if constitution and isinstance(constitution, dict):
        code = (constitution.get("instrument") or {}).get("code", "CONST-1973")
        for sec in constitution.get("sections", ()):
            lab = sec["label"].strip().upper()
            sections[code, lab].append({
                "ctx": sec.get("ctx", "body"),
                "label": sec["label"],
                "status": sec.get("status", "inForce"),
                "omitted": sec.get("status", "inForce") != "inForce",
                "heading": sec.get("omission_note") or sec.get("title") or "",
            })
            if sec.get("omission_note"):
                for prefix, fields in amendments(sec["omission_note"]):
                    note_index[code].append(([(lab, lab)], (), fields, sec["omission_note"], "exact_inline_heading"))
            for sub in sec.get("subs", ()):
                if sub.get("note") and sub.get("status") in TARGET_ACTIONS:
                    sp = sub_path(sub["path"])
                    for prefix, fields in amendments(sub["note"]):
                        note_index[code].append(([(lab, lab)], sp, fields, sub["note"], "exact_footnote_label"))
    for wrapper in ("footnotes", "statutes"):
        if wrapper in footnotes and isinstance(footnotes[wrapper], dict):
            footnotes = footnotes[wrapper]
            break
    for code, notes in footnotes.items():
        for note in notes:
            text = note["text"]
            for prefix, fields in amendments(text):
                strength = "exact_footnote_label"
                spans, subs = parse_subject(prefix)
                if not spans and note.get("anchor_section"):
                    strength = "exact_page_superscript_anchor"
                    spans, subs = parse_subject(prefix, note["anchor_section"])
                if spans:
                    note_index[code].append((spans, subs, fields, text, strength))
    return sections, note_index


def section_contexts(matches, target_ctx):
    """Filter candidates to the kernel's exact target context before ranking."""
    if not matches:
        return []
    scoped = [s for s in matches if s.get("ctx", "body") == target_ctx]
    if not scoped:
        return []
    def rank(section):
        return section.get("status") in TARGET_ACTIONS or section.get("omitted", False)

    best = min(map(rank, scoped))
    return [s for s in scoped if rank(s) == best]


def trace_fault(fault, sections, notes):
    source_code, target_code = fault["source_code"], fault["target_code"]
    ctx, _, source_label = fault["site"].partition(":")
    target_ctx = (fault.get("target_ctx") or "").strip()
    if not target_ctx:
        target_ctx = (ctx or "body") if fault.get("ref_kind") == "bare_sub" else "body"
    target = fault["target_section"].strip().upper()
    subdivision = sub_path(fault["target_sub"])
    matches = sections.get((target_code, target), [])
    if not matches and (compound := re.fullmatch(rf"({LABEL})((?:\s*{SUB_LABEL})+)", target)):
        target = compound[1]
        subdivision = subdivision or sub_path(compound[2])
        matches = sections.get((target_code, target), [])
    candidates = section_contexts(matches, target_ctx)
    traces = []
    for section in candidates:
        removed = section.get("status") in TARGET_ACTIONS or section.get("omitted", False)
        traces.append(unique_evidence(
            inline_evidence(section.get("heading", ""), target, subdivision, removed),
            TARGET_ROLE, "exact_inline_heading",
        ))
    if traces and traces[0] and all(trace == traces[0] for trace in traces):
        return traces[0]
    if target_ctx == "body":
        target_evidence = trace_footnotes(
            notes.get(target_code, ()), target, subdivision, TARGET_ACTIONS, TARGET_ROLE,
        )
        if target_evidence:
            return target_evidence
    if ctx == "body" and source_label:
        source_evidence = trace_footnotes(
            notes.get(source_code, ()), source_label.strip().upper(), (), SOURCE_ACTIONS, SOURCE_ROLE,
        )
        if source_evidence:
            return source_evidence
    return UNTRACED


def fault_rows(results_dir):
    missing = [fn for fn in FAULT_FILES if not (results_dir / fn).is_file()]
    if missing:
        raise FileNotFoundError(
            f"{results_dir}: missing required fault CSV(s): {', '.join(missing)}"
        )
    for filename, kind in FAULT_FILES.items():
        path = results_dir / filename
        with path.open(encoding="utf-8-sig", newline="") as handle:
            for row in csv.DictReader(handle):
                yield {
                    "fault_file": filename, "source_code": row["source_code"], "site": row["site"],
                    "target_code": row.get("target_code") or row["source_code"],
                    "target_section": row.get("target_section", row.get("target", "")),
                    "target_sub": row.get("target_sub", ""),
                    "target_ctx": row.get("target_ctx", ""),
                    "ref_kind": row.get("ref_kind", ""),
                    "fault_kind": row.get("fault_kind", kind),
                }


def summarize(rows):
    total = len(rows)
    counts = Counter(row["match_strength"] for row in rows)
    roles = Counter(row["origin_role"] for row in rows)
    traced = total - counts["untraced"]

    def share(count):
        return {"count": count, "percentage": round(100 * count / total, 2) if total else 0.0}

    instruments = Counter(row["amending_instrument"] for row in rows if row["amending_instrument"])
    return {
        "total_faults_examined": total,
        "by_fault_file": {name: sum(row["fault_file"] == name for row in rows) for name in FAULT_FILES},
        "traced": share(traced),
        "untraced": share(counts["untraced"]),
        "by_origin_role": {role: roles[role] for role in (TARGET_ROLE, SOURCE_ROLE, "untraced")},
        "by_match_strength": {strength: counts[strength] for strength in (
            "exact_inline_heading", *FOOTNOTE_STRENGTHS, "untraced"
        )},
        "by_action": dict(sorted(Counter(row["action"] for row in rows).items())),
        "top_amending_instruments": [
            {"amending_instrument": instrument, "count": count}
            for instrument, count in sorted(instruments.items(), key=lambda item: (-item[1], item[0]))[:10]
        ],
    }


def run(footnotes, cache, results_dir, outdir, constitution_json=None):
    constitution = None
    if constitution_json is not None:
        cp = Path(constitution_json)
        if not cp.is_file():
            raise FileNotFoundError(f"Missing constitution sidecar JSON: {cp}")
        constitution = json.loads(cp.read_text(encoding="utf-8"))
    sections, notes = index_inputs(
        json.loads(cache.read_text(encoding="utf-8")),
        json.loads(footnotes.read_text(encoding="utf-8")),
        constitution=constitution,
    )
    rows = [
        fault | trace_fault(fault, sections, notes) for fault in fault_rows(results_dir)
    ]
    outdir.mkdir(parents=True, exist_ok=True)
    with (outdir / "fault-origins.csv").open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, FAULT_FIELDS + PROVENANCE_FIELDS, extrasaction="ignore", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    summary = summarize(rows)
    (outdir / "fault-origins-summary.json").write_text(
        json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    return summary


def self_test():
    import tempfile
    import unittest

    class TraceTests(unittest.TestCase):
        def setUp(self):
            self.fault = {
                "fault_file": "faults-cross-section.csv", "source_code": "SOURCE",
                "site": "body:43A", "target_code": "TARGET", "target_section": "152A",
                "target_sub": "", "fault_kind": "missing_section",
            }

        def trace(self, *, target=(), source=(), headings=(), **updates):
            def notes(records):
                return [
                    {"page": 1, "num": str(i), "text": note}
                    if isinstance(note, str) else note
                    for i, note in enumerate(records, 1)
                ]

            fault = self.fault | updates
            sections, footnotes = index_inputs(
                {"statutes": [{"code": fault["target_code"], "sections": list(headings)}]},
                {"footnotes": {fault["target_code"]: notes(target), "SOURCE": notes(source)}},
            )
            return trace_fault(fault, sections, footnotes)

        def test_citations(self):
            # Examples from the Pakistan Code corpus and its editorial conventions.
            cases = [
                ("Section 152A omitted by the Finance Act, 2021.",
                 "omitted", "Finance Act, 2021", 2021, "", ""),
                ("Omitted by Act No. XLV of 1976, (w.e.f. 12-2-75) ss. 2-3.",
                 "omitted", "Act No. XLV of 1976", 1976, "ss. 2-3", "12-2-75"),
                ("Subs. by the Finance Act, 2006 (III of 2006), s. 18.",
                 "substituted", "Finance Act, 2006 (III of 2006)", 2006, "s. 18", ""),
                ("Ins. by the Prevention of Electronic Crimes (Amendment) Act, 2023"
                 " (Act No. XXXVII of 2023), s. 4.",
                 "inserted", "Prevention of Electronic Crimes (Amendment) Act, 2023"
                 " (Act No. XXXVII of 2023)", 2023, "s. 4", ""),
                ("Rep. by the Offence of Zina (Enforcement of Hudood) Ordinance, 1979"
                 " (VII of 1979), s. 19 (w.e.f. 10-2-1979).",
                 "repealed", "Offence of Zina (Enforcement of Hudood) Ordinance, 1979"
                 " (VII of 1979)", 1979, "s. 19", "10-2-1979"),
                ("Sub-section (3) omitted by Ord. XXVII of 1981, s. 3 and Sch. II.",
                 "omitted", "Ord. XXVII of 1981", 1981, "s. 3", ""),
                ("Clause (b) omitted by the Constitution (Eighteenth Amendment) Act, 2010"
                 " (X of 2010), s. 17.",
                 "omitted", "Constitution (Eighteenth Amendment) Act, 2010 (X of 2010)",
                 2010, "s. 17", ""),
                ("Omitted by the Federal Laws (Revision and Declaration) Ordinance, 1981"
                 " (XXVII of 1981), s.3 and Sch.,II",
                 "omitted", "Federal Laws (Revision and Declaration) Ordinance, 1981"
                 " (XXVII of 1981)", 1981, "s. 3", ""),
                ("Rep. by the Repealing and Amending Act, 1945 (VI of 1945),s. 2 and First Schedule",
                 "repealed", "Repealing and Amending Act, 1945 (VI of 1945)", 1945, "s. 2", ""),
                ("Rep. by the Repealing Act, 1938 (1 of 1938), s.2 and Schedule",
                 "repealed", "Repealing Act, 1938 (1 of 1938)", 1938, "s. 2", ""),
                ("Rep. by the Indian Railways Act (1890) Amendment Act, 1896 (IX of 1896), s. 5",
                 "repealed", "Indian Railways Act (1890) Amendment Act, 1896 (IX of 1896)",
                 1896, "s. 5", ""),
                ("Omitted by the Federal Laws (Revision and Declaration) Ordinance. 1981"
                 " (27 of 1981), s. 3 and Sch",
                 "omitted", "Federal Laws (Revision and Declaration) Ordinance. 1981 (27 of 1981)",
                 1981, "s. 3", ""),
                ("Rep. by Act X of 1855",
                 "repealed", "Act X of 1855", 1855, "", ""),
                ("Rep. by the Sind Laws (Adaptation, Revision, Repeal and Declaration) Ordinance, 1955"
                 " (Sind 5 of 1955), s. 6, Sch",
                 "repealed", "Sind Laws (Adaptation, Revision, Repeal and Declaration) Ordinance, 1955"
                 " (Sind 5 of 1955)", 1955, "s. 6", ""),
                ("Omitted by the, Federal Laws (Revision and Declaration) Ordinance, 1981"
                 " (XXVII of 1981), s. 3 and Sch., II",
                 "omitted", "Federal Laws (Revision and Declaration) Ordinance, 1981"
                 " (XXVII of 1981)", 1981, "s. 3", ""),
                ("Rep. by the Prisoners Act, 1900 (III of 1900), s. 53 and Schedule III",
                 "repealed", "Prisoners Act, 1900 (III of 1900)", 1900, "s. 53", ""),
                ("Omitted by the Weights and Measures (International System) (Amdt.),"
                 " Ordinance, 1978 ( XVI of 1978),s. 9",
                 "omitted", "Weights and Measures (International System) (Amdt.),"
                 " Ordinance, 1978 (XVI of 1978)", 1978, "s. 9", ""),
                ("Ins. by XXXVII of 2023, s. 2.",
                 "inserted", "XXXVII of 2023", 2023, "s. 2", ""),
                ("Rep. by the Offence of Zina (Enforcement of Hudood) Ordinance, 1979"
                 " (VII of 1979), s. 19 (w.e.f the10th day of February, 1979)",
                 "repealed", "Offence of Zina (Enforcement of Hudood) Ordinance, 1979"
                 " (VII of 1979)", 1979, "s. 19", "10-2-1979"),
                ("Repealed by Presidential Ordinance No. XXVII of 1981, section 3.",
                 "repealed", "Presidential Ordinance No. XXVII of 1981", 1981, "s. 3", ""),
                ("Substituted by President’s Order No. 14 of 1985, Article 2 (w.e.f. 2/3/1985).",
                 "substituted", "President’s Order No. 14 of 1985", 1985, "", "2-3-1985"),
                ("Amended by P. O. No. 1 of 1981, s. 2.",
                 "amended", "P. O. No. 1 of 1981", 1981, "s. 2", ""),
                ("Omitted by the Finance Act, 2021. See section 16 for the current text.",
                 "omitted", "Finance Act, 2021", 2021, "", ""),
            ]
            for text, *expected in cases:
                with self.subTest(text=text):
                    amendments_found = list(amendments(text))
                    self.assertEqual(len(amendments_found), 1)
                    self.assertEqual(list(amendments_found[0][1].values()), expected)

        def test_explicit_labels_and_ranges(self):
            cases = [
                ("Section 152A omitted by the Finance Act, 2021.", "152A", ""),
                ("The Section 152A has been omitted by the Finance Act, 2021.", "152A", ""),
                ("Sections 26 to 40 repealed by Act No. XLV of 1976, ss. 2-3.", "34", ""),
                ("ss. 26 to 40 rep. by Act No. XLV of 1976.", "40", ""),
                ("ss.26–40 rep. by Act No. XLV of 1976.", "26", ""),
                ("Sections 26, 34, and 41 omitted by the Finance Act, 2021.", "34", ""),
                ("Sub-section (3) of section 19 omitted by Ord. XXVII of 1981.", "19", "ss:(3)"),
                ("Section 19(3) omitted by Ord. XXVII of 1981.", "19", "3/b"),
                ("Sub-section (3) of section 19 omitted by Ord. XXVII of 1981.", "19(3)", ""),
                ("Clause (b) of sub-section (3) of article 19 omitted by the Constitution"
                 " (Eighteenth Amendment) Act, 2010 (X of 2010), s. 17.", "19", "3/b"),
            ]
            for note, label, sub in cases:
                with self.subTest(note=note, label=label, sub=sub):
                    actual = self.trace(target=[note], target_section=label, target_sub=sub)
                    self.assertEqual(actual["match_strength"], "exact_footnote_label")
                    self.assertEqual(actual["origin_role"], TARGET_ROLE)
                    self.assertEqual(actual["evidence_text"], note)

        def test_inline_repeal_before_target_and_source_notes(self):
            heading = ("Enticing or taking away or detaining with criminal intent a married woman.]"
                       " Rep. by the Offence of Zina (Enforcement of Hudood) Ordinance, 1979"
                       " (VII of 1979), s. 19 (w.e.f the10th day of February, 1979)")
            actual = self.trace(
                headings=[{"label": "498", "ctx": "body", "omitted": True, "heading": heading}],
                target=["Section 498 omitted by the Finance Act, 2021."],
                source=["Section 43A ins. by Act No. XXXVII of 2023, s.10."],
                target_section="498",
            )
            self.assertEqual(actual["match_strength"], "exact_inline_heading")
            self.assertEqual(actual["action"], "repealed")
            self.assertEqual(actual["effective_date"], "10-2-1979")
            self.assertEqual(actual["evidence_text"], heading)
            # An active schedule entry sharing the same label must not shadow an omitted body section.
            body_shadowed = self.trace(
                headings=[
                    {"label": "64", "ctx": "body", "omitted": True, "status": "omitted", "heading": "[Omitted]"},
                    {"label": "64", "ctx": "sch13", "omitted": False, "status": "inForce", "heading": "Schedule item"},
                ],
                target=["Section 64 omitted by the Finance Act, 2015."],
                target_section="64",
            )
            self.assertEqual(body_shadowed["origin_role"], TARGET_ROLE)
            self.assertEqual(body_shadowed["amending_instrument"], "Finance Act, 2015")

        def test_source_inserted_or_substituted(self):
            for note, action in [
                ("Section 43A ins. by Act No. XXXVII of 2023, s.10.", "inserted"),
                ("Section 43A subs. by the Finance Act, 2021, s. 10.", "substituted"),
            ]:
                with self.subTest(note=note):
                    actual = self.trace(source=[note])
                    self.assertEqual(actual["match_strength"], "exact_footnote_label")
                    self.assertEqual(actual["origin_role"], SOURCE_ROLE)
                    self.assertEqual(actual["action"], action)

        def test_verified_superscript_anchor(self):
            peca = {
                "page": 35, "num": "2", "text": "Ins. by Act No. XXXVII of 2023, s.10.",
                "anchor_section": "43A",
            }
            actual = self.trace(source=[peca])
            self.assertEqual(actual["match_strength"], "exact_page_superscript_anchor")
            self.assertEqual(actual["origin_role"], SOURCE_ROLE)
            self.assertEqual(actual["evidence_text"], peca["text"])
            self.assertEqual(self.trace(source=[peca | {"anchor_section": ""}]), UNTRACED)
            self.assertEqual(self.trace(source=[peca | {"anchor_section": "43"}]), UNTRACED)
            self.assertEqual(self.trace(source=[peca | {
                "text": "Section 42 inserted by Act No. XXXVII of 2023, s.10."
            }]), UNTRACED)
            explicit = self.trace(source=[peca, "Section 43A inserted by the Finance Act, 2021."])
            self.assertEqual(explicit["match_strength"], "exact_footnote_label")
            target = {"text": "Sub-section (3) omitted by Act No. XLV of 1976.",
                      "anchor_section": "152A"}
            actual = self.trace(target=[target], target_sub="3")
            self.assertEqual(actual["match_strength"], "exact_page_superscript_anchor")
            self.assertEqual(actual["origin_role"], TARGET_ROLE)
            self.assertEqual(self.trace(target=[target]), UNTRACED)

        def test_untraced_without_exact_evidence(self):
            cases = [
                {"target": ["Section 152 omitted by the Finance Act, 2021."]},
                {"target": ["Section 152AB omitted by the Finance Act, 2021."]},
                {"target": ["Sections 26 to 40 repealed by Act No. XLV of 1976."],
                 "target_section": "41"},
                {"target": ["Sections 26 to 40 repealed by Act No. XLV of 1976."],
                 "target_section": "34A"},
                {"target": ["Sub-section (3) omitted by Ord. XXVII of 1981."], "target_sub": "3"},
                {"target": ["Clause (b) of Section 152A omitted by the Finance Act, 2021."],
                 "target_sub": "3/b"},
                {"target": ["Section 152A omitted by A. See the Finance Act, 2021."]},
                {"target": ["Section 152A omitted by the Finance Act, 2021.",
                            "Section 152A omitted by Act No. XLV of 1976."]},
                {"target": ["Section 152A substituted by the Finance Act, 2021."]},
                {"source": ["Section 43A amended by the Finance Act, 2021."]},
                {"source": ["Sub-section (2) of Section 43A inserted by the Finance Act, 2021."]},
                {"source": ["Ins. by Act No. XXXVII of 2023, s.10."]},
                {"source": ["Section 43A inserted by Act No. XXXVII of 2023, s.10."],
                 "site": "sch1:43A"},
                {"target": ["Section 152A omitted by the Finance Act, 2021."],
                 "target_ctx": "sch1",
                 "headings": [{"label": "152A", "ctx": "sch1", "heading": "An item"}]},
                {"headings": [{"label": "152A", "ctx": "body", "heading":
                               "Section 152B omitted by the Finance Act, 2021."}]},
                {"headings": [{"label": "152A", "ctx": "body", "heading":
                               "Effect of section 152A omitted by the Finance Act, 2021."}]},
            ]
            for case in cases:
                with self.subTest(case=case):
                    self.assertEqual(self.trace(**case), UNTRACED)

        def test_csv_and_summary_with_missing_and_empty_inputs(self):
            with tempfile.TemporaryDirectory(dir="/tmp") as directory:
                root = Path(directory)
                out = root / "out"
                cache = root / "cache.json"
                footnotes = root / "footnotes.json"
                cache.write_text("[]", encoding="utf-8")
                footnotes.write_text(json.dumps({"statutes": {
                    "TARGET": [{"page": 1, "num": "1",
                                "text": "Section 152A omitted by the Finance Act, 2021."}]
                }}), encoding="utf-8")
                (root / "faults-internal.csv").write_text(
                    "source_code,source_title,site,target,raw,context\n"
                    "TARGET,Title,body:4,152A,section 152A,context\n", encoding="utf-8",
                )
                (root / "faults-omitted.csv").write_text(
                    "source_code,source_title,site,target,raw,context\n", encoding="utf-8",
                )
                (root / "faults-subdivisions.csv").write_text("", encoding="utf-8")
                with self.assertRaises(FileNotFoundError):
                    run(footnotes, cache, root, out)
                (root / "faults-cross-section.csv").write_text(
                    "source_code,source_title,site,target_code,target_title,target_section,fault_kind,raw,context,target_sub\n",
                    encoding="utf-8",
                )
                summary = run(footnotes, cache, root, out)
                with (out / "fault-origins.csv").open(newline="", encoding="utf-8") as handle:
                    rows = list(csv.DictReader(handle))
                self.assertEqual(len(rows), 1)
                self.assertEqual(tuple(rows[0]), FAULT_FIELDS + PROVENANCE_FIELDS)
                self.assertEqual(rows[0]["target_code"], "TARGET")
                self.assertEqual(rows[0]["amending_year"], "2021")
                self.assertEqual(summary["total_faults_examined"], 1)
                self.assertEqual(summary["traced"], {"count": 1, "percentage": 100.0})
                self.assertEqual(summary["by_fault_file"]["faults-omitted.csv"], 0)
                self.assertEqual(summary["by_fault_file"]["faults-cross-section.csv"], 0)
                self.assertEqual(summary, json.loads(
                    (out / "fault-origins-summary.json").read_text(encoding="utf-8")
                ))
                self.assertEqual(summarize([])["traced"], {"count": 0, "percentage": 0.0})

    results = unittest.TextTestRunner(verbosity=2).run(
        unittest.defaultTestLoader.loadTestsFromTestCase(TraceTests)
    )
    if not results.wasSuccessful():
        raise SystemExit(1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--footnotes", type=Path, default=Path("src-data/footnotes.json"))
    parser.add_argument("--cache", type=Path, default=Path("src-data/parse-cache.json"))
    parser.add_argument("--constitution-json", type=Path, default=Path("results/constitution-sections.json"))
    parser.add_argument("--results-dir", type=Path, default=Path("results"))
    parser.add_argument("--outdir", type=Path, default=Path("results"))
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        self_test()
    else:
        summary = run(args.footnotes, args.cache, args.results_dir, args.outdir, args.constitution_json)
        traced = summary["traced"]["count"]
        print(f"Traced {traced} of {summary['total_faults_examined']} faults. Reports: {args.outdir}")


if __name__ == "__main__":
    main()
