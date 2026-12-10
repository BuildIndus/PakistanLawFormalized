#!/usr/bin/env python3
"""Classify Pakistan Code external faults without altering the underlying check.

A label describes the evidence available, not whether a reference is legally
effective. In particular, an index miss is not proof of repeal and a historical
instrument may still govern a saved proceeding. The first matching rule wins;
the audit records its identifier and evidence for each fault.
"""

import argparse
from collections import Counter, defaultdict
import csv
import json
import os
import random
import re
import sys
import unicodedata


CLASSES = (
    "constitutionRef", "federalActByName", "repealedOrReplacedFederal",
    "financeOrAppropriationAct", "provincialOrRegionalStatute",
    "subordinateOrGazette", "internationalOrForeign", "notInIndex",
    "unclassified",
)
SAMPLE_SEED = 20260401
FAULT_FIELDS = (
    "source_code", "source_title", "site", "target_text", "target_section",
    "raw", "context",
)
AUDIT_FIELDS = ("ext_class", "rule_id", "detail_note")
SAMPLE_FIELDS = ("sample_id", "verdict", "verdict_note")
CLASSIFIED_FILE = "external-classified.csv"
SUMMARY_FILE = "external-classification-summary.json"
SAMPLE_FILE = "external-sample.csv"
VERDICTS_FILE = "external-sample-verdicts.json"

_DASHES = str.maketrans({
    "\u00ad": "", "\u200b": "", "\ufeff": "", "‐": "-", "‑": "-",
    "‒": "-", "–": "-", "—": "-", "−": "-", "’": "'", "‘": "'",
})
_YEAR = r"(?:17|18|19|20)\d{2}"
_YEAR_END = re.compile(rf"\s+({_YEAR})$")
_PREFIX = re.compile(
    r"^(?:under\s+)?(?:(?:article|section|subsection|sub-section|clause|rule)s?|art\.|s\.)"
    r"\s+\d+[a-z]?(?:\s*\([^()]+\))*\s+of\s+", re.I
)
_LAW_ID = (
    r"(?:(?:act|ordinance|ord\.?|regulation|president'?s\s+order|"
    r"p\.?\s*o\.?|lfo|l\.f\.o\.|cmlao)\s+)?"
    r"(?:no\.?\s*)?(?:[ivxlcdm]+|\d{1,4})\s+of\s+"
)
_ID_SUFFIX = re.compile(
    rf"(?:\s*[,;]?\s*\(\s*{_LAW_ID}(?P<paren>{_YEAR})\s*\)"
    rf"|[,;]\s*{_LAW_ID}(?P<bare>{_YEAR}))$",
    re.I,
)
_CATALOGUE_SUFFIX = re.compile(
    r"(?:\s*\(\s*(?:same as on the official website of FBR dated \d{1,2}[-/]\d{1,2}[-/]\d{4}|"
    r"under review|repeal(?:ed)?\b[^)]*|qso|cpc|crpc)\s*\))+$",
    re.I,
)
_IMPERIAL_REGNAL = re.compile(
    r"\(\s*\d{1,2}\s*&\s*\d{1,2}\s+(?:vic|vict|geo|edw|will|eliz)\.?\s*c\.?\s*\d+",
    re.I,
)


def _surface(s):
    """NFKC plus typographic equivalents, preserving jurisdiction annotations."""
    return unicodedata.normalize("NFKC", s).translate(_DASHES)


def _parts(s):
    s = _PREFIX.sub("", _surface(s).strip().strip("\"'“”‘’").strip())
    s = s.strip(" .;:").strip()
    s = _CATALOGUE_SUFFIX.sub("", s)
    enactment = _ID_SUFFIX.search(s)
    if enactment is not None:
        s = s[:enactment.start()].strip(" ,;:.")
    s = re.sub(r"^the\s+", "", s, flags=re.I)
    s = re.sub(r"(?<=\w)'(?=\w)", "", s.casefold())
    s = " ".join(re.sub(r"[^\w]+|_", " ", s).split())
    return s, enactment


def norm_title(s: str) -> str:
    """Normalize typography, punctuation, leading 'the' and legislative IDs.

    Keep an explicit title year and words inside meaningful parentheses.
    A year that occurred only in a legislative ID is retained separately by
    the matcher, so e.g. an Act's historical edition cannot match its successor.
    """
    return _parts(s)[0]


def _name_key(s, year=0):
    name, enactment = _parts(s)
    end = _YEAR_END.search(name)
    suffix_year = (enactment["paren"] or enactment["bare"]) if enactment else ""
    conflict = end is not None and suffix_year and end[1] != suffix_year
    if name and end is None:
        stated_year = suffix_year or str(year)
        if re.fullmatch(_YEAR, stated_year):
            name = f"{name} {stated_year}"
    return name, bool(conflict)


def _base(name):
    return _YEAR_END.sub("", name)


# Alias families describe names, not existence. A family is activated only
# by the exact named edition (or by index year metadata for that edition).
# Using undated aliases here does not license an explicit contradictory year.
_ALIASES = (
    ("Pakistan Penal Code, 1860", "Pakistan Penal Code", "Penal Code", "P.P.C.", "PPC"),
    ("Code of Criminal Procedure, 1898", "Criminal Procedure Code",
     "Criminal Procedure", "Cr.P.C.", "CrPC"),
    ("Code of Civil Procedure, 1908", "Civil Procedure Code", "C.P.C.", "CPC"),
    ("Qanun-e-Shahadat Order, 1984", "Qanun-e-Shahadat", "Qanun-i-Shahadat",
     "Qanun-e-Shahadat Order (Evidence Act)", "Qanoon-e-Shahadat", "Q.S.O.", "QSO"),
    ("Contract Act, 1872", "Indian Contract Act"),
    ("Income Tax Ordinance, 2001", "Income-tax Ordinance"),
    ("Trade Marks Ordinance, 2001", "Trademark Ordinance", "Trademarks Ordinance"),
)
_EDITIONS = {}
for _family in _ALIASES:
    _canonical, _ = _name_key(_family[0])
    _edition_year = _canonical.rsplit(" ", 1)[1]
    _variants = {_base(norm_title(_alias)) for _alias in _family}
    for _variant in _variants:
        _EDITIONS[f"{_variant} {_edition_year}"] = _variants


def _entry_keys(entry):
    name, conflict = _name_key(entry["title"], entry.get("year", 0))
    if not name or conflict:
        raise ValueError(f"Empty title or conflicting citation years: {entry['title']!r}")
    keys = {name, _base(name)}
    if name in _EDITIONS:
        year = name.rsplit(" ", 1)[1]
        keys.update(_EDITIONS[name])
        keys.update(f"{alias} {year}" for alias in _EDITIONS[name])
    return keys


def build_title_lookup(index_entries) -> dict[str, list[str]]:
    """Map normalized titles and safe short aliases to sorted unique codes."""
    lookup = defaultdict(set)
    for entry in index_entries:
        # Skip misattached PDFs and 0-section repeal notices so they do not shadow real repeals.
        if entry.get("extraction_status") in ("upstream_wrong_pdf", "scanned_or_empty"):
            continue
        code = entry["code"]
        if not isinstance(code, str) or not code.strip():
            raise ValueError(f"Expected a nonempty statute code: {code!r}")
        for key in _entry_keys(entry):
            lookup[key].add(code)
    return {k: sorted(lookup[k]) for k in sorted(lookup)}


# Former instrument -> (successor(s), direct repeal/transition evidence).
# Do not infer repeal from age or merely from absence in the active index.
# Some repeal clauses expressly save provisions or proceedings: see the
# individual notes. A supplied active index always takes precedence.
_ELECTIONS = ("Elections Act, 2017 (Act XXXIII of 2017)", "s. 241")
_INDUSTRIAL_RELATIONS = "Industrial Relations Act, 2012 (Act X of 2012; ICT and trans-provincial)"
_CUSTOMS = (
    "Customs Act, 1969 (Act IV of 1969)",
    "former s. 220 and repeal schedule; savings in s. 221",
)
_FINANCIAL_RECOVERY = "Financial Institutions (Recovery of Finances) Ordinance, 2001 (Ordinance XLVI of 2001)"
REPEALED_OR_REPLACED_FEDERAL = {
    "Evidence Act, 1872": (
        "Qanun-e-Shahadat Order, 1984 (P.O. No. X of 1984)", "Art. 166"),
    "Companies Act, 1913": (
        "Companies Act, 2017 (Act XIX of 2017)",
        "Companies Ordinance, 1984 s. 508 and Seventh Schedule repealed the 1913 Act; "
        "the 1984 Ordinance was then superseded by s. 509 of the 2017 Act"),
    "Companies Ordinance, 1984": (
        "Companies Act, 2017 (Act XIX of 2017)",
        "s. 509; saves Part VIIIA (ss. 282A–282N) and connected provisions for NBFCs"),
    "Income-tax Act, 1922": (
        "Income Tax Ordinance, 2001 (Ordinance XLIX of 2001)",
        "s. 166 of the Income Tax Ordinance, 1979 repealed the 1922 Act; "
        "s. 238 of the 2001 Ordinance repealed the 1979 Ordinance"),
    "Income Tax Ordinance, 1979": (
        "Income Tax Ordinance, 2001 (Ordinance XLIX of 2001)", "ss. 238–239 (repeal and savings)"),
    "Central Excises Act, 1944": (
        "Federal Excise Act, 2005", "s. 48; subject to its territorial transitional provision"),
    "Sales Tax Act, 1951": (
        "Sales Tax Act, 1990 (Act III of 1951 as amended by Act VII of 1990)",
        "Finance Act, 1990 (Act VII of 1990) substituted the former text, not a formal repeal"),
    "Sea Customs Act, 1878": _CUSTOMS,
    "Land Customs Act, 1924": _CUSTOMS,
    "Representation of the People Act, 1976": _ELECTIONS,
    "Electoral Rolls Act, 1974": _ELECTIONS,
    # Section 241(b) also repeals the Delimitation of Constituencies Act, 1974,
    # but the sampled active Pakistan Code catalogue contains that title.
    # Keep it out of this fallback rather than overriding the catalogue.
    "Political Parties Order, 2002": _ELECTIONS,
    "Senate (Election) Act, 1975": _ELECTIONS,
    "Election Commission Order, 2002": _ELECTIONS,
    "Conduct of General Elections Order, 2002": (
        "Elections Act, 2017 (Act XXXIII of 2017)",
        "s. 241 (repealed except specified saved Articles)",
    ),
    "Allocation of Symbols Order, 2002": _ELECTIONS,
    "Banking Companies (Recovery of Loans, Advances, Credits and Finances) Act, 1997": (
        _FINANCIAL_RECOVERY, "s. 29"),
    "Banking Tribunals Ordinance, 1984": (
        _FINANCIAL_RECOVERY, "repealed and re-enacted by the Banking Companies "
        "(Recovery of Loans, Advances, Credits and Finances) Act, 1997 (Act XV of 1997), "
        "which was then repealed by s. 29 of the 2001 Ordinance"),
    "Insurance Act, 1938": ("Insurance Ordinance, 2000 (Ordinance XXXIX of 2000)", "repeal provision"),
    "Patents and Designs Act, 1911": (
        "Patents Ordinance, 2000 (Ordinance LXI of 2000) and "
        "Registered Designs Ordinance, 2000 (Ordinance XLV of 2000)",
        "Patents Ordinance s. 106; Registered Designs Ordinance s. 36 specifically repeals design provisions"),
    "Trade Marks Act, 1940": ("Trade Marks Ordinance, 2001 (Ordinance XIX of 2001)", "s. 134"),
    "Industrial Relations Act, 2008": (
        _INDUSTRIAL_RELATIONS, "sunset under the 2008 Act s. 87(3); federal savings in the 2012 Act s. 88"),
    "Monopolies and Restrictive Trade Practices (Control and Prevention) Ordinance, 1970": (
        "Competition Act, 2010 (Act XIX of 2010)", "s. 61(a)"),
    "Securities and Exchange Ordinance, 1969": (
        "Securities Act, 2015 and Futures Market Act, 2016 (Act XIV of 2016)",
        "Securities Act, 2015 s. 178 and Schedule partially repealed it; "
        "Futures Market Act, 2016 s. 124 repealed the Ordinance subject to savings"),
    "Capital Issues (Continuance of Control) Act, 1947": (
        "no like-for-like successor", "repealed by the Finance Act, 1995"),
    "Ehtesab Act, 1997": ("National Accountability Ordinance, 1999", "s. 35"),
    "Suppression of Terrorist Activities (Special Courts) Act, 1975": (
        "Anti-Terrorism Act, 1997", "s. 39-B (repeal and savings)"),
    "Merchant Shipping Act, 1923": (
        "Pakistan Merchant Shipping Ordinance, 2001", "s. 610 and Part I of the Schedule"),
    "Arbitration (Protocol and Convention) Act, 1937": (
        "Recognition and Enforcement (Arbitration Agreements and Foreign Arbitral Awards) Act, 2011",
        "s. 10 (repeal and saving for specified older awards)"),
    "Opium Act, 1857": ("Control of Narcotic Substances Act, 1997", "s. 78(1)"),
    "Opium Act, 1878": ("Control of Narcotic Substances Act, 1997", "s. 78(1)"),
    "Dangerous Drugs Act, 1930": ("Control of Narcotic Substances Act, 1997", "s. 78(1)"),
}
_FORMER_VARIANTS = {
    "Central Excises and Salt Act, 1944": "Central Excises Act, 1944",
    "Central Excise and Salt Act, 1944": "Central Excises Act, 1944",
    "Central Excise Act, 1944": "Central Excises Act, 1944",
    "Indian Evidence Act, 1872": "Evidence Act, 1872",
    "Indian Companies Act, 1913": "Companies Act, 1913",
    "Representation of People Act, 1976": "Representation of the People Act, 1976",
    "Trademark Act, 1940": "Trade Marks Act, 1940",
}
_FORMER_KEYS = defaultdict(set)
for _label, _target in (
    *((name, name) for name in REPEALED_OR_REPLACED_FEDERAL),
    *_FORMER_VARIANTS.items(),
):
    _key, _ = _name_key(_label)
    _FORMER_KEYS[_key].add(_target)
    _FORMER_KEYS[_base(_key)].add(_target)


_CONSTITUTION = re.compile(
    r"(?:constitution(?: of (?:the )?(?:islamic republic of )?pakistan)?"
    r"(?: of)?(?: (?:1956|1962|1973))?|(?:1956|1962|1973) constitution"
    r"(?: of (?:the )?(?:islamic republic of )?pakistan)?|"
    r"(?:(?:pakistan|1972) )?interim constitution(?: of pakistan)?(?: of)?(?: 1972)?|"
    r"government of india act(?: 1935)?|indian independence act(?: 1947)?|"
    r"legal framework order(?: (?:1970|2002))?|l ?f ?o(?: (?:1970|2002))?|"
    r"provisional constitution(?:al)? orders?(?: (?:1981|1999|2007))?|p ?c ?o(?: (?:1981|1999|2007))?|"
    r"objectives resolution(?: 1949)?)"
)
_FISCAL = re.compile(
    r"(?:finance(?: (?:supplementary|supplemental|second(?: supplementary)?|amendment"
    r"|no (?:[ivxlcdm]+|\d{1,3})))?"
    r"|(?:supplementary )?appropriation)(?: act| ordinance)"
    r"(?: (?:no )?(?:[ivxlcdm]+|\d{1,3}))?"
    rf"(?: (?:of )?{_YEAR}(?: (?:{_YEAR}|\d{{2}}))?)?"
)
_PROVINCE = (
    r"(?:west pakistan|east pakistan|punjab|sindh|sind|"
    r"khyber pakhtunkhwa|khyber pakhtoonkhwa|kpk|kp|"
    r"(?:north west|northwest) frontier province|n ?w ?f ?p|balochistan|baluchistan|"
    r"bahawalpur|khairpur|kalat|azad(?: jammu(?: and)?(?: kashmir)?| kashmir)|a ?j ?k|"
    r"gilgit baltistan|northern areas|(?:federally|provincially) administered tribal areas|"
    r"f ?a ?t ?a|p ?a ?t ?a)"
)
_INSTRUMENT = r"(?:act|ordinance|code|regulation|order|rules|bye laws|by laws|notification|scheme|gazette)"
_PROVINCE_START = re.compile(rf"^(?:(?:former|province of) )?{_PROVINCE}\b.*\b{_INSTRUMENT}\b")
_PROVINCE_END = re.compile(rf"\b{_INSTRUMENT}\b.*\b(?:of|for) (?:the )?(?:province of )?{_PROVINCE}$")
_PROVINCE_QUOTED = re.compile(
    rf"[\[(]\s*(?:the )?(?:province of )?{_PROVINCE}(?: (?:act|ordinance))?\s*[\])]"
)
_PROVINCE_CONTEXT = re.compile(
    rf"^(?:an? |the )?(?:act|ordinance|law|regulation) of (?:the )?"
    rf"(?:province of |provincial assembly of )?{_PROVINCE}\b"
)
_PRIMARY_END = re.compile(r"\b(act|ordinance|order|regulation)(?: (?:no )?[ivxlcdm]+)?$")
_FOREIGN_TITLE = re.compile(
    r"^(?:british (?!statutes\s+application to pakistan\s+repeal).+ (?:act|order|ordinance)|statute of westminster|uk bribery act|"
    r"united states code|code of federal regulations|us code|federal register|"
    r"(?:indian )?(?:constitution of india|constitution of the united states)|"
    r"(?:u ?k|united kingdom|united states|u ?s ?a|parliament of india|imperial parliament) .+)\b"
)
_FOREIGN_JURISDICTION = re.compile(
    r"[\[(]\s*(?:u\.?\s*k\.?|u\.?\s*s\.?\s*a?\.?|united kingdom|"
    r"great britain|united states(?: of america)?|india|bangladesh)\s*[\])]"
)
_FOREIGN_END = re.compile(
    r"\b(?:of|in) (?:the )?(?:united kingdom|great britain|united states(?: of america)?|"
    r"parliament of india|bangladesh)$"
)
_TREATY = re.compile(
    r"\b(?:(?<!\bmuslim league )conventions?(?!\s+muslim league)|treaty|treaties|protocol|covenant|bretton woods|"
    r"(?:united nations|un) charter|charter of the united nations|"
    r"(?:imf|wto|icao|imo|wipo|international monetary fund|world bank)"
    r" (?:agreement|articles|rules|regulations)|"
    r"(?:articles of|general) agreement (?:of|on)|"
    r"(?:bilateral|multilateral|free trade|double taxation|international) agreement)\b"
)
_SUBORDINATE = re.compile(
    r"^(?:s ?r ?o(?:\b|(?=\d))|gazette of pakistan\b|pakistan gazette\b|"
    r"(?:government )?notification\b|order no\b)|"
    r"\b(?:standing orders?|bye laws?|by laws?|codes? of conduct)\b|"
    r"\b(?:rules|regulations?|schemes?|orders?|notifications?|tariffs?)$"
)
_GENERIC = re.compile(
    r"(?:(?:this|that|said|a|an|relevant|appropriate|foregoing|any|pakistan|federal) )?"
    r"(?:act|ordinance|regulation|code|rules?|orders?)(?: (?:no )?[ivxlcdm\d]+(?: of)?)?"
)


def _decision(cls, rule, note):
    return {"cls": cls, "rule": rule, "note": note}


def classify_one(target_text, context, federal_titles, repealed_titles, raw="") -> dict:
    """Classify citation text with context used only as tightly linked evidence.

    ``federal_titles`` is the output of :func:`build_title_lookup`;
    ``repealed_titles`` is a mapping from normalized title to provenance or a
    set of normalized titles. ``raw`` optionally carries the full citation span
    including any legislative ID suffix (e.g. ``(P.O. 10 of 1984)``).
    """
    target_text = target_text or ""
    raw_text = raw or ""
    # Reattach trailing legislative ID from raw when target_text omits it
    effective = target_text
    if raw_text and not _ID_SUFFIX.search(_surface(target_text).strip()):
        m_id = _ID_SUFFIX.search(_surface(raw_text).strip())
        if m_id:
            effective = target_text.rstrip() + " " + m_id.group(0).strip()
    name, conflicting_year = _name_key(effective)
    base = _base(name)
    if not name:
        return _decision("unclassified", "no-citation-text", "No usable citation text.")
    if conflicting_year:
        return _decision("unclassified", "conflicting-citation-years",
                         "Title year and legislative ID year disagree.")
    const_name = re.sub(r"^part\s+[ivxlcdm]+\s+of\s+(?:the\s+)?", "", name)
    if _CONSTITUTION.fullmatch(const_name):
        return _decision("constitutionRef", "constitutional-title",
                         "Named constitutional or constitutional-transition instrument.")

    # An exact index title always has priority over the repealed catalogue or
    # the curated table, even if this leaves an ambiguous active citation.
    if name in federal_titles:
        codes = federal_titles[name]
        if isinstance(codes, str):
            codes = [codes]
        if len(codes) != 1:
            return _decision("unclassified", "ambiguous-active-title",
                             "Multiple active index codes: " + ", ".join(sorted(codes)) + ".")
        return _decision("federalActByName", "active-title-or-alias",
                         f"Active federal index code: {codes[0]}.")

    curated = _FORMER_KEYS.get(name, ())
    if len(curated) == 1:
        title = next(iter(curated))
        # Also guard lexical historical variants against the same edition
        # being present in the current index under its canonical title.
        active_key, _ = _name_key(title)
        if active_key in federal_titles:
            return classify_one(title, context, federal_titles, repealed_titles)
    else:
        title = None
    if title:
        successor, basis = REPEALED_OR_REPLACED_FEDERAL[title]
        return _decision("repealedOrReplacedFederal", "verified-repeal",
                         f"{title} → {successor}; basis: {basis}.")
    if name in repealed_titles:
        source = repealed_titles.get(name) if isinstance(repealed_titles, dict) else None
        return _decision("repealedOrReplacedFederal", "repealed-index-title",
                         source if isinstance(source, str) else
                         "Matches the Pakistan Code repealed laws index.")
    if _FISCAL.fullmatch(name):
        return _decision("financeOrAppropriationAct", "sessional-fiscal-title",
                         "Finance or appropriation instrument in sessional title form.")

    surface = _surface(effective).casefold()
    raw_surface = _surface(raw_text or target_text).casefold()
    if (re.search(rf"\b{_INSTRUMENT}\b", base)
            and (_PROVINCE_START.match(base) or _PROVINCE_END.search(base)
                 or _PROVINCE_QUOTED.search(" ".join(re.sub(r"[^a-z0-9()[\]]+", " ", surface).split())))):
        return _decision("provincialOrRegionalStatute", "regional-title-marker",
                         "Provincial, regional or historical One Unit jurisdiction in the citation.")
    if _PRIMARY_END.search(base) and not _GENERIC.fullmatch(base) and context:
        # Context must describe the target immediately following its literal
        # occurrence, e.g. “the Local Government Act, an Act of Punjab”.
        probe = _surface(target_text).casefold()
        for tail in _surface(context).casefold().split(probe)[1:]:
            tail = tail.lstrip()
            if tail.startswith((",", "(")) and _PROVINCE_CONTEXT.match(norm_title(tail)):
                return _decision("provincialOrRegionalStatute", "regional-citation-appositive",
                                 "An appositive attached to this citation names its local legislature.")

    primary = _PRIMARY_END.search(base)
    year_match = _YEAR_END.search(name)
    year = int(year_match[1]) if year_match else 0
    if (_FOREIGN_TITLE.search(base) or _FOREIGN_JURISDICTION.search(surface)
            or _FOREIGN_END.search(base)
            or _IMPERIAL_REGNAL.search(raw_surface)
            or name == "merchant shipping act 1894"
            or (primary and re.match(r"^(?:india|indian|bangladesh) ", base) and year > 1947)):
        return _decision("internationalOrForeign", "foreign-jurisdiction",
                         "Citation explicitly names a foreign jurisdiction or source.")
    if _TREATY.search(name) and "muslim league" not in name and not (primary and primary[1] in {"act", "ordinance"}):
        return _decision("internationalOrForeign", "treaty-or-international-title",
                         "Treaty or international instrument, not a domestic implementation Act.")

    if _GENERIC.fullmatch(base):
        return _decision("unclassified", "generic-instrument",
                         "The words do not identify a named instrument.")
    # A legislative ID (e.g. P.O. X of 1984) distinguishes a candidate
    # primary order/regulation from a bare subordinate name. Standing orders
    # and SROs remain subordinate even if a date/number is present.
    _, enactment = _parts(effective)
    primary_order = (primary and primary[1] in {"order", "regulation"}
                     and (enactment or base.startswith(("presidential ", "presidents ")))
                     and not re.search(r"\bstanding orders?$", base))
    primary_act = primary and primary[1] in {"act", "ordinance"}
    if _SUBORDINATE.search(base) and not (primary_act or primary_order):
        return _decision("subordinateOrGazette", "subordinate-title-or-gazette",
                         "Rules, notification, Gazette, S.R.O. or subordinate instrument form.")
    if primary and year:
        return _decision("notInIndex", "dated-named-enactment",
                         "Named enactment with year, absent from the supplied title indexes; status unproved.")
    return _decision("unclassified", "no-conclusive-rule",
                     "No unambiguous title, jurisdiction or instrument form matched.")


def _read_json(path):
    with open(path, encoding="utf-8-sig") as f:
        return json.load(f)


def _write_json(path, contents):
    with open(path, "w", encoding="utf-8") as f:
        json.dump(contents, f, indent=2, ensure_ascii=False)
        f.write("\n")


def _read_csv(path, required_fields):
    with open(path, newline="", encoding="utf-8-sig") as f:
        reader = csv.DictReader(f)
        fields = reader.fieldnames or []
        if len(set(fields)) != len(fields) or not set(required_fields) <= set(fields):
            raise ValueError(f"{path}: expected unique headers including {required_fields!r}")
        rows = list(reader)
        for i, row in enumerate(rows, 2):
            if None in row or None in row.values():
                raise ValueError(f"{path}: row {i} has the wrong column count")
        return fields, rows


def _write_csv(path, fields, rows):
    with open(path, "w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=fields, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def _build_repealed_lookup(entries):
    lookup = defaultdict(set)
    for entry in entries:
        url = entry.get("detail_url")
        note = f"Pakistan Code repealed laws index: {entry['title']}"
        note += f" ({url})." if url else "."
        for name in _entry_keys(entry):
            lookup[name].add(note)
    # Do not infer that an undated citation identifies one of several
    # differently dated repealed titles of the same name.
    return {key: next(iter(notes)) for key, notes in lookup.items() if len(notes) == 1}


def _repealed_index(path, allow_missing=False):
    if not path or not os.path.exists(path):
        if path and not allow_missing:
            raise FileNotFoundError(
                f"Repealed index not found: {path} (pass --allow-missing-repealed to classify with curated evidence only)"
            )
        if path:
            print(f"Repealed index not found: {path}; using curated evidence only.", file=sys.stderr)
        return {}, {"file": path, "available": False, "entries": 0}
    entries = _read_json(path)
    if isinstance(entries, dict):
        entries = entries.get("statutes", entries.get("entries"))
    if not isinstance(entries, list):
        raise ValueError(f"{path}: expected a list or a statutes/entries list")
    return _build_repealed_lookup(entries), {
        "file": path, "available": True, "entries": len(entries),
    }


def _identity(row):
    return tuple(row[field] for field in FAULT_FIELDS)


def _assert_faults_match_cache(rows, statutes):
    expected = []
    seen = set()
    for statute in statutes:
        if statute["code"] in seen:
            raise ValueError(f"Duplicate active statute code: {statute['code']!r}")
        seen.add(statute["code"])
        for ref in statute["externalRefs"]:
            resolved = ref["resolved"]
            if not isinstance(resolved, bool):
                raise ValueError(f"Invalid resolved flag in {statute['code']} at {ref['site']!r}")
            if not resolved:
                expected.append((statute["code"], statute["title"], *(
                    str(ref[col]) if ref[col] is not None else "" for col in FAULT_FIELDS[2:]
                )))
    if len(expected) != len(rows):
        raise ValueError(
            f"Fault count differs from cache: CSV has {len(rows)} rows; "
            f"cache has {len(expected)} unresolved external references."
        )
    for i, (row, identity) in enumerate(zip(rows, expected), 1):
        if _identity(row) != identity:
            differing = [name for name, value, wanted in zip(FAULT_FIELDS, _identity(row), identity)
                          if value != wanted]
            raise ValueError(f"Fault row {i} differs from cache (fields: {', '.join(differing)}).")


def _counts(rows, key, include=()):
    counts = Counter(row[key] for row in rows)
    if include:
        return {name: counts[name] for name in include}
    return dict(sorted(counts.items(), key=lambda item: (-item[1], item[0])))


def _draw_sample(rows):
    rng = random.Random(SAMPLE_SEED)
    strata = defaultdict(list)
    for row in rows:
        strata[row["ext_class"]].append(row)
    chosen = []
    for cls in CLASSES:
        group = strata.get(cls, [])
        if group:
            size = min(len(group), max(12, round(160 * len(group) / len(rows))))
            chosen.extend(rng.sample(group, size))
    return [
        {"sample_id": f"PK-EXT-{i:04d}", **row, "verdict": "", "verdict_note": ""}
        for i, row in enumerate(chosen, 1)
    ]


def _refresh_sample(old, rows):
    current = {_identity(r): r for r in rows}
    result = []
    for previous in old:
        sample_id = previous["sample_id"]
        row = current.get(_identity(previous))
        if row is None:
            raise ValueError(f"Audited row {sample_id} no longer exists; keep the old audit "
                             "and classify into a new output directory.")
        if row["ext_class"] != previous["ext_class"]:
            raise ValueError(f"Audited row {sample_id} changed classification; keep the old audit "
                             "and classify into a new output directory.")
        result.append({"sample_id": sample_id, **row, "verdict": "", "verdict_note": ""})
    return result


def _merge_verdicts(rows, verdicts, filename=VERDICTS_FILE):
    """Merge by sample ID; never silently ignore or reassign a hand verdict."""
    if isinstance(verdicts, dict) and ("judged" in verdicts or "verdicts" in verdicts):
        verdicts = verdicts.get("judged", verdicts.get("verdicts"))
    if isinstance(verdicts, dict):
        verdicts = [
            {"sample_id": key, **value} if isinstance(value, dict)
            else {"sample_id": key, "verdict": value} for key, value in verdicts.items()
        ]
    if not isinstance(verdicts, list):
        raise ValueError(f"{filename}: expected a verdict list or a mapping keyed by sample ID")
    by_id = {row["sample_id"]: row for row in rows}
    if "" in by_id or len(by_id) != len(rows):
        raise ValueError("Sample IDs must be nonempty and unique")
    merged = {}
    for verdict in verdicts:
        sample_id = verdict["sample_id"]
        if sample_id in merged or sample_id not in by_id:
            raise ValueError(f"{filename}: duplicate or unknown sample ID {sample_id!r}")
        expected_class = verdict.get("ext_class", by_id[sample_id]["ext_class"])
        if expected_class != by_id[sample_id]["ext_class"]:
            raise ValueError(f"{filename}: verdict for {sample_id} refers to a different class")
        for id_field in ("source_code", "site", "target_text"):
            if id_field in verdict and verdict[id_field] != by_id[sample_id][id_field]:
                raise ValueError(f"{filename}: verdict for {sample_id} mismatches {id_field}")
        label = verdict["verdict"]
        if label not in ("right", "wrong", "uncertain"):
            raise ValueError(f"{filename}: unsupported verdict {label!r} for {sample_id}")
        note = verdict.get("note", verdict.get("verdict_note", ""))
        if not isinstance(note, str):
            raise ValueError(f"{filename}: verdict note must be text for {sample_id}")
        merged[sample_id] = (label, note)

    per_class = defaultdict(Counter)
    totals = Counter()
    for row in rows:
        row["verdict"], row["verdict_note"] = merged.get(row["sample_id"], ("", ""))
        if row["verdict"]:
            totals[row["verdict"]] += 1
            per_class[row["ext_class"]][row["verdict"]] += 1

    def stats(counts):
        n = counts["right"] + counts["wrong"]
        return {
            "judged": sum(counts.values()),
            "right": counts["right"], "wrong": counts["wrong"],
            "uncertain": counts["uncertain"],
            "accuracy": counts["right"] / n if n else None,
        }

    return {
        "verdicts_file": filename, **stats(totals),
        "per_class": {cls: stats(per_class[cls]) for cls in CLASSES if cls in per_class},
        "accuracy_note": "Unweighted within the stratified sample; excludes uncertain verdicts.",
    }


def _classify_command(args):
    cache = _read_json(args.cache)
    statutes = cache["statutes"]
    active = build_title_lookup(statutes)
    repealed, repealed_info = _repealed_index(args.repealed, allow_missing=getattr(args, "allow_missing_repealed", False))
    fields, rows = _read_csv(args.faults, FAULT_FIELDS)
    reserved = set(AUDIT_FIELDS + SAMPLE_FIELDS) & set(fields)
    if reserved:
        raise ValueError(f"Fault CSV uses reserved field(s): {', '.join(sorted(reserved))}")
    _assert_faults_match_cache(rows, statutes)

    for row in rows:
        outcome = classify_one(row["target_text"], row["context"], active, repealed, raw=row.get("raw", ""))
        row.update(zip(AUDIT_FIELDS, (outcome["cls"], outcome["rule"], outcome["note"])))

    sample_path = os.path.join(args.outdir, SAMPLE_FILE)
    verdicts_path = os.path.join(args.outdir, VERDICTS_FILE)
    has_verdicts = os.path.exists(verdicts_path)
    if has_verdicts:
        _, old_sample = _read_csv(sample_path, (*FAULT_FIELDS, "sample_id", "ext_class"))
        sample = _refresh_sample(old_sample, rows)
    else:
        sample = _draw_sample(rows)

    classes = _counts(rows, "ext_class", CLASSES)
    summary = {
        "unit": "Pakistan Code external fault classification (executable check, not a proof)",
        "fault_rows_reconciled": True,
        "fault_rows_total": len(rows),
        "active_statutes": len(statutes),
        "by_class": classes,
        "by_rule": _counts(rows, "rule_id"),
        "unclassified_remainder": {"before": len(rows), "after": classes["unclassified"]},
        "unclassified_top_texts": Counter(
            r["target_text"] for r in rows if r["ext_class"] == "unclassified"
        ).most_common(20),
        "repealed_index": repealed_info,
        "curated_repeal_entries": len(REPEALED_OR_REPLACED_FEDERAL),
        "curated_active_title_conflicts": sorted(
            {
                title for label, title in (
                    *((t, t) for t in REPEALED_OR_REPLACED_FEDERAL),
                    *_FORMER_VARIANTS.items(),
                )
                if _name_key(label)[0] in active
            }
        ),
        "sample": {
            "seed": SAMPLE_SEED, "file": SAMPLE_FILE, "size": len(sample),
            "by_class": _counts(sample, "ext_class", CLASSES),
            "frozen": has_verdicts,
            "design": "By class, including unclassified; target 160 proportional with a minimum "
                      "of 12 per nonempty stratum or a census if the stratum is smaller.",
        },
    }
    if has_verdicts:
        summary["sample"].update(_merge_verdicts(sample, _read_json(verdicts_path)))
    os.makedirs(args.outdir, exist_ok=True)
    _write_csv(os.path.join(args.outdir, CLASSIFIED_FILE), [*fields, *AUDIT_FIELDS], rows)
    _write_csv(sample_path, ["sample_id", *fields, *AUDIT_FIELDS, "verdict", "verdict_note"], sample)
    _write_json(os.path.join(args.outdir, SUMMARY_FILE), summary)
    print(f"Classified {len(rows)} cache-aligned faults; {classes['unclassified']} unclassified; "
          f"{len(sample)} in the audit sample.")


def _judge_command(args):
    sample_path = os.path.join(args.outdir, SAMPLE_FILE)
    summary_path = os.path.join(args.outdir, SUMMARY_FILE)
    sample_fields, sample = _read_csv(sample_path, ("sample_id", "ext_class", *FAULT_FIELDS))
    summary = _read_json(summary_path)
    if (summary["sample"]["size"] != len(sample)
            or summary["sample"]["by_class"] != _counts(sample, "ext_class", CLASSES)):
        raise ValueError("Audit sample and summary disagree; rerun classify before judging.")
    stats = _merge_verdicts(sample, _read_json(os.path.join(args.outdir, VERDICTS_FILE)))
    summary["sample"].update(stats)
    summary["sample"]["frozen"] = True
    fields = sample_fields + [f for f in ("verdict", "verdict_note") if f not in sample_fields]
    _write_csv(sample_path, fields, sample)
    _write_json(summary_path, summary)
    print(f"Merged {stats['judged']} hand verdicts into the audit sample and summary.")


def _self_test():
    constitutional, active, former, fiscal, regional, subordinate, foreign, missing, unknown = CLASSES
    titles = build_title_lookup([
        {"title": "The Pakistan Penal Code (Act XLV of 1860)", "year": 1860, "code": "ACT-XLV-1860"},
        {"title": "Code of Criminal Procedure", "year": 1898, "code": "ACT-V-1898"},
        {"title": "Code of Civil Procedure, 1908", "code": "ACT-V-1908"},
        {"title": "Qanun-e-Shahadat, 1984", "code": "PO-X-1984"},
        {"title": "Contract Act, 1872", "code": "ACT-IX-1872"},
        {"title": "Companies Act, 2017", "code": "ACT-XIX-2017"},
        {"title": "Income Tax Ordinance, 2001", "code": "ORD-XLIX-2001"},
        {"title": "Prohibition (Enforcement of Hadd) Order, 1979", "code": "PO-IV-1979"},
        {"title": "Electronic Transactions Ordinance, 2002", "code": "ORD-LI-2002"},
        {"title": "National Research Council Act, 2000", "code": "ACT-I-2000"},
        {"title": "National Research Council Act, 2010", "code": "ACT-I-2010"},
    ])
    official = _build_repealed_lookup([
        {"title": "Old Procurement Act", "year": 1988, "detail_url": "https://pakistancode.gov.pk/"},
        {"title": "Electronic Transactions Ordinance, 2002"},
    ])
    cases = [
        ("The Constitution of the Islamic Republic of Pakistan", constitutional),
        ("Article 8 of the Constitution of 1973", constitutional),
        ("1973 Constitution", constitutional),
        ("Interim Constitution, 1972", constitutional),
        ("Constitution of 1962", constitutional),
        ("Constitution of Pakistan, 1956", constitutional),
        ("The Government of India Act, 1935", constitutional),
        ("Indian Independence Act, 1947", constitutional),
        ("Legal Framework Order, 1970", constitutional),
        ("L.F.O., 2002", constitutional),
        ("Provisional Constitutional Order, 1999", constitutional),
        ("Objectives Resolution, 1949", constitutional),
        ("Constitution (Twenty-fifth Amendment) Act, 2018", missing),
        ("The Penal Code", active),
        ("P.P.C.", active),
        ("Pakistan Penal Code (Act XLV of 1860)", active),
        ("Cr.P.C.", active),
        ("Code of Criminal Procedure (V of 1898)", active),
        ("C.P.C.", active),
        ("Civil Procedure Code (Act V of 1908)", active),
        ("Qanun‑e‑Shahadat, 1984", active),
        ("The Qanun-e-Shahadat Order (P.O. No. X of 1984)", active),
        ("Contract Act", active),
        ("Indian Contract Act, 1872", active),
        ("Companies Act", active),
        ("Income-tax Ordinance (XLIX of 2001)", active),
        ("Prohibition (Enforcement of Hadd) Order, 1979", active),
        ("Electronic Transactions Ordinance, 2002", active),
        ("Evidence Act, 1872 (Act I of 1872)", former),
        ("Companies Act (VII of 1913)", former),
        ("Companies Ordinance, 1984", former),
        ("Income-tax Act, 1922", former),
        ("Income Tax Ordinance, 1979", former),
        ("Central Excises and Salt Act, 1944", former),
        ("Sea Customs Act, 1878", former),
        ("Political Parties Order, 2002", former),
        ("Senate (Election) Act, 1975", former),
        ("Dangerous Drugs Act, 1930", former),
        ("Opium Act, 1878", former),
        ("Arbitration (Protocol and Convention) Act, 1937", former),
        ("Old Procurement Act, 1988", former),
        ("Old Procurement Act, 1990", missing),
        ("Finance Act, 2023", fiscal),
        ("Finance Ordinance, 2001", fiscal),
        ("Finance (Supplementary) Act, 2022", fiscal),
        ("Appropriation Act No. 2 of 2023", fiscal),
        ("Finance (Supplementary) Bill, 2023", unknown),
        ("National Finance Commission Act, 2023", missing),
        ("West Pakistan Land Revenue Ordinance, 1959", regional),
        ("East Pakistan State Acquisition and Tenancy Act, 1950", regional),
        ("Punjab Local Government Act, 2022", regional),
        ("Sindh Building Control Ordinance, 1979", regional),
        ("NWFP Municipal Administration Ordinance, 1960", regional),
        ("Khyber Pakhtunkhwa Local Government Act, 2013", regional),
        ("Balochistan Industrial Relations Act, 2010", regional),
        ("Bahawalpur Land Revenue Act, 1950", regional),
        ("Khairpur Tenancy Act, 1950", regional),
        ("Kalat State Land Revenue Act, 1952", regional),
        ("Azad Jammu and Kashmir Interim Constitution Act, 1974", regional),
        ("Local Government Act (Gilgit-Baltistan)", regional),
        ("P.A.T.A. Regulation, 1975", regional),
        ("Frontier Crimes Regulation (FATA)", regional),
        ("S.R.O. 123(I)/2020", subordinate),
        ("Gazette of Pakistan, Extraordinary", subordinate),
        ("Civil Servants (Appointment, Promotion and Transfer) Rules, 1973", subordinate),
        ("Industrial and Commercial Employment (Standing Orders) Ordinance, 1968", missing),
        ("National Commission Code of Conduct, 2020", subordinate),
        ("Income Tax Rules, 2002", subordinate),
        ("British Nationality Act, 1981", foreign),
        ("Merchant Shipping Act (U.K.)", foreign),
        ("Statute of Westminster, 1931", foreign),
        ("Indian Companies Act, 2013", foreign),
        ("Geneva Convention relative to the Protection of Civilian Persons", foreign),
        ("Charter of the United Nations", foreign),
        ("Convention on the Recognition and Enforcement of Foreign Arbitral Awards", foreign),
        ("Vienna Convention Implementation Act, 2019", missing),
        ("National Research Council Act, 2010", active),
        ("National Research Council Act", unknown),
        ("National Research Council Act, 1910", missing),
        ("National Digital Archive Ordinance (No. IX of 1987)", missing),
        ("National Languages Order (P.O. 12 of 1982)", missing),
        ("Companies Ordinance, 1985 (XLVII of 1984)", unknown),
        ("Municipal Administration Ordinance", unknown),
        ("This Act", unknown),
        ("Ordinance No. IX of 1969", unknown),
        ("", unknown),
    ]
    checks = []
    for target, want in cases:
        checks.append((target, classify_one(target, "", titles, official)["cls"], want))
    checks.extend([
        ("local jurisdiction in an appositive", classify_one(
            "Local Government Ordinance", "the Local Government Ordinance, an Ordinance of the Punjab",
            titles, official)["cls"], regional),
        ("unrelated province in context", classify_one(
            "Local Government Ordinance, 1978", "Residents of Punjab must read the Local Government "
            "Ordinance, 1978 before submitting a form.", titles, official)["cls"], missing),
        ("active title trumps curated repeal", classify_one(
            "Evidence Act, 1872", "", {"evidence act 1872": ["ACT-I-1872"]}, official)["cls"], active),
        ("active title trumps curated repeal via former spelling", classify_one(
            "Indian Evidence Act, 1872", "", {"evidence act 1872": ["ACT-I-1872"]}, official)["cls"], active),
        ("Hadd Order not assumed to be repealed", classify_one(
            "Prohibition (Enforcement of Hadd) Order, 1979", "", {}, official)["cls"], subordinate),
        ("legislative ID normalization", norm_title(
            "The Companies Ordinance, 1984 (Ordinance No. XLVII of 1984)"), "companies ordinance 1984"),
        ("meaningful parentheses preserved", norm_title(
            "Prohibition (Enforcement of Hadd) Order, 1979"), "prohibition enforcement of hadd order 1979"),
        ("deduplicated alias", titles["p p c"], ["ACT-XLV-1860"]),
        ("explicit missing active year not masked", "companies act 1913" in titles, False),
        ("all nine classes covered", {expected for _, expected in cases}, set(CLASSES)),
    ])
    errors = [(test, got, want) for test, got, want in checks if got != want]
    for test, got, want in errors:
        print(f"FAIL {test!r}: expected {want!r}, got {got!r}", file=sys.stderr)
    print(f"Self-test: {len(checks) - len(errors)}/{len(checks)} checks passed.")
    return 1 if errors else 0


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true", help="run built-in classifier assertions")
    sub = parser.add_subparsers(dest="command")
    classify = sub.add_parser("classify", help="classify every external fault and draw an audit sample")
    classify.add_argument("--faults", default="results/faults-external.csv")
    classify.add_argument("--cache", default="src-data/parse-cache.json")
    classify.add_argument("--repealed", default="src-data/repealed-index.json")
    classify.add_argument("--allow-missing-repealed", action="store_true",
                          help="opt in to classifying with curated evidence only when --repealed is absent")
    classify.add_argument("--outdir", default="results")
    judge = sub.add_parser("judge", help="join hand verdicts to the sample CSV and summary")
    judge.add_argument("--outdir", default="results")
    args = parser.parse_args(argv)
    if args.self_test:
        if args.command:
            parser.error("--self-test does not take a subcommand")
        return _self_test()
    if not args.command:
        parser.error("choose classify, judge, or --self-test")
    try:
        if args.command == "classify":
            _classify_command(args)
        else:
            _judge_command(args)
    except (OSError, ValueError, KeyError, TypeError, csv.Error) as exc:
        print(f"{parser.prog}: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
