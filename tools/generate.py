#!/usr/bin/env python3
"""Generator: src-data/parse-cache.json -> Lean shards + executable results.

Usage:
  python3 tools/generate.py emit                      # write PkLaw/Index.lean, Gen/*.lean, results/*
  python3 tools/generate.py emit --only ACT-XLV-1860  # one statute's shard only (debugging; no results/)
  python3 tools/generate.py emit --cache C --outdir D [--shard-weight N] [--proof-cost N] [--heavy-weight N]
  python3 tools/generate.py --self-test [--keep]      # synthetic fixture, real `lake` build, then cleanup

The cache is produced by tools/fetch_pakistancode.py. This script does
not read PDFs; it only turns the cache into Lean values and CSV/JSON.

Witness positions mirror PkLaw/Basic.lean exactly:

* internalRefs `(site, target, pos)`: `pos` is the first section with
  `label == target`, preferring (1) active in the citing context, (2)
  active anywhere, (3) omitted in the citing context, (4) omitted
  anywhere, else `len(sections)`. The citing context is the part of
  the site before ':' (sites without ':' such as "frontmatter" count
  as "body"). `internalFaults` then reports exactly the missing
  labels and `omittedRefFaults` exactly the labels whose best match
  is omitted.
* externalRefs: resolved refs whose `target_code` is in the index get
  `(site, target_code, index position)`; every other ref gets
  `(site, target_text, len(index))`, so `externalFaults` reports
  `(site, target_text)` for exactly the rows of faults-external.csv.
* defRefs: first position of the term in `defs`, else `len(defs)`.

The expected fault lists in each theorem are computed by simulating
the Lean functions over the emitted triples (not by re-deriving them
from the assignment rules), and the CSVs are written from the same
simulation, so a CSV row exists iff the kernel proves the fault.

Proofs and memory. Every theorem is `by decide +kernel`: the kernel
evaluates the check, the elaborator does not, and no axiom is used
(the self-test runs `#print axioms` on every theorem). Kernel memory
grows with the `lookupAt` steps a proof performs, so each ref list is
split into proof chunks of <= 200 refs and <= --proof-cost steps (a ref
costs its witness position + 1). Each chunk is proved on a small view
instrument; `instr_N_<kind>` is then assembled from the chunk
theorems with axiom-free split lemmas emitted at the top of each
shard. Shards set `Elab.async false` so the chunk proofs are checked
one after another, not all live at once. Line 1 of each shard,
`-- shard-weight: W heavy=true|false`, tells tools/build-all.sh to
check shards above --heavy-weight on their own.

Duplicates, cross-statute section checks and the CONTENTS checksum
are executable checks only (this script); they are reported in
results/, not proved in Lean.
"""
import argparse
import csv
import glob
import json
import os
import re
import shutil
import subprocess
import sys
from collections import Counter

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

INDEX_CHUNK = 400          # strings per `def` in PkLaw/Index.lean
SECTION_ITEM_BUDGET = 1500  # sections + subdivision strings per sections `def`
SUBS_CHUNK = 1000          # a single section with more subs than the budget gets its own subs defs
LIST_CHUNK = 200           # defs / refs / expected faults per helper `def`
SHARD_WEIGHT = 90000       # 30*sections + subs + 15*refs + 200 per statute
PROOF_COST = 40000         # kernel lookup steps per `decide +kernel` proof chunk
HEAVY_WEIGHT = SHARD_WEIGHT  # heavier shards (a single oversize statute) are checked alone


# ---------------- input normalisation ----------------

_SURROGATE = re.compile("[\ud800-\udfff]")


def clean(s):
    """Coerce to str and replace lone surrogates (not representable in
    UTF-8, hence not in a Lean source file). Every string is cleaned
    once on load so the Python simulation compares exactly the strings
    Lean will compare."""
    if s is None:
        return ""
    if not isinstance(s, str):
        s = str(s)
    return _SURROGATE.sub("\ufffd", s)


def as_bool(v):
    if isinstance(v, str):
        return v.strip().lower() in ("1", "true", "yes", "y")
    return bool(v)


def as_nat(v):
    try:
        n = int(v)
    except (TypeError, ValueError):
        return 0
    return n if n > 0 else 0


def normalise_statute(raw):
    st = dict(raw)
    st["code"] = clean(raw.get("code"))
    st["title"] = clean(raw.get("title"))
    st["year"] = as_nat(raw.get("year"))
    st["act_type"] = clean(raw.get("act_type")) or "unknown"
    st["extraction_status"] = clean(raw.get("extraction_status")) or "unknown"
    st["pages"] = raw.get("pages")
    secs = []
    for s in raw.get("sections") or []:
        secs.append({
            "ctx": clean(s.get("ctx")) or "body",
            "label": clean(s.get("label")),
            "omitted": as_bool(s.get("omitted", False)),
            "subs": [clean(x) for x in (s.get("subs") or [])],
        })
    st["sections"] = secs
    st["defs"] = [clean(d) for d in (raw.get("defs") or [])]
    st["contents_sections"] = [clean(x).strip() for x in (raw.get("contents_sections") or [])]
    st["internalRefs"] = [{
        "site": clean(r.get("site")), "target": clean(r.get("target")),
        "raw": clean(r.get("raw")), "context": clean(r.get("context")),
    } for r in (raw.get("internalRefs") or [])]
    st["externalRefs"] = [{
        "site": clean(r.get("site")),
        "target_code": clean(r.get("target_code")),
        "target_text": clean(r.get("target_text")),
        "target_section": clean(r.get("target_section")).strip(),
        "resolved": as_bool(r.get("resolved", False)),
        "raw": clean(r.get("raw")), "context": clean(r.get("context")),
    } for r in (raw.get("externalRefs") or [])]
    st["defRefs"] = [{
        "site": clean(r.get("site")), "target": clean(r.get("target")),
        "context": clean(r.get("context")),
    } for r in (raw.get("defRefs") or [])]
    return st


def load_cache(path):
    with open(path, encoding="utf-8") as f:
        cache = json.load(f)
    statutes = [normalise_statute(s) for s in cache.get("statutes") or []]
    dup = [c for c, n in Counter(s["code"] for s in statutes).items() if n > 1]
    assert not dup, f"duplicate statute codes in {path}: {dup[:20]}"
    assert all(s["code"] for s in statutes), "statute with empty code"
    return statutes


# ---------------- witness positions ----------------

def site_ctx(site):
    return site.split(":", 1)[0] if ":" in site else "body"


def internal_pos(sections, site, target):
    ctx = site_ctx(site)
    found = [None, None, None, None]
    for pos, s in enumerate(sections):
        if s["label"] != target:
            continue
        rank = (0 if s["ctx"] == ctx else 1) + (2 if s["omitted"] else 0)
        if found[rank] is None:
            found[rank] = pos
        if rank == 0:
            break
    for p in found:
        if p is not None:
            return p
    return len(sections)


def is_index_resolved(ref, index_pos):
    return ref["resolved"] and ref["target_code"] in index_pos


def witnesses(st, index, index_pos):
    secs = st["sections"]
    int_t = [(r["site"], r["target"], internal_pos(secs, r["site"], r["target"]))
             for r in st["internalRefs"]]
    ext_t = []
    for r in st["externalRefs"]:
        if is_index_resolved(r, index_pos):
            ext_t.append((r["site"], r["target_code"], index_pos[r["target_code"]]))
        else:
            ext_t.append((r["site"], r["target_text"], len(index)))
    defpos = {}
    for pos, d in enumerate(st["defs"]):
        defpos.setdefault(d, pos)
    def_t = [(r["site"], r["target"], defpos.get(r["target"], len(st["defs"])))
             for r in st["defRefs"]]
    return int_t, ext_t, def_t


# ---------------- simulation of PkLaw/Basic.lean ----------------
# Each returns the indices of faulting refs; the Lean fault list is
# [(triple.site, triple.target) for those indices], in order.

def lookup_at(xs, n):
    return xs[n] if 0 <= n < len(xs) else None


def sim_internal(st, int_t):
    internal, omitted = [], []
    for k, (_site, target, pos) in enumerate(int_t):
        s = lookup_at(st["sections"], pos)
        if s is None or s["label"] != target:
            internal.append(k)
        elif s["omitted"]:
            omitted.append(k)
    return internal, omitted


def sim_external(index, ext_t):
    return [k for k, (_s, target, pos) in enumerate(ext_t) if lookup_at(index, pos) != target]


def sim_defrefs(st, def_t):
    return [k for k, (_s, target, pos) in enumerate(def_t) if lookup_at(st["defs"], pos) != target]


# ---------------- Lean emission ----------------

def esc(s):
    out = []
    for ch in s:
        o = ord(ch)
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\r":
            out.append("\\r")
        elif ch == "\t":
            out.append("\\t")
        elif o < 0x20 or o == 0x7F:
            out.append("\\x%02x" % o)
        else:
            out.append(ch)
    return "".join(out)


def lean_str(s):
    return '"' + esc(s) + '"'


def lean_str_list(xs):
    return "[" + ", ".join(lean_str(x) for x in xs) + "]"


def lean_pairs(xs):
    return "[" + ", ".join("(%s, %s)" % (lean_str(a), lean_str(b)) for a, b in xs) + "]"


def lean_triples(xs):
    return "[" + ", ".join("(%s, %s, %d)" % (lean_str(a), lean_str(b), n) for a, b, n in xs) + "]"


def join_right(names):
    """`a ++ (b ++ (c))`: right-associated so `decide` walks each chunk once."""
    if not names:
        return "[]"
    expr = names[-1]
    for nm in reversed(names[:-1]):
        expr = f"{nm} ++ ({expr})"
    return expr


def chunked(lines, name, items, render, typ, size=LIST_CHUNK):
    """Inline literal when small; otherwise helper defs of <= size items."""
    if len(items) <= size:
        return render(items)
    names = []
    for ci in range(0, len(items), size):
        nm = f"{name}_{ci // size}"
        lines.append(f"def {nm} : {typ} :=\n  {render(items[ci:ci + size])}")
        names.append(nm)
    return join_right(names)


TRIPLES = "List (String × String × Nat)"
PAIRS = "List (String × String)"


def ref_chunks(triples, budget):
    """Split refs into proof chunks of <= LIST_CHUNK refs and <= `budget`
    kernel cost, where a ref costs its witness position + 1 (the length of
    the `lookupAt` walk the kernel performs for it). Each chunk gets its
    own `decide +kernel` theorem, so kernel memory is bounded per chunk
    rather than per statute."""
    out, cur, cost = [], [], 0
    for t in triples:
        w = t[2] + 1
        if cur and (len(cur) >= LIST_CHUNK or cost + w > budget):
            out.append(cur)
            cur, cost = [], 0
        cur.append(t)
        cost += w
    if cur:
        out.append(cur)
    return out


# Lemmas emitted once per shard. They are proved without `propext` (core's
# `List.filterMap_append` uses it) so every generated theorem stays free of
# axioms; tools/generate.py --self-test checks this with `#print axioms`.
SHARD_LEMMAS = """\
private theorem filterMapAppend {α β : Type} (f : α → Option β) :
    ∀ (a b : List α), (a ++ b).filterMap f = a.filterMap f ++ b.filterMap f
  | [], _ => rfl
  | x :: xs, b => by
    show (match f x with
          | none => List.filterMap f (xs ++ b)
          | some y => y :: List.filterMap f (xs ++ b)) =
        (match f x with
          | none => List.filterMap f xs
          | some y => y :: List.filterMap f xs) ++ List.filterMap f b
    cases f x with
    | none => exact filterMapAppend f xs b
    | some y => exact congrArg (y :: ·) (filterMapAppend f xs b)

private theorem appEq {α : Type} {a b c d : List α} (h₁ : a = c) (h₂ : b = d) :
    a ++ b = c ++ d := h₁ ▸ h₂ ▸ rfl

private theorem splitInternal (i : Instr) (S : List Section) (a b : List (String × String × Nat))
    (hs : i.sections = S) (h : i.internalRefs = a ++ b) :
    internalFaults i = internalFaults ⟨"", "", 0, S, [], a, [], []⟩ ++
      internalFaults ⟨"", "", 0, S, [], b, [], []⟩ := by
  subst hs; unfold internalFaults; rw [h]; exact filterMapAppend _ a b

private theorem splitOmitted (i : Instr) (S : List Section) (a b : List (String × String × Nat))
    (hs : i.sections = S) (h : i.internalRefs = a ++ b) :
    omittedRefFaults i = omittedRefFaults ⟨"", "", 0, S, [], a, [], []⟩ ++
      omittedRefFaults ⟨"", "", 0, S, [], b, [], []⟩ := by
  subst hs; unfold omittedRefFaults; rw [h]; exact filterMapAppend _ a b

private theorem splitExternal (idx : List String) (i : Instr) (a b : List (String × String × Nat))
    (h : i.externalRefs = a ++ b) :
    externalFaults idx i = externalFaults idx ⟨"", "", 0, [], [], [], a, []⟩ ++
      externalFaults idx ⟨"", "", 0, [], [], [], b, []⟩ := by
  unfold externalFaults; rw [h]; exact filterMapAppend _ a b

private theorem splitDefRefs (i : Instr) (D : List String) (a b : List (String × String × Nat))
    (hd : i.defs = D) (h : i.defRefs = a ++ b) :
    defRefFaults i = defRefFaults ⟨"", "", 0, [], D, [], [], a⟩ ++
      defRefFaults ⟨"", "", 0, [], D, [], [], b⟩ := by
  subst hd; unfold defRefFaults; rw [h]; exact filterMapAppend _ a b
"""


def lean_statute(st, n, int_t, ext_t, def_t, fault_idx, budget):
    """Lean source for one instrument: its data, then four fault theorems.

    `fault_idx` maps internal/omitted/external/defrefs to the indices of the
    faulting refs (from the simulation). When a ref list needs more than one
    proof chunk, each chunk is checked by `decide +kernel` on a small view
    instrument, and the statement about `instr_N` is assembled from the
    chunk theorems by the split lemmas (cheap definitional unfolding only)."""
    lines = []
    sec_chunks, cur, cur_items = [], [], 0
    for si, s in enumerate(st["sections"]):
        if len(s["subs"]) > SECTION_ITEM_BUDGET:
            subs_expr = chunked(lines, f"instr_{n}_s{si}_subs", s["subs"], lean_str_list,
                                "List Sub", SUBS_CHUNK)
            w = 1
        else:
            subs_expr = lean_str_list(s["subs"])
            w = 1 + len(s["subs"])
        item = "{ ctx := %s, label := %s, omitted := %s, subs := %s }" % (
            lean_str(s["ctx"]), lean_str(s["label"]),
            "true" if s["omitted"] else "false", subs_expr)
        if cur and cur_items + w > SECTION_ITEM_BUDGET:
            sec_chunks.append(cur)
            cur, cur_items = [], 0
        cur.append(item)
        cur_items += w
    if cur:
        sec_chunks.append(cur)
    S, D = f"instr_{n}_sections", f"instr_{n}_defs"
    if len(sec_chunks) <= 1:
        sec_expr = "[" + ",\n   ".join(sec_chunks[0] if sec_chunks else []) + "]"
    else:
        names = []
        for ci, ch in enumerate(sec_chunks):
            nm = f"{S}_{ci}"
            lines.append("def %s : List Section :=\n  [%s]" % (nm, ",\n   ".join(ch)))
            names.append(nm)
        sec_expr = join_right(names)
    lines.append(f"def {S} : List Section :=\n  {sec_expr}")
    defs_expr = chunked(lines, D, st["defs"], lean_str_list, "List String")
    lines.append(f"def {D} : List String :=\n  {defs_expr}")

    chunks = {}
    for field, trip in (("internalRefs", int_t), ("externalRefs", ext_t), ("defRefs", def_t)):
        cs = ref_chunks(trip, budget)
        chunks[field] = cs
        nm = f"instr_{n}_{field}"
        if len(cs) <= 1:
            expr = lean_triples(cs[0] if cs else [])
        else:
            names = []
            for ci, ch in enumerate(cs):
                lines.append(f"def {nm}_{ci} : {TRIPLES} :=\n  {lean_triples(ch)}")
                names.append(f"{nm}_{ci}")
            expr = join_right(names)
        lines.append(f"def {nm} : {TRIPLES} :=\n  {expr}")
    lines.append(
        "def instr_%d : Instr :=\n  { code := %s,\n    title := %s,\n    year := %d,\n"
        "    sections := %s,\n    defs := %s,\n    internalRefs := instr_%d_internalRefs,\n"
        "    externalRefs := instr_%d_externalRefs,\n    defRefs := instr_%d_defRefs }"
        % (n, lean_str(st["code"]), lean_str(st["title"]), st["year"], S, D, n, n, n))

    kinds = (
        ("internal", "internalRefs", "internalFaults",
         lambda r: f'⟨"", "", 0, {S}, [], {r}, [], []⟩',
         lambda v, a, b: f"splitInternal {v} {S} {a} ({b}) rfl rfl"),
        ("omitted", "internalRefs", "omittedRefFaults",
         lambda r: f'⟨"", "", 0, {S}, [], {r}, [], []⟩',
         lambda v, a, b: f"splitOmitted {v} {S} {a} ({b}) rfl rfl"),
        ("external", "externalRefs", "externalFaults statuteIndex",
         lambda r: f'⟨"", "", 0, [], [], [], {r}, []⟩',
         lambda v, a, b: f"splitExternal statuteIndex {v} {a} ({b}) rfl"),
        ("defrefs", "defRefs", "defRefFaults",
         lambda r: f'⟨"", "", 0, [], {D}, [], [], {r}⟩',
         lambda v, a, b: f"splitDefRefs {v} {D} {a} ({b}) rfl rfl"),
    )
    for kind, field, fn, view, split in kinds:
        trip = {"internalRefs": int_t, "externalRefs": ext_t, "defRefs": def_t}[field]
        bad = set(fault_idx[kind])
        cs = chunks[field]
        thm = f"instr_{n}_{kind}"
        if len(cs) <= 1:
            exp = [t[:2] for k, t in enumerate(trip) if k in bad]
            lines.append(f"theorem {thm} : {fn} instr_{n} = {lean_pairs(exp)} := by decide +kernel")
            continue
        base, exp_names, chunk_names = 0, [], []
        for ci, ch in enumerate(cs):
            exp = [t[:2] for k, t in enumerate(ch) if base + k in bad]
            base += len(ch)
            en = f"{thm}_expected_{ci}"
            lines.append(f"def {en} : {PAIRS} :=\n  {lean_pairs(exp)}")
            lines.append(f"theorem {thm}_{ci} : {fn} {view(f'instr_{n}_{field}_{ci}')} = {en} := "
                         "by decide +kernel")
            exp_names.append(en)
            chunk_names.append(f"instr_{n}_{field}_{ci}")
        # proof(k): `fn V_k = E_k ++ (... ++ E_last)`, V_0 = instr_N, V_k a view of chunks k..
        proof = f"{thm}_{len(cs) - 1}"
        for ci in range(len(cs) - 2, -1, -1):
            rest = join_right(chunk_names[ci + 1:])
            v = f"instr_{n}" if ci == 0 else "(%s)" % view(join_right(chunk_names[ci:]))
            proof = (f"(({split(v, chunk_names[ci], rest)}).trans\n    "
                     f"(appEq {thm}_{ci} {proof}))")
        lines.append(f"theorem {thm} : {fn} instr_{n} = {join_right(exp_names)} :=\n  {proof}")
    return lines


def write_index(outdir, index):
    os.makedirs(os.path.join(outdir, "PkLaw"), exist_ok=True)
    out = ["/-! Generated by tools/generate.py from src-data/parse-cache.json.",
           "    The federal statute index: `statuteIndex` lists every instrument",
           "    code in cache order. Do not edit by hand. -/",
           "", "namespace PkLaw", ""]
    chunks = [index[i:i + INDEX_CHUNK] for i in range(0, len(index), INDEX_CHUNK)]
    names = []
    for ci, ch in enumerate(chunks):
        out.append(f"def statuteIndexPart{ci} : List String :=\n  {lean_str_list(ch)}\n")
        names.append(f"statuteIndexPart{ci}")
    out.append(f"def statuteIndex : List String :=\n  {join_right(names)}\n")
    out.append("end PkLaw")
    with open(os.path.join(outdir, "PkLaw", "Index.lean"), "w", encoding="utf-8") as f:
        f.write("\n".join(out) + "\n")


# ---------------- executable checks ----------------

def weight(st):
    nsubs = sum(len(s["subs"]) for s in st["sections"])
    nrefs = len(st["internalRefs"]) + len(st["externalRefs"]) + len(st["defRefs"])
    return 30 * len(st["sections"]) + nsubs + 15 * nrefs + 200


def pack_shards(statutes, limit):
    shards, cur, curw = [], [], 0
    for i, st in enumerate(statutes):
        w = weight(st)
        if cur and curw + w > limit:
            shards.append(cur)
            cur, curw = [], 0
        cur.append(i)
        curw += w
    if cur:
        shards.append(cur)
    return shards


_SUBDIV = re.compile(r"\s*\(.*$")


def cross_section_kind(target_st, ts):
    """None if `ts` names an active section of the target (any context),
    else 'omitted_section' or 'missing_section'. Tries the label as
    given, then with trailing parenthesised subdivisions removed
    ("154(1)(a)" -> "154")."""
    cands = [ts]
    base = _SUBDIV.sub("", ts).strip()
    if base and base != ts:
        cands.append(base)
    for lab in cands:
        hits = [s for s in target_st["sections"] if s["label"] == lab]
        if any(not s["omitted"] for s in hits):
            return None
        if hits:
            return "omitted_section"
    return "missing_section"


def dedupe(xs):
    seen, out = set(), []
    for x in xs:
        if x not in seen:
            seen.add(x)
            out.append(x)
    return out


def contents_audit(st):
    contents = dedupe(x for x in st["contents_sections"] if x)
    body = dedupe(s["label"] for s in st["sections"] if s["ctx"] == "body")
    cset, bset = set(contents), set(body)
    missing = [x for x in contents if x not in bset]
    extra = [x for x in body if x not in cset]
    matched = len(contents) - len(missing)
    recall = (matched / len(contents)) if contents else None
    return contents, body, matched, missing, extra, recall


def write_csv(path, header, rows):
    with open(path, "w", encoding="utf-8", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(header)
        w.writerows(rows)


# ---------------- emit ----------------

def shard_name(si, nshards):
    return f"pk-acts-{si:0{max(2, len(str(nshards)))}d}"


def emit(statutes, outdir, only=None, shard_weight=SHARD_WEIGHT, proof_cost=PROOF_COST,
         heavy_weight=HEAVY_WEIGHT, quiet=False):
    index = [st["code"] for st in statutes]
    index_pos = {c: i for i, c in enumerate(index)}
    by_code = {st["code"]: st for st in statutes}
    if only is not None and only not in index_pos:
        raise SystemExit(f"--only {only}: no such statute code in the cache")
    gen_dir = os.path.join(outdir, "Gen")
    res_dir = os.path.join(outdir, "results")
    os.makedirs(gen_dir, exist_ok=True)
    write_index(outdir, index)
    if only is None:
        for old in glob.glob(os.path.join(gen_dir, "pk-acts-*.lean")):
            os.remove(old)

    shards = pack_shards(statutes, shard_weight)
    rows = {k: [] for k in ("internal", "omitted", "external", "defRefs", "cross", "dups",
                            "contents", "extraction")}
    totals = Counter()
    written = []
    for si, members in enumerate(shards, 1):
        if only is not None and index_pos[only] not in members:
            continue
        name = shard_name(si, len(shards))
        emit_members = [index_pos[only]] if only is not None else members
        sw = sum(weight(statutes[i]) for i in emit_members)
        heavy = "true" if sw > heavy_weight else "false"
        # Line 1 is machine-read by tools/build-all.sh (heavy shards run alone).
        out = [f"-- shard-weight: {sw} heavy={heavy}",
               f"-- Generated shard {name} by tools/generate.py from src-data/parse-cache.json.",
               "-- Do not edit by hand.",
               "-- Instruments: " + ", ".join(esc(index[i]) for i in emit_members),
               "import PkLaw.Basic", "import PkLaw.Index", "",
               "set_option maxRecDepth 8192", "set_option maxHeartbeats 0",
               # Without this, Lean checks the theorems of a file in parallel
               # and the kernel memory of every proof chunk is live at once.
               "set_option Elab.async false", "",
               "namespace PkLaw.Gen", "", "open PkLaw", "", SHARD_LEMMAS]
        for i in emit_members:
            st = statutes[i]
            n = i + 1
            int_t, ext_t, def_t = witnesses(st, index, index_pos)
            fi, fo = sim_internal(st, int_t)
            fe = sim_external(index, ext_t)
            fd = sim_defrefs(st, def_t)
            # Invariant: external faults are exactly the refs not resolved in the index.
            assert fe == [k for k, r in enumerate(st["externalRefs"])
                          if not is_index_resolved(r, index_pos)], st["code"]
            fault_idx = {"internal": fi, "omitted": fo, "external": fe, "defrefs": fd}
            out.append(f"-- {esc(st['code'])}: {esc(st['title'])}")
            out += lean_statute(st, n, int_t, ext_t, def_t, fault_idx, proof_cost)
            out.append("")

            code, title = st["code"], st["title"]
            ir, er, dr = st["internalRefs"], st["externalRefs"], st["defRefs"]
            for k in fi:
                rows["internal"].append([code, title, ir[k]["site"], ir[k]["target"],
                                         ir[k]["raw"], ir[k]["context"]])
            for k in fo:
                rows["omitted"].append([code, title, ir[k]["site"], ir[k]["target"],
                                        ir[k]["raw"], ir[k]["context"]])
            for k in fe:
                rows["external"].append([code, title, er[k]["site"], er[k]["target_text"],
                                         er[k]["target_section"], er[k]["raw"], er[k]["context"]])
            for k in fd:
                rows["defRefs"].append([code, title, dr[k]["site"], dr[k]["target"],
                                        dr[k]["context"]])
            for r in er:
                if not is_index_resolved(r, index_pos) or not r["target_section"]:
                    continue
                tgt = by_code[r["target_code"]]
                kind = cross_section_kind(tgt, r["target_section"])
                totals["crossChecked"] += 1
                if kind:
                    totals[f"cross:{kind}"] += 1
                    rows["cross"].append([code, title, r["site"], tgt["code"], tgt["title"],
                                          r["target_section"], kind, r["raw"], r["context"]])
            keys = Counter((s["ctx"], s["label"]) for s in st["sections"])
            for (ctx, lab), c in keys.items():
                if c > 1:
                    rows["dups"].append([code, title, f"{ctx}:{lab}", c])
            contents, body, matched, missing, extra, recall = contents_audit(st)
            rows["contents"].append([code, title, len(contents), len(body), matched,
                                     ";".join(missing), ";".join(extra),
                                     "" if recall is None else f"{recall:.4f}"])
            if contents:
                totals["contentsAudited"] += 1
                totals["contentsRecallSum"] += recall
                if not missing and not extra:
                    totals["contentsExact"] += 1
            n_om = sum(1 for s in st["sections"] if s["omitted"])
            rows["extraction"].append([code, title, "" if st["pages"] is None else st["pages"],
                                       st["extraction_status"], len(st["sections"]), n_om])

            totals["statutes"] += 1
            totals["sections"] += len(st["sections"])
            totals["omitted"] += n_om
            totals["subdivisions"] += sum(len(s["subs"]) for s in st["sections"])
            totals["defs"] += len(st["defs"])
            totals["internalRefs"] += len(ir)
            totals["externalRefs"] += len(er)
            totals["externalResolved"] += len(er) - len(fe)
            totals["externalResolvedFlagNotInIndex"] += sum(
                1 for r in er if r["resolved"] and r["target_code"] not in index_pos)
            totals["defRefs"] += len(dr)
            totals["k:internal"] += len(fi)
            totals["k:omitted"] += len(fo)
            totals["k:external"] += len(fe)
            totals["k:defRefs"] += len(fd)
        out.append("end PkLaw.Gen")
        path = os.path.join(gen_dir, name + ".lean")
        with open(path, "w", encoding="utf-8") as f:
            f.write("\n".join(out) + "\n")
        written.append(path)

    emitted = [st for st in statutes if only is None or st["code"] == only]
    audited = totals["contentsAudited"]
    counts = {
        "statutes": totals["statutes"],
        "byExtractionStatus": dict(sorted(Counter(s["extraction_status"] for s in emitted).items())),
        "byActType": dict(sorted(Counter(s["act_type"] for s in emitted).items())),
        "sections": {"total": totals["sections"],
                     "active": totals["sections"] - totals["omitted"],
                     "omitted": totals["omitted"]},
        "subdivisions": totals["subdivisions"],
        "defs": totals["defs"],
        "internalRefs": totals["internalRefs"],
        "externalRefs": {"total": totals["externalRefs"],
                         "resolved": totals["externalResolved"],
                         "unresolved": totals["externalRefs"] - totals["externalResolved"],
                         "resolvedFlagButNotInIndex": totals["externalResolvedFlagNotInIndex"]},
        "defRefs": totals["defRefs"],
        "kernelFaults": {"internal": totals["k:internal"],
                         "omittedRefs": totals["k:omitted"],
                         "external": totals["k:external"],
                         "defRefs": totals["k:defRefs"]},
        "executableChecks": {
            "duplicates": len(rows["dups"]),
            "crossStatuteSectionFaults": len(rows["cross"]),
            "crossStatuteSectionBreakdown": {
                "checked": totals["crossChecked"],
                "missing_section": totals["cross:missing_section"],
                "omitted_section": totals["cross:omitted_section"]},
            "contentsAudited": audited,
            "contentsExactMatches": totals["contentsExact"],
            "contentsChecksumMatchRate": round(totals["contentsExact"] / audited, 4) if audited else None,
            "contentsMeanRecall": round(totals["contentsRecallSum"] / audited, 4) if audited else None,
        },
        "shards": len(written),
    }
    if only is None:
        os.makedirs(res_dir, exist_ok=True)
        with open(os.path.join(res_dir, "counts.json"), "w", encoding="utf-8") as f:
            json.dump(counts, f, indent=1, ensure_ascii=False)
            f.write("\n")
        rp = lambda nm: os.path.join(res_dir, nm)
        write_csv(rp("faults-internal.csv"),
                  ["source_code", "source_title", "site", "target", "raw", "context"], rows["internal"])
        write_csv(rp("faults-omitted.csv"),
                  ["source_code", "source_title", "site", "target", "raw", "context"], rows["omitted"])
        write_csv(rp("faults-external.csv"),
                  ["source_code", "source_title", "site", "target_text", "target_section", "raw", "context"],
                  rows["external"])
        write_csv(rp("faults-defRefs.csv"),
                  ["source_code", "source_title", "site", "target", "context"], rows["defRefs"])
        write_csv(rp("faults-cross-section.csv"),
                  ["source_code", "source_title", "site", "target_code", "target_title",
                   "target_section", "fault_kind", "raw", "context"], rows["cross"])
        write_csv(rp("duplicates.csv"), ["source_code", "source_title", "ctx_label", "count"], rows["dups"])
        write_csv(rp("contents-audit.csv"),
                  ["code", "title", "contents_count", "parsed_body_count", "matched_count",
                   "missing_from_body", "extra_in_body", "recall"], rows["contents"])
        write_csv(rp("extraction-audit.csv"),
                  ["code", "title", "pages", "extraction_status", "sections_count", "omitted_count"],
                  rows["extraction"])
    elif not quiet:
        print(f"--only {only}: wrote {written[0]} (results/ not written in --only mode)",
              file=sys.stderr)
    if not quiet:
        print(json.dumps(counts, indent=1, ensure_ascii=False))
    return counts, written


# ---------------- self-test ----------------

SELFTEST_DIR = "/tmp/pklaw-gen-selftest"


def _fixture():
    S1_TITLE = 'Test "Quoted" Act\\ 2000'
    secs1 = []
    for k in range(1, 451):
        if k == 5:
            secs1.append({"ctx": "body", "label": "5", "heading": "[Omitted]", "omitted": True, "subs": []})
        else:
            secs1.append({"ctx": "body", "label": str(k), "heading": f"Heading {k}", "omitted": False,
                          "subs": ["ss:(1)", "ss:(2)", "cl:(a)"]})
        if k == 10:  # duplicate (ctx, label)
            secs1 += [{"ctx": "body", "label": "10A", "heading": "Dup", "omitted": False, "subs": ["prov"]}] * 2
    # Schedule with restarted numbering; sch1:4 omitted while body:4 is active.
    secs1 += [{"ctx": "sch1", "label": str(k), "heading": "", "omitted": k == 4, "subs": []}
              for k in range(1, 5)]
    int1 = [
        {"site": "body:3", "target": "5", "raw": "section 5", "context": "omitted target"},
        {"site": "sch1:2", "target": "1", "raw": "paragraph 1", "context": "schedule-local target"},
        {"site": "body:7", "target": "999", "raw": "section 999", "context": "missing target"},
        {"site": "frontmatter", "target": "2", "raw": "section 2", "context": "frontmatter"},
        {"site": "sch1:1", "target": "4", "raw": "section 4", "context": "active body beats omitted sch1"},
        {"site": "body:11", "target": "10A", "raw": "section 10A", "context": "duplicate label"},
    ] + [{"site": "body:400", "target": f"M{k}", "raw": f"section M{k}", "context": "bulk missing"}
         for k in range(1, 221)]
    ext1 = [
        {"site": "body:12", "target_code": "ACT-V-1898", "target_text": "Code of Criminal Procedure, 1898",
         "target_section": "154", "resolved": True, "raw": "section 154 of the Code", "context": "ok"},
        {"site": "body:13", "target_code": "ACT-V-1898", "target_text": "Code of Criminal Procedure, 1898",
         "target_section": "999", "resolved": True, "raw": "section 999 of the Code", "context": "missing"},
        {"site": "body:14", "target_code": "ACT-V-1898", "target_text": "Code of Criminal Procedure, 1898",
         "target_section": "2", "resolved": True, "raw": "section 2 of the Code", "context": "omitted"},
        {"site": "body:15", "target_code": None, "target_text": "Punjab Local Government Act, 1990",
         "target_section": "3", "resolved": False, "raw": "section 3 of the Punjab Act", "context": "prov"},
        {"site": "body:16", "target_code": "ACT-X-1111", "target_text": "Ghost Act, 1111",
         "target_section": "1", "resolved": True, "raw": "the Ghost Act", "context": "not in index"},
        {"site": "body:17", "target_code": "CONST-1973", "target_text": "Constitution",
         "target_section": "", "resolved": True, "raw": "the Constitution", "context": "no section"},
        {"site": "body:18", "target_code": "ACT-V-1898", "target_text": "Code of Criminal Procedure, 1898",
         "target_section": "154(1)", "resolved": True, "raw": "section 154(1)", "context": "subdivision"},
    ]
    s1 = {
        "code": "ACT-I-2000", "slug": "test-act", "title": S1_TITLE, "act_number": "ACT No. I OF 2000",
        "year": 2000, "act_type": "Act", "pdf_file": "pdfs/a.pdf", "pdf_url": "", "detail_url": "",
        "sha256": "", "pages": 40, "extraction_status": "native_text",
        "contents_sections": [str(k) for k in range(1, 452)],
        "sections": secs1,
        "defs": ["abandoned property", "Federal Government"] + [f"term{k}" for k in range(1, 204)],
        "internalRefs": int1, "externalRefs": ext1,
        "defRefs": [{"site": "body:7", "target": "abandoned property", "context": "ok"},
                    {"site": "body:8", "target": "Board", "context": "missing"},
                    {"site": "body:9", "target": "term203", "context": "ok (chunk 2)"}],
    }
    s2 = {
        "code": "ACT-V-1898", "slug": "crpc", "title": "Code of Criminal Procedure, 1898",
        "act_number": "ACT No. V OF 1898", "year": 1898, "act_type": "Act", "pages": 300,
        "extraction_status": "ocr", "contents_sections": ["1", "2", "154"],
        "sections": [
            {"ctx": "body", "label": "1", "heading": "", "omitted": False, "subs": []},
            {"ctx": "body", "label": "2", "heading": "", "omitted": True, "subs": []},
            {"ctx": "body", "label": "154", "heading": "", "omitted": False, "subs": ["ss:(1)", "prov"]},
            {"ctx": "sch1", "label": "1", "heading": "", "omitted": False, "subs": []},
        ],
        "defs": ["officer in charge of a police station"],
        "internalRefs": [{"site": "body:154", "target": "2", "raw": "section 2", "context": "omitted"}],
        "externalRefs": [{"site": "body:1", "target_code": "ACT-I-2000", "target_text": S1_TITLE,
                          "target_section": "10A", "resolved": True, "raw": "s. 10A", "context": "ok"}],
        "defRefs": [{"site": "body:154", "target": "officer in charge of a police station", "context": ""}],
    }
    # > LIST_CHUNK external refs: forces a chunked external proof (no faults, no cross-checks).
    s2["externalRefs"] += [{"site": f"body:{k}", "target_code": "CONST-1973", "target_text": "Constitution",
                            "target_section": "", "resolved": True, "raw": "", "context": ""}
                           for k in range(205)]
    weird_def = 'say "hi"\nnew'
    s3 = {
        "code": "CONST-1973", "slug": "constitution",
        "title": "Constitution of the Islamic Republic of Pakistan \u0642",
        "act_number": "", "year": 1973, "act_type": "Constitution", "pages": None,
        "extraction_status": "native_text", "contents_sections": [],
        "sections": [
            {"ctx": "body", "label": "1", "heading": "", "omitted": False, "subs": []},
            {"ctx": "body", "label": "2A", "heading": "", "omitted": False,
             "subs": ['def:"quoted" term\\x', "cl:(a)\ttab"]},
            {"ctx": "body", "label": "3", "heading": "", "omitted": False, "subs": []},
            {"ctx": "sch1", "label": "1", "heading": "", "omitted": False, "subs": []},
        ],
        "defs": [weird_def, "\u0642 term\x01ctl\x7f"],
        "internalRefs": [{"site": "body:2A", "target": "1", "raw": "Article 1", "context": ""},
                         {"site": "body:3", "target": 'x"y', "raw": 'Article x"y', "context": "weird"}],
        "externalRefs": [{"site": "body:1", "target_code": "ACT-XX-9999",
                          "target_text": 'Weird "Text"\\ Act\r\n', "target_section": "",
                          "resolved": False, "raw": "r", "context": "c,with \"comma\"\nline"}],
        "defRefs": [{"site": "body:2A", "target": weird_def, "context": ""},
                    {"site": "body:3", "target": 'missing\t"term"\\', "context": "fault"}]
                   + [{"site": "body:1", "target": weird_def, "context": "bulk"} for _ in range(200)],
    }
    return {"generated_at": "selftest", "source": "selftest", "summary": {}, "statutes": [s1, s2, s3]}


def _read_csv(path):
    with open(path, encoding="utf-8", newline="") as f:
        return list(csv.reader(f))


def _run(cmd, cwd, env, expect_ok=True):
    p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       text=True)
    if expect_ok and p.returncode != 0:
        raise AssertionError(f"command failed ({p.returncode}): {cmd}\n{p.stdout[-6000:]}")
    return p


def self_test(keep=False):
    repo_state = {p: os.path.exists(os.path.join(ROOT, p))
                  for p in ("PkLaw/Index.lean", "Gen", "results")}
    repo_gen = sorted(os.listdir(os.path.join(ROOT, "Gen"))) if repo_state["Gen"] else None
    if os.path.exists(SELFTEST_DIR):
        shutil.rmtree(SELFTEST_DIR)
    proj = os.path.join(SELFTEST_DIR, "proj")
    os.makedirs(os.path.join(proj, "PkLaw"))
    os.makedirs(os.path.join(proj, "tools"))
    for f in ("lakefile.toml", "lean-toolchain", "lake-manifest.json"):
        if os.path.exists(os.path.join(ROOT, f)):
            shutil.copy(os.path.join(ROOT, f), os.path.join(proj, f))
    shutil.copy(os.path.join(ROOT, "PkLaw", "Basic.lean"), os.path.join(proj, "PkLaw", "Basic.lean"))
    with open(os.path.join(proj, "PkLaw.lean"), "w") as f:
        f.write("import PkLaw.Basic\n")
    shutil.copy(os.path.join(ROOT, "tools", "build-all.sh"), os.path.join(proj, "tools", "build-all.sh"))
    os.chmod(os.path.join(proj, "tools", "build-all.sh"), 0o755)
    cache = os.path.join(SELFTEST_DIR, "parse-cache.json")
    with open(cache, "w", encoding="utf-8") as f:
        json.dump(_fixture(), f, ensure_ascii=False)
    env = dict(os.environ)
    env["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + env.get("PATH", "")
    ok = False
    try:
        # 1. emit via the CLI, with a small shard budget so packing yields two shards.
        _run([sys.executable, os.path.abspath(__file__), "emit", "--cache", cache, "--outdir", proj,
              "--shard-weight", "12000", "--heavy-weight", "10000", "--proof-cost", "2000"], ROOT, env)
        res = os.path.join(proj, "results")
        counts = json.load(open(os.path.join(res, "counts.json"), encoding="utf-8"))
        exp = {
            "statutes": 3,
            "byExtractionStatus": {"native_text": 2, "ocr": 1},
            "byActType": {"Act": 2, "Constitution": 1},
            "sections": {"total": 464, "active": 461, "omitted": 3},
            "subdivisions": 1353, "defs": 208, "internalRefs": 229,
            "externalRefs": {"total": 214, "resolved": 211, "unresolved": 3,
                             "resolvedFlagButNotInIndex": 1},
            "defRefs": 206,
            "kernelFaults": {"internal": 222, "omittedRefs": 2, "external": 3, "defRefs": 2},
            "shards": 2,
        }
        for k, v in exp.items():
            assert counts[k] == v, f"counts.json {k}: {counts[k]!r} != {v!r}"
        ex = counts["executableChecks"]
        assert ex["duplicates"] == 1 and ex["crossStatuteSectionFaults"] == 2, ex
        assert ex["crossStatuteSectionBreakdown"] == {"checked": 5, "missing_section": 1,
                                                      "omitted_section": 1}, ex
        assert ex["contentsAudited"] == 2 and ex["contentsChecksumMatchRate"] == 0.5, ex

        fi = _read_csv(os.path.join(res, "faults-internal.csv"))
        assert fi[0] == ["source_code", "source_title", "site", "target", "raw", "context"]
        assert len(fi) == 1 + 222
        assert fi[1][:4] == ["ACT-I-2000", 'Test "Quoted" Act\\ 2000', "body:7", "999"], fi[1]
        assert fi[-1][:4] == ["CONST-1973", "Constitution of the Islamic Republic of Pakistan \u0642",
                              "body:3", 'x"y'], fi[-1]
        fo = _read_csv(os.path.join(res, "faults-omitted.csv"))
        assert [r[:4] for r in fo[1:]] == [["ACT-I-2000", 'Test "Quoted" Act\\ 2000', "body:3", "5"],
                                           ["ACT-V-1898", "Code of Criminal Procedure, 1898",
                                            "body:154", "2"]], fo
        fe = _read_csv(os.path.join(res, "faults-external.csv"))
        assert fe[0] == ["source_code", "source_title", "site", "target_text", "target_section",
                         "raw", "context"]
        assert [r[2:5] for r in fe[1:]] == [["body:15", "Punjab Local Government Act, 1990", "3"],
                                            ["body:16", "Ghost Act, 1111", "1"],
                                            ["body:1", 'Weird "Text"\\ Act\r\n', ""]], fe
        assert fe[3][6] == 'c,with "comma"\nline'
        fd = _read_csv(os.path.join(res, "faults-defRefs.csv"))
        assert [r[2:4] for r in fd[1:]] == [["body:8", "Board"], ["body:3", 'missing\t"term"\\']], fd
        fc = _read_csv(os.path.join(res, "faults-cross-section.csv"))
        assert [(r[2], r[3], r[5], r[6]) for r in fc[1:]] == [
            ("body:13", "ACT-V-1898", "999", "missing_section"),
            ("body:14", "ACT-V-1898", "2", "omitted_section")], fc
        du = _read_csv(os.path.join(res, "duplicates.csv"))
        assert du[1:] == [["ACT-I-2000", 'Test "Quoted" Act\\ 2000', "body:10A", "2"]], du
        ca = _read_csv(os.path.join(res, "contents-audit.csv"))
        assert ca[1][2:] == ["451", "451", "450", "451", "10A", "0.9978"], ca[1]
        assert ca[2][2:] == ["3", "3", "3", "", "", "1.0000"], ca[2]
        assert ca[3][2:] == ["0", "3", "0", "", "1;2A;3", ""], ca[3]
        xa = _read_csv(os.path.join(res, "extraction-audit.csv"))
        assert xa[1:] == [["ACT-I-2000", 'Test "Quoted" Act\\ 2000', "40", "native_text", "456", "2"],
                          ["ACT-V-1898", "Code of Criminal Procedure, 1898", "300", "ocr", "4", "1"],
                          ["CONST-1973", "Constitution of the Islamic Republic of Pakistan \u0642", "",
                           "native_text", "4", "0"]], xa

        shards = sorted(glob.glob(os.path.join(proj, "Gen", "*.lean")))
        assert [os.path.basename(s) for s in shards] == ["pk-acts-01.lean", "pk-acts-02.lean"], shards
        s1 = open(shards[0], encoding="utf-8").read()
        for needle in ("def instr_1_sections_0 ", "def instr_1_sections_1 ", "def instr_1_defs_1 ",
                       "def instr_1_internalRefs_1 ", "def instr_1_internal_expected_1 ",
                       '("sch1:2", "1", 452)', '("body:3", "5", 4)', '("sch1:1", "4", 3)',
                       '("body:16", "Ghost Act, 1111", 3)', '("body:12", "ACT-V-1898", 1)'):
            assert needle in s1, f"shard 1 lacks {needle!r}"
        assert "def instr_1_sections_2 " not in s1
        assert s1.startswith("-- shard-weight: ") and s1.split("\n", 1)[0].endswith(" heavy=true"), s1[:80]
        s2 = open(shards[1], encoding="utf-8").read()
        assert s2.split("\n", 1)[0].endswith(" heavy=false"), s2[:80]
        # chunked proofs: internal/omitted by cost, external and defRefs by count
        for needle, txt in (("theorem instr_1_internal_1 ", s1), ("theorem instr_1_omitted_1 ", s1),
                            ("(splitInternal instr_1 instr_1_sections ", s1),
                            ("theorem instr_2_external_1 ", s2), ("(splitExternal statuteIndex instr_2 ", s2),
                            ("theorem instr_3_defrefs_1 ", s2), ("(splitDefRefs instr_3 instr_3_defs ", s2)):
            assert needle in txt, f"shard lacks {needle!r}"
        assert 'def instr_1_omitted_expected_0 : List (String × String) :=\n  [("body:3", "5")]' in s1
        idx = open(os.path.join(proj, "PkLaw", "Index.lean"), encoding="utf-8").read()
        assert '["ACT-I-2000", "ACT-V-1898", "CONST-1973"]' in idx

        # 2. a known-false shard and a mutated copy of a real shard must FAIL the harness.
        with open(os.path.join(proj, "Gen", "zz-false.lean"), "w") as f:
            f.write("import PkLaw.Basic\nexample : PkLaw.lookupAt [\"a\"] 0 = some \"b\" := by decide\n")
        mutant = s1.replace('def instr_1_omitted_expected_0 : List (String × String) :=\n  [("body:3", "5")]',
                            'def instr_1_omitted_expected_0 : List (String × String) :=\n  [("body:3", "6")]')
        assert mutant != s1
        with open(os.path.join(proj, "Gen", "zz-mutant.lean"), "w", encoding="utf-8") as f:
            f.write(mutant)
        p = _run(["sh", "tools/build-all.sh", "2"], proj, env, expect_ok=False)
        print(p.stdout)
        assert p.returncode != 0, "build-all.sh must fail when a shard fails"
        assert "checking 4 shard(s): 2 with 2 job(s), 2 heavy sequentially" in p.stdout
        for nm in ("pk-acts-01", "pk-acts-02"):
            assert f"PASS Gen/{nm}.lean" in p.stdout, f"{nm} did not pass"
        for nm in ("zz-false", "zz-mutant"):
            assert f"FAIL Gen/{nm}.lean" in p.stdout, f"{nm} did not fail"
        log = open(os.path.join(res, "build-log.txt")).read()
        assert "PASS Gen/pk-acts-01.lean" in log and "FAIL Gen/zz-mutant.lean" in log
        os.remove(os.path.join(proj, "Gen", "zz-false.lean"))
        os.remove(os.path.join(proj, "Gen", "zz-mutant.lean"))

        # 3. the clean tree passes, sequentially (jobs=1).
        p = _run(["sh", "tools/build-all.sh", "1"], proj, env)
        print(p.stdout)
        assert p.stdout.count("PASS Gen/") == 2 and "FAIL" not in p.stdout
        assert "SUMMARY shards=2 pass=2 fail=0" in p.stdout

        # 3b. every generated theorem is axiom-free (decide +kernel, no ofReduceBool/propext).
        for sh in shards:
            txt = open(sh, encoding="utf-8").read()
            thms = re.findall(r"^theorem (\S+) ", txt, re.M)
            ax = txt.replace("end PkLaw.Gen\n", "".join(f"#print axioms {t}\n" for t in thms)
                             + "end PkLaw.Gen\n")
            axf = os.path.join(SELFTEST_DIR, "axioms.lean")
            with open(axf, "w", encoding="utf-8") as f:
                f.write(ax)
            out = _run(["lake", "env", "lean", axf], proj, env).stdout
            assert out.count("does not depend on any axioms") == len(thms), out[-3000:]
            assert "depends on axioms" not in out, out[-3000:]
            print(f"axiom-free: {len(thms)} theorems in {os.path.basename(sh)}")

        # 4. --only emits one instrument into its normal shard name; check it with lake env lean.
        only_dir = os.path.join(SELFTEST_DIR, "only")
        _run([sys.executable, os.path.abspath(__file__), "emit", "--cache", cache, "--outdir", only_dir,
              "--shard-weight", "12000", "--proof-cost", "2000", "--only", "CONST-1973"], ROOT, env)
        only_shards = glob.glob(os.path.join(only_dir, "Gen", "*.lean"))
        assert [os.path.basename(s) for s in only_shards] == ["pk-acts-02.lean"], only_shards
        txt = open(only_shards[0], encoding="utf-8").read()
        assert "def instr_3 :" in txt and "instr_2" not in txt
        assert not os.path.exists(os.path.join(only_dir, "results"))
        _run(["lake", "env", "lean", only_shards[0]], proj, env)
        ok = True
        print("SELF-TEST PASSED")
    finally:
        if keep:
            print(f"(kept {SELFTEST_DIR})")
        else:
            shutil.rmtree(SELFTEST_DIR, ignore_errors=True)
        after = {p: os.path.exists(os.path.join(ROOT, p)) for p in repo_state}
        assert after == repo_state, f"self-test changed the repository: {repo_state} -> {after}"
        if repo_gen is not None:
            assert sorted(os.listdir(os.path.join(ROOT, "Gen"))) == repo_gen
    return ok


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("mode", nargs="?", choices=["emit"])
    ap.add_argument("--cache", default=os.path.join(ROOT, "src-data", "parse-cache.json"))
    ap.add_argument("--outdir", default=ROOT)
    ap.add_argument("--only", default=None, metavar="CODE")
    ap.add_argument("--shard-weight", type=int, default=SHARD_WEIGHT)
    ap.add_argument("--proof-cost", type=int, default=PROOF_COST,
                    help="max kernel lookup steps per decide +kernel proof chunk")
    ap.add_argument("--heavy-weight", type=int, default=HEAVY_WEIGHT,
                    help="shard weight above which build-all.sh checks the shard alone")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--keep", action="store_true", help="keep the self-test directory")
    a = ap.parse_args()
    if a.self_test:
        sys.exit(0 if self_test(keep=a.keep) else 1)
    if a.mode != "emit":
        ap.error("give a mode (emit) or --self-test")
    emit(load_cache(a.cache), a.outdir, only=a.only, shard_weight=a.shard_weight,
         proof_cost=a.proof_cost, heavy_weight=a.heavy_weight)


if __name__ == "__main__":
    main()
