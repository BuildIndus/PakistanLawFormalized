#!/usr/bin/env python3
"""Generator: src-data/parse-cache.json -> Lean shards + executable results.

Usage:
  python3 tools/generate.py emit                                 # write PkLaw/Index.lean, Gen/*.lean, results/*
  python3 tools/generate.py emit --outdir /tmp/out --only ACT-XLV-1860  # one statute's shard only (separate --outdir required)
  python3 tools/generate.py emit --cache C --outdir D [--shard-weight N] [--proof-cost N] [--heavy-weight N]
  python3 tools/generate.py --self-test [--keep]                 # synthetic fixture, real `lake` build, then cleanup

The cache is produced by tools/parse_corpus.py. --constitution-json supplies
witness positions for cross-citations to the separate Lean Constitution;
--texts supplies quotes for Words proofs. A certificate proves the designation
absent only in the specified quote, not necessarily in the whole document.

Per-statute and cross-target checks retain citation multiplicity and order.
An explicit section citation filters on targetCtx == "body"; a bare subdivision
citation filters on targetCtx == site_ctx. Within that exact context, hints
prefer active sections with a live matching subdivision, then an inactive match,
then no match, with inactive sections considered last. Missing positions use the
relevant list length. External hints use positions in the sorted statuteIndex.

Large ref lists are checked by bounded kernel decisions, joined by an
axiom-free filterMap append lemma. Asynchronous elaboration is disabled and
large shards are scheduled separately by tools/build-all.sh, which verifies all
shards, statute/shard counts against counts.json, and zero axioms on every local
theorem in each shard's Lean environment.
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
from collections import Counter, defaultdict
from pathlib import Path

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

INDEX_CHUNK = 400          # strings per `def` in PkLaw/Index.lean
SECTION_ITEM_BUDGET = 250  # bound each duplicate-subdivision proof's section block
SUBS_CHUNK = 1000          # a single section with more subs than the budget gets its own subs defs
LIST_CHUNK = 200           # defs / refs / expected faults per helper `def`
SHARD_WEIGHT = 80000       # 30*sections + subs + 15*refs + 200 per statute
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


def status_of(s):
    status = s.get("status", "omitted" if as_bool(s.get("omitted")) else "inForce")
    if status not in ("inForce", "omitted", "repealed"):
        raise ValueError(f"unknown section or subdivision status: {status!r}")
    return status


def normalise_statute(raw):
    st = dict(raw)
    st["code"] = clean(raw.get("code"))
    st["title"] = clean(raw.get("title"))
    st["year"] = as_nat(raw.get("year"))
    st["act_type"] = clean(raw.get("act_type")) or "unknown"
    st["extraction_status"] = clean(raw.get("extraction_status")) or "unknown"
    st["pages"] = raw.get("pages")
    st["image_only_pages"] = as_nat(raw.get("image_only_pages", 0))
    secs = []
    for s in raw.get("sections") or []:
        secs.append({
            "ctx": clean(s.get("ctx")) or "body",
            "label": clean(s.get("label")),
            "status": status_of(s),
            "omitted": status_of(s) != "inForce",
            "synthesized_from_toc": as_bool(s.get("synthesized_from_toc", False)),
            "subs": [{"path": clean(x["path"]), "status": status_of(x)} if isinstance(x, dict)
                     else {"path": clean(x), "status": "inForce"} for x in (s.get("subs") or [])],
        })
    st["sections"] = secs
    st["defs"] = [clean(d) for d in (raw.get("defs") or [])]
    st["contents_sections"] = [clean(x).strip() for x in (raw.get("contents_sections") or [])]
    st["internalRefs"] = [{
        "site": clean(r.get("site")), "target": clean(r.get("target")),
        "target_sub": clean(r.get("target_sub")), "ref_kind": clean(r.get("ref_kind")) or "section",
        "raw": clean(r.get("raw")), "context": clean(r.get("context")),
    } for r in (raw.get("internalRefs") or [])]
    st["externalRefs"] = [{
        "site": clean(r.get("site")),
        "target_code": clean(r.get("target_code")),
        "target_text": clean(r.get("target_text")),
        "target_section": clean(r.get("target_section")).strip(),
        "target_sub": clean(r.get("target_sub")),
        "resolved": as_bool(r.get("resolved", False)),
        "raw": clean(r.get("raw")), "context": clean(r.get("context")),
    } for r in (raw.get("externalRefs") or [])]
    st["constitutionRefs"] = [{k: clean(r.get(k)) for k in
                              ("site", "target_article", "target_sub", "raw", "context")}
                             for r in raw.get("constitutionRefs", [])]
    st["defRefs"] = [{
        "site": clean(r.get("site")), "target": clean(r.get("target")),
        "context": clean(r.get("context")),
    } for r in (raw.get("defRefs") or [])]
    return st


def load_cache(path):
    with open(path, encoding="utf-8") as f:
        cache = json.load(f)
    if not isinstance(cache, dict) or not isinstance(cache.get("statutes"), list):
        raise ValueError(f"invalid parse cache schema in {path}: expected JSON object with 'statutes' list")
    statutes = [normalise_statute(s) for s in cache["statutes"]]
    if not statutes:
        raise ValueError(f"empty statutes list in {path}; refusing to overwrite generated artifacts")
    summary = cache.get("summary")
    if isinstance(summary, dict) and "parsed_statutes" in summary:
        if len(statutes) != summary["parsed_statutes"]:
            raise ValueError(
                f"parse cache count mismatch in {path}: {len(statutes)} statutes != summary.parsed_statutes ({summary['parsed_statutes']})"
            )
        if summary.get("error", 0) != 0:
            raise ValueError(f"parse cache {path} reports {summary['error']} extraction error(s)")
    dup = [c for c, n in Counter(s["code"] for s in statutes).items() if n > 1]
    assert not dup, f"duplicate statute codes in {path}: {dup[:20]}"
    assert all(s["code"] for s in statutes), "statute with empty code"
    return statutes


# ---------------- witness positions ----------------

def site_ctx(site):
    return site.split(":", 1)[0] if ":" in site else "body"


def is_index_resolved(ref, index_pos):
    return ref["resolved"] and ref["target_code"] in index_pos


def witnessed(secs, site, label, sub, kind):
    target_ctx = "body" if kind in ("section", "section_sub") else site_ctx(site)
    def rank(p):
        s = secs[p]
        if s["omitted"]:
            return 3
        if sub:
            return min((int(u["status"] != "inForce") for u in s["subs"] if u["path"] == sub), default=2)
        return 0
    p = min((i for i, s in enumerate(secs) if s["ctx"] == target_ctx and s["label"] == label),
            key=rank, default=len(secs))
    us = secs[p]["subs"] if p < len(secs) else []
    q = min((j for j, u in enumerate(us) if u["path"] == sub),
            key=lambda j: us[j]["status"] != "inForce", default=len(us))
    return site, label, sub, p, q, target_ctx


def witnesses(st, index, index_pos):
    secs = st["sections"]
    int_t = [witnessed(secs, r["site"], r["target"], r["target_sub"], r["ref_kind"])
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


def pinpoint_fault(sections, ref):
    _, label, sub, p, q, target_ctx = ref
    matching = [s for s in sections if (not target_ctx or s["ctx"] == target_ctx) and s["label"] == label]
    active = [s for s in matching if not s["omitted"]]
    if not active:
        return "omitted_sec" if matching else "missing_sec"
    if sub:
        us = [u for s in active for u in s["subs"] if u["path"] == sub]
        if not us:
            return "missing_sub"
        if all(u["status"] != "inForce" for u in us):
            return "omitted_sub"
    return None


def sim_external(index, ext_t):
    codes = set(index)
    return [k for k, (_s, target, pos) in enumerate(ext_t) if target not in codes]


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


def lean_triples(xs):
    return "[" + ", ".join("(%s, %s, %d)" % (lean_str(a), lean_str(b), n) for a, b, n in xs) + "]"


def lean_list(xs, render):
    return "[" + ", ".join(render(x) for x in xs) + "]"


def lean_item(x):
    if isinstance(x, tuple):
        return "(" + ", ".join(map(lean_item, x)) + ")"
    return lean_str(x) if isinstance(x, str) else str(x)


def lean_refs(xs):
    return lean_list(xs, lambda t: "⟨" + ", ".join(map(lean_item, t)) + "⟩")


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
        w = sum(x + 1 for x in t if isinstance(x, int))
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
private theorem appEq {α : Type} {a b c d : List α} (h₁ : a = c) (h₂ : b = d) :
    a ++ b = c ++ d := h₁ ▸ h₂ ▸ rfl

private theorem appAssoc {α : Type} : ∀ a b c : List α, (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: xs, b, c => congrArg (x :: ·) (appAssoc xs b c)

private theorem flatAppend {α β : Type} (f : α → List β) :
    ∀ a b : List α, (a ++ b).flatMap f = a.flatMap f ++ b.flatMap f
  | [], _ => rfl
  | x :: xs, b => (congrArg (f x ++ ·) (flatAppend f xs b)).trans (appAssoc _ _ _).symm

private theorem splitDupSub (a b : List Section) :
    duplicateSubPaths ⟨"", "", 0, a ++ b, [], [], [], []⟩ =
    duplicateSubPaths ⟨"", "", 0, a, [], [], [], []⟩ ++
    duplicateSubPaths ⟨"", "", 0, b, [], [], [], []⟩ := flatAppend _ a b

private theorem splitExternal (idx : List String) (tree : Trees.StrTree) (i : Instr) (a b : List (String × String × Nat))
    (h : i.externalRefs = a ++ b) :
    externalFaults idx tree i = externalFaults idx tree ⟨"", "", 0, [], [], [], a, []⟩ ++
      externalFaults idx tree ⟨"", "", 0, [], [], [], b, []⟩ := by
  unfold externalFaults; rw [h]; exact PkLaw.filterMap_append _ a b

private theorem splitDefRefs (i : Instr) (D : List String) (a b : List (String × String × Nat))
    (hd : i.defs = D) (h : i.defRefs = a ++ b) :
    defRefFaults i = defRefFaults ⟨"", "", 0, [], D, [], [], a⟩ ++
      defRefFaults ⟨"", "", 0, [], D, [], [], b⟩ := by
  subst hd; unfold defRefFaults; rw [h]; exact PkLaw.filterMap_append _ a b
"""

PINPOINTS = {
    "missing_sec": ("MissingSection", "missing_section", "missingSections"),
    "omitted_sec": ("OmittedSection", "omitted_section", "omittedSections"),
    "missing_sub": ("MissingSub", "missing_sub", "missingSubs"),
    "omitted_sub": ("OmittedSub", "omitted_sub", "omittedSubs"),
}
for suffix, _, _ in PINPOINTS.values():
    fn = "internal" + suffix + "Faults"
    SHARD_LEMMAS += f"""
private theorem split{suffix} (i : Instr) (S : List Section) (a b : List InternalRef)
    (hs : i.sections = S) (h : i.internalRefs = a ++ b) :
    {fn} i = {fn} ⟨"", "", 0, S, [], a, [], []⟩ ++
      {fn} ⟨"", "", 0, S, [], b, [], []⟩ := by
  subst hs; unfold {fn}; rw [h]; exact PkLaw.filterMap_append _ a b
"""


def lean_sections(lines, S, sections):
    sec_chunks, cur, cur_items = [], [], 0
    def lean_subs(us):
        return lean_list(us, lambda u: f'⟨{lean_str(u["path"])}, .{u["status"]}⟩')
    for si, s in enumerate(sections):
        if len(s["subs"]) > SECTION_ITEM_BUDGET:
            subs_expr = chunked(lines, f"{S}_s{si}_subs", s["subs"], lean_subs,
                                "List SubEntry", SUBS_CHUNK)
            w = SECTION_ITEM_BUDGET
        else:
            subs_expr = lean_subs(s["subs"])
            w = 1 + len(s["subs"])
        item = "⟨%s, %s, .%s, %s⟩" % (
            lean_str(s["ctx"]), lean_str(s["label"]), s["status"], subs_expr)
        if cur and cur_items + w > SECTION_ITEM_BUDGET:
            sec_chunks.append(cur)
            cur, cur_items = [], 0
        cur.append(item)
        cur_items += w
    if cur:
        sec_chunks.append(cur)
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
    if len(sec_chunks) > 1:
        return [(name, len(ch)) for name, ch in zip(names, sec_chunks)]
    return [(S, len(sections))]


def lean_statute(st, n, int_t, ext_t, def_t, fault_idx, structure, budget):
    lines = []
    S, D = f"instr_{n}_sections", f"instr_{n}_defs"
    sec_parts = lean_sections(lines, S, st["sections"])
    defs_expr = chunked(lines, D, st["defs"], lean_str_list, "List String")
    lines.append(f"def {D} : List String :=\n  {defs_expr}")

    chunks = {}
    for field, trip in (("internalRefs", int_t), ("externalRefs", ext_t), ("defRefs", def_t)):
        cs = ref_chunks(trip, budget)
        chunks[field] = cs
        nm = f"instr_{n}_{field}"
        typ, render = ("List InternalRef", lean_refs) if field == "internalRefs" else (TRIPLES, lean_triples)
        if len(cs) <= 1:
            expr = render(cs[0] if cs else [])
        else:
            names = []
            for ci, ch in enumerate(cs):
                lines.append(f"def {nm}_{ci} : {typ} :=\n  {render(ch)}")
                names.append(f"{nm}_{ci}")
            expr = join_right(names)
        lines.append(f"def {nm} : {typ} :=\n  {expr}")
    lines.append(
        "def instr_%d : Instr :=\n  { code := %s,\n    title := %s,\n    year := %d,\n"
        "    sections := %s,\n    defs := %s,\n    internalRefs := instr_%d_internalRefs,\n"
        "    externalRefs := instr_%d_externalRefs,\n    defRefs := instr_%d_defRefs }"
        % (n, lean_str(st["code"]), lean_str(st["title"]), st["year"], S, D, n, n, n))

    kinds = [(kind, "internalRefs", f"internal{suffix}Faults",
         lambda r: f'⟨"", "", 0, {S}, [], {r}, [], []⟩',
         lambda v, a, b, sf=suffix: f"split{sf} {v} {S} {a} ({b}) rfl rfl")
             for kind, (suffix, _, _) in PINPOINTS.items()] + [
        ("external", "externalRefs", "externalFaults statuteIndex statuteIndexTree",
         lambda r: f'⟨"", "", 0, [], [], [], {r}, []⟩',
         lambda v, a, b: f"splitExternal statuteIndex statuteIndexTree {v} {a} ({b}) rfl"),
        ("defrefs", "defRefs", "defRefFaults",
         lambda r: f'⟨"", "", 0, [], {D}, [], [], {r}⟩',
         lambda v, a, b: f"splitDefRefs {v} {D} {a} ({b}) rfl rfl"),
    ]
    for kind, field, fn, view, split in kinds:
        trip = {"internalRefs": int_t, "externalRefs": ext_t, "defRefs": def_t}[field]
        bad = set(fault_idx[kind])
        cs = chunks[field]
        thm = f"instr_{n}_{kind}"
        arity = 3 if kind.endswith("_sub") else 2
        typ = "List (" + " × ".join(["String"] * arity) + ")"
        render = lambda ts: lean_list(ts, lean_item)
        if len(cs) <= 1:
            exp = [t[:arity] for k, t in enumerate(trip) if k in bad]
            lines.append(f"theorem {thm} : {fn} instr_{n} = {render(exp)} := by decide +kernel")
            continue
        base, exp_names, chunk_names = 0, [], []
        for ci, ch in enumerate(cs):
            exp = [t[:arity] for k, t in enumerate(ch) if base + k in bad]
            base += len(ch)
            en = f"{thm}_expected_{ci}"
            lines.append(f"def {en} : {typ} :=\n  {render(exp)}")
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
    for kind, fn, typ, xs in zip(("dup_secs", "dup_subs", "body_gaps"),
                                  ("duplicateSectionKeys", "duplicateSubPaths", "bodySectionGaps"),
                                  ("List String", PAIRS, "List Nat"), structure):
        if kind == "dup_subs" and len(sec_parts) > 1:
            ns = [nm for nm, size in sec_parts]
            start, expected = 0, []
            th = f"instr_{n}_{kind}"
            for j, (nm, size) in enumerate(sec_parts):
                part = st["sections"][start:start+size]
                start += size
                en = f"{th}_expected_{j}"
                exp = lean_list(structural_faults(part)[1], lean_item)
                lines.append(f"def {en} : {PAIRS} := {exp}")
                expected.append(en)
                lines.append(f'theorem {th}_{j} : duplicateSubPaths ⟨"", "", 0, {nm}, [], [], [], []⟩ '
                             f'= {en} := by decide +kernel')
            proof = f"{th}_{len(ns)-1}"
            for j in reversed(range(len(ns)-1)):
                proof = (f"((splitDupSub {ns[j]} ({join_right(ns[j+1:])})).trans "
                         f"(appEq {th}_{j} {proof}))")
            lines.append(f"theorem {th} : duplicateSubPaths instr_{n} = {join_right(expected)} := {proof}")
            continue
        exp = chunked(lines, f"instr_{n}_{kind}_values", xs,
                      lambda ys: lean_list(ys, lean_item), typ)
        lines.append(f"theorem instr_{n}_{kind} : {fn} instr_{n} = {exp} := by decide +kernel")
    return lines


def write_index(outdir, index):
    os.makedirs(os.path.join(outdir, "PkLaw"), exist_ok=True)
    out = ["import PkLaw.Trees", "/-! Generated by tools/generate.py from src-data/parse-cache.json.",
           "    The federal statute index: `statuteIndex` lists every instrument",
           "    code in sorted code-point order matching `statuteIndexTree.toList`.",
           "    Do not edit by hand. -/",
           "", "namespace PkLaw", "set_option Elab.async false", "set_option maxRecDepth 20000",
           "set_option maxHeartbeats 0", ""]
    chunks = [index[i:i + INDEX_CHUNK] for i in range(0, len(index), INDEX_CHUNK)]
    names = []
    for ci, ch in enumerate(chunks):
        out.append(f"def statuteIndexPart{ci} : List String :=\n  {lean_str_list(ch)}\n")
        names.append(f"statuteIndexPart{ci}")
    out.append(f"def statuteIndex : List String :=\n  {join_right(names)}\n")
    def bst(xs):
        if not xs:
            return ".leaf"
        m = len(xs) // 2
        return f"(.node {lean_str(xs[m])} {bst(xs[:m])} {bst(xs[m+1:])})"
    out.append(f"def statuteIndexTree : Trees.StrTree :=\n  {bst(sorted(set(index)))}")
    out.append("theorem statuteIndexTree_isBST : statuteIndexTree.isBST = true := by decide +kernel")
    out.append("theorem statuteIndexTree_toList_eq : statuteIndexTree.toList = statuteIndex := by decide +kernel")
    out.append("theorem statuteIndexTree_mem_iff (k : String) : k ∈ statuteIndexTree.toList ↔ k ∈ statuteIndex := by")
    out.append("  rw [statuteIndexTree_toList_eq]")
    out.append(f"theorem statuteIndexTree_height : statuteIndexTree.height = {len(index).bit_length()} := by decide +kernel")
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
        if len(st["sections"]) >= 600:
            if cur:
                shards.append(cur)
                cur, curw = [], 0
            shards.append([i])
            continue
        if cur and curw + w > limit:
            shards.append(cur)
            cur, curw = [], 0
        cur.append(i)
        curw += w
    if cur:
        shards.append(cur)
    return shards


def duplicates(xs):
    seen = set()
    for x in xs:
        if x in seen:
            yield x
        seen.add(x)


def structural_faults(sections):
    keys = [s["ctx"] + ":" + s["label"] for s in sections]
    ds = []
    for key, s in zip(keys, sections):
        paths = (u["path"] for u in s["subs"])
        numbered = (p for p in paths if (term := p.split("/")[-1]) not in ("", "prov", "expl")
                    and not term.startswith("def:"))
        ds.extend((key, dup) for dup in duplicates(numbered))
    ns = [int(s["label"]) for s in sections if s["ctx"] == "body" and re.fullmatch("[0-9]+", s["label"])]
    gaps = sorted(set(range(2, max(ns))) - set(ns)) if len(ns) >= 2 and max(ns) <= 700 else []
    return list(duplicates(keys)), ds, gaps


def dedupe(xs):
    seen, out = set(), []
    for x in xs:
        if x not in seen:
            seen.add(x)
            out.append(x)
    return out


def contents_audit(st):
    contents = dedupe(x for x in st["contents_sections"] if x)
    # Exclude ToC-inferred chapter-omission placeholders so the CONTENTS checksum
    # remains genuinely independent of the Table of Contents.
    body = dedupe(s["label"] for s in st["sections"]
                  if s["ctx"] == "body" and not s.get("synthesized_from_toc"))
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


_WHITESPACE = (" \t\r\n\v\f\u0085\u00a0"
               "\u2000\u2001\u2002\u2003\u2004\u2005\u2006\u2007\u2008\u2009\u200a"
               "\u2028\u2029\u202f\u3000")
_CANDIDATE_FIELDS = (
    "fault_source", "source_code", "site", "target_code", "target_section",
    "target_sub", "kind", "missing_desig",
)
_AUDIT_FIELDS = ("cert_id", *_CANDIDATE_FIELDS, "quote_scope", "window_kind", "status", "quote_chars")
_STATUSES = (
    "kernel_proved_absent",
    "kernel_proved_absent_in_window",
    "text_contains_desig_parser_suspect",
    "no_text",
    "quote_too_long_skipped",
)


def _at_boundary(needles: tuple[str, ...], text: str) -> bool:
    # Mirrors PkLaw/Words.lean whitespace boundaries (ASCII + NBSP, NEL, Unicode spaces, line/para sep).
    for needle in needles:
        at = text.find(needle)
        while at != -1:
            if at == 0 or text[at - 1] in _WHITESPACE:
                return True
            at = text.find(needle, at + 1)
    return False


def _prints_sub_form(desig: str, text: str) -> bool:
    return (
        f"({desig})" in text
        or f"({desig} " in text
        or _at_boundary((desig + ")",), text)
    )


def prints_sub_desig(desig: str, text: str) -> bool:
    """Mirror PkLaw.Words.printsSubDesig, including single ASCII letter case."""
    return _prints_sub_form(desig, text) or (
        len(desig) == 1
        and ("a" <= desig <= "z" or "A" <= desig <= "Z")
        and _prints_sub_form(desig.swapcase(), text)
    )


def prints_sec_desig(desig: str, text: str) -> bool:
    """Mirror PkLaw.Words.printsSecDesig, including its exact boundaries."""
    return _at_boundary((
        f"{desig}.", f"({desig}).", f"[{desig}.", f"[{desig} .",
        f"[({desig}).", f"*{desig}.", f".{desig}.", f"{desig}:", f"{desig}(1).",
    ), text)


def text_cert_absent(kind: str, desig: str, text: str) -> bool:
    """Mirror PkLaw.Words.TextCert.absent; unrecognized kinds aren't valid."""
    if kind in ("section", "sec"):
        return not prints_sec_desig(desig, text)
    if kind in ("sub", "subdivision"):
        return not prints_sub_desig(desig, text)
    return False


def _sub_quote(texts: dict[str, str], label: str) -> str:
    if ":" in label:
        return texts.get(label, "")
    body_key = f"body:{label}"
    if body_key in texts:
        return texts[body_key]
    matches = [
        text for key, text in texts.items()
        if ":" in key and key.split(":", 1)[1] == label
    ]
    return matches[0] if len(matches) == 1 else ""


def _section_order(label: str) -> tuple[int, str] | None:
    match = re.fullmatch(r"([0-9]+)([A-Za-z]*)", label)
    return (int(match[1]), match[2].upper()) if match else None


def _section_quote(
    texts: dict[str, str], label: str, desig: str, limit: int,
) -> tuple[str, str, str]:
    context, separator, target = label.rpartition(":")
    if not separator:
        context = "body"
    body = texts.get("__body__", "") if context == "body" else ""
    if body.strip() and (len(body) <= limit or prints_sec_desig(desig, body)):
        return "full_body", "full_body", body

    prefix = context + ":"
    blocks = {
        key[len(prefix):]: text
        for key, text in texts.items()
        if key.startswith(prefix) and text.strip()
    }
    if target in blocks:
        text = blocks[target]
        if len(text) <= limit or prints_sec_desig(desig, text):
            return "neighbor_window", "target_block", text

    # The sidecar stores section blocks, not byte spans into the body. Use only
    # the closest numbered headings around the gap, preserving their order.
    order = _section_order(target)
    if order is not None:
        neighbors = sorted(
            (section_order, key, text)
            for key, text in blocks.items()
            if (section_order := _section_order(key)) is not None
        )
        left = next((text for rank, _, text in reversed(neighbors) if rank < order), "")
        right = next((text for rank, _, text in neighbors if rank > order), "")
        # Inspect both complete blocks before slicing, so trimming can't hide
        # a designation that is present in the available neighborhood.
        for text in (left, right):
            if prints_sec_desig(desig, text):
                return "neighbor_window", "neighbor_suspect", text
        if left and right and limit > 1:
            left_count = min(len(left), max((limit - 1) // 2, limit - 1 - len(right)))
            right_count = min(len(right), limit - 1 - left_count)
            if left_count and right_count:
                wkind = "neighbor_truncated" if (left_count < len(left) or right_count < len(right)) else "neighbor_pair"
                return "neighbor_window", wkind, left[-left_count:] + "\n" + right[:right_count]
        if left or right:
            chosen = left if left else right
            wkind = "single_neighbor_truncated" if len(chosen) > limit else "single_neighbor"
            return "neighbor_window", wkind, left[-limit:] if left else right[:limit]

    if body.strip():
        return "full_body", "full_body_too_long", body  # Too long, with no usable numbered neighborhood.
    if target in blocks:
        return "neighbor_window", "target_block_too_long", blocks[target]  # Too long, with no neighbors.
    return "", "", ""


_LEAN_ESCAPES = {'"': r'\"', "\\": r"\\", "\n": r"\n", "\r": r"\r", "\t": r"\t"}


def _lean_string(text: str) -> str:
    return '"' + "".join(
        _LEAN_ESCAPES[ch] if ch in _LEAN_ESCAPES
        else f"\\x{ord(ch):02x}" if ord(ch) < 32 or ord(ch) == 127
        else ch
        for ch in text
    ) + '"'


def _lean_certificate(
    cert_id: str, site: str, desig: str, kind: str, scope: str, quote: str,
) -> str:
    return (
        f"-- Quote scope: {scope}; this theorem checks only the text below.\n"
        f"def {cert_id}_val : PkLaw.Words.TextCert where\n"
        f"  site := {_lean_string(site)}\n"
        f"  missingDesig := {_lean_string(desig)}\n"
        f"  kind := {_lean_string(kind)}\n"
        f"  quote := {_lean_string(quote)}\n\n"
        f"theorem {cert_id} : PkLaw.Words.TextCert.absent {cert_id}_val = true := "
        "by decide +kernel\n\n"
    )


def emit_certificates(
    outdir: str,
    cert_candidates: list[dict],
    texts_map: dict[str, dict[str, str]],
    *,
    max_quote_chars: int = 12000,
    max_certs_per_shard: int = 120,
) -> dict:
    """Write a CSV row per candidate and Lean proofs for accepted quotes.

    Count quote length in Unicode characters, before Lean literal escaping.
    Non-emitted rows still record the size of the quote considered, if any.
    """
    if max_quote_chars < 1 or max_certs_per_shard < 1:
        raise ValueError("Certificate quote and shard limits must be positive")

    rows, proofs = [], []
    counts = dict.fromkeys(_STATUSES, 0)
    for number, candidate in enumerate(cert_candidates, 1):
        row = {field: candidate[field] for field in _CANDIDATE_FIELDS}
        kind, label, desig = (row[key] for key in ("kind", "target_section", "missing_desig"))
        texts = texts_map.get(row["target_code"], {})
        if not desig:
            raise ValueError(f"Empty certificate designation at candidate {number}")
        if kind == "sub":
            scope, wkind, quote = "full_section", "full_section", _sub_quote(texts, label)
        elif kind == "section":
            scope, wkind, quote = _section_quote(texts, label, desig, max_quote_chars)
        else:
            raise ValueError(f"Unknown kind {kind!r} at certificate candidate {number}")

        cert_id = f"cert_{number}"
        if not quote.strip():
            status, scope, wkind, quote = "no_text", "", "", ""
        elif not text_cert_absent(kind, desig, quote):
            status = "text_contains_desig_parser_suspect"
        elif len(quote) > max_quote_chars:
            status = "quote_too_long_skipped"
        else:
            status = "kernel_proved_absent_in_window" if scope == "neighbor_window" else "kernel_proved_absent"
            theorem = _lean_certificate(cert_id, row["site"], desig, kind, scope, quote)
            proofs.append((len(quote), theorem))
        rows.append(dict(row, cert_id=cert_id, quote_scope=scope, window_kind=wkind, status=status, quote_chars=len(quote)))
        counts[status] += 1

    gen_dir, res_dir = Path(outdir) / "Gen", Path(outdir) / "results"
    gen_dir.mkdir(parents=True, exist_ok=True)
    res_dir.mkdir(parents=True, exist_ok=True)
    shard_count = (len(proofs) + max_certs_per_shard - 1) // max_certs_per_shard
    shard_names = set()
    if not proofs and texts_map:
        name = "pk-certificates.lean"
        shard_names.add(name)
        (gen_dir/name).write_text("-- shard-weight: 0 heavy=false\nimport PkLaw.Words\n"
                                  "-- No provable text candidates; see results/certificates-audit.csv.\n")
        shard_count = 1
    for index, offset in enumerate(range(0, len(proofs), max_certs_per_shard), 1):
        batch = proofs[offset:offset + max_certs_per_shard]
        suffix = f"-{index:0{max(2, len(str(shard_count)))}d}" if shard_count > 1 else ""
        name = f"pk-certificates{suffix}.lean"
        shard_names.add(name)
        weight = sum(chars for chars, _ in batch)
        depth = max(8192, 2 * max(chars for chars, _ in batch) + 1024)
        header = (
            f"-- shard-weight: {weight} heavy={'true' if weight > HEAVY_WEIGHT else 'false'}\n"
            "-- Generated printed-text certificates. Do not edit by hand.\n"
            "import PkLaw.Words\n\n"
            "set_option Elab.async false\n"
            f"set_option maxRecDepth {depth}\n"
            "set_option maxHeartbeats 0\n\n"
            "namespace PkLaw.Gen\n\n"
        )
        (gen_dir / name).write_text(
            header + "".join(theorem for _, theorem in batch) + "end PkLaw.Gen\n",
            encoding="utf-8",
        )

    # A rerun can change the shard count or produce no proofs at all.
    for path in gen_dir.glob("pk-certificates*.lean"):
        if path.name not in shard_names and re.fullmatch(r"pk-certificates(?:-[0-9]+)?\.lean", path.name):
            path.unlink()
    with (res_dir / "certificates-audit.csv").open("w", encoding="utf-8", newline="") as csvfile:
        writer = csv.DictWriter(csvfile, fieldnames=_AUDIT_FIELDS, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    return {"total_candidates": len(rows), **counts, "cert_shards": shard_count}


def cert_candidate(source, code, site, target, section, sub="", *, ctx=""):
    desig = sub.split("/")[-1] if sub else section
    # Never emit vacuous Words certificates for synthetic unnumbered markers like "prov" / "expl" / "def:..."
    if sub and (desig in ("", "prov", "expl") or desig.startswith("def:")):
        return None
    return dict(fault_source=source, source_code=code, site=site, target_code=target,
                target_section=f"{ctx}:{section}" if ctx else section, target_sub=sub,
                kind="sub" if sub else "section", missing_desig=desig)


def cross_targets(statutes, constitution):
    by_code = {s["code"]: s for s in statutes}
    grouped = defaultdict(list)
    for s in statutes:
        for r in s["externalRefs"]:
            if r["resolved"] and r["target_code"] in by_code and r["target_section"]:
                tgt = by_code[r["target_code"]]
                # Do not treat 0-section repeal notices or unavailable stubs (e.g. ACT-I-1944)
                # as missing-section cross-statute targets.
                if tgt["extraction_status"] == "native_text" and tgt["sections"]:
                    grouped[r["target_code"]].append((s, r["target_section"], r))
        for r in s["constitutionRefs"]:
            grouped["CONST-1973"].append((s, r["target_article"], r))
    for code, citations in grouped.items():
        if code == "CONST-1973":
            if constitution is None:
                raise ValueError("Constitution citations need --constitution-json for the formalized Article positions")
            target = normalise_statute({**constitution["instrument"], "sections": constitution["sections"]})
            if target["code"] != code:
                raise ValueError("Constitution sidecar does not describe CONST-1973")
        else:
            target = by_code[code]
        yield target, citations


def emit_cross(statutes, constitution, gen_dir, budget, rows, totals, candidates, limit):
    groups = list(cross_targets(statutes, constitution))
    batches, batch, w = [], [], 0
    for target, cites in groups:
        cost = 30 * len(target["sections"]) + sum(len(s["subs"]) for s in target["sections"]) + 20 * len(cites)
        if batch and w + cost > limit:
            batches.append((w, batch))
            w, batch = 0, []
        batch.append((target, cites))
        w += cost
    batches.append((w, batch))
    paths = []
    for shard, (weight_, groups_) in enumerate(batches, 1):
        name = "pk-cross-refs" if len(batches) == 1 else f"pk-cross-{shard:02d}"
        lines = [f"-- shard-weight: {weight_} heavy={'true' if weight_ > limit or any(t['code'] == 'CONST-1973' for t,_ in groups_) else 'false'}",
                 "import PkLaw.Basic"]
        if any(t["code"] == "CONST-1973" for t, _ in groups_):
            lines.append("import PkLaw.Constitution")
        lines += ["set_option Elab.async false", "set_option maxHeartbeats 0",
                  "set_option maxRecDepth 20000", f"namespace PkLaw.Gen.Cross{shard}"]
        lines.append("private theorem appEq {a b c d : List α} (h : a = c) (k : b = d) : "
                     "a ++ b = c ++ d := h ▸ k ▸ rfl")
        for sfx, _, _ in PINPOINTS.values():
            fn = "cross" + sfx + "Faults"
            lines.append(f"private theorem split{sfx} (t : TargetDoc) (a b : List CrossRef) :\n"
                         f"  {fn} t (a ++ b) = {fn} t a ++ {fn} t b := PkLaw.filterMap_append _ a b")
        for i, (target, citations) in enumerate(groups_):
            code, secs = target["code"], target["sections"]
            const = code == "CONST-1973"
            doc, refs = f"target_{i}", f"refs_{i}"
            if const:
                lines.append(f"def {doc} : TargetDoc := ⟨constitution1973.code, constitution1973.sections⟩")
            else:
                lean_sections(lines, doc + "_sections", secs)
                lines.append(f"def {doc} : TargetDoc := ⟨{lean_str(code)}, {doc}_sections⟩")
            tuples, kinds = [], []
            for s, label, r in citations:
                site, sub = r["site"], r["target_sub"]
                wit = witnessed(secs, site, label, sub, kind="section_sub")
                tuples.append((s["code"], site, code, label, sub, wit[3], wit[4], wit[5]))
                kind = pinpoint_fault(secs, wit)
                kinds.append(kind)
                totals["constitutionChecked" if const else "crossChecked"] += 1
                if kind is None:
                    continue
                suffix, name_, count_key = PINPOINTS[kind]
                if const:
                    suffix = suffix.replace("Section", "Article")
                totals[("const" if const else "cross") + suffix + "s"] += 1
                rows.append([s["code"], s["title"], site, code, target["title"], label, name_,
                             r["raw"], r["context"], sub])
                if kind in ("missing_sec", "missing_sub"):
                    ctx = secs[wit[3]]["ctx"] if kind == "missing_sub" else ""
                    cand = cert_candidate("cross_" + kind, s["code"],
                                          site, code, label, sub if ctx else "", ctx=ctx)
                    if cand is not None:
                        candidates.append(cand)
            chunks = ref_chunks(tuples, budget)
            ns = []
            for j, ch in enumerate(chunks):
                nm = f"{refs}_{j}"
                lines.append(f"def {nm} : List CrossRef := {lean_refs(ch)}")
                ns.append(nm)
            lines.append(f"def {refs} : List CrossRef := {join_right(ns)}")
            for kind, (sfx, _, _) in PINPOINTS.items():
                fn = "cross" + sfx + "Faults"
                th = f"{doc}_{kind}"
                names, start = [], 0
                for j, ch in enumerate(chunks):
                    exp = [(x[0], x[1], *x[3:5 if kind.endswith('sub') else 4])
                           for k, x in enumerate(ch) if kinds[start+k] == kind]
                    start += len(ch)
                    typ = "List (" + " × ".join(["String"] * (4 if kind.endswith("sub") else 3)) + ")"
                    en = f"{th}_expected_{j}"
                    lines.append(f"def {en} : {typ} := {lean_list(exp, lean_item)}")
                    names.append(en)
                    lines.append(f"theorem {th}_{j} : {fn} {doc} {ns[j]} = {en} := by decide +kernel")
                proof = f"{th}_{len(ns)-1}"
                for j in reversed(range(len(ns)-1)):
                    rest = join_right(ns[j+1:])
                    proof = (f"((split{sfx} {doc} {ns[j]} ({rest})).trans "
                             f"(appEq {th}_{j} {proof}))")
                lines.append(f"theorem {th} : {fn} {doc} {refs} = {join_right(names)} := {proof}")
        lines.append(f"end PkLaw.Gen.Cross{shard}")
        p = Path(gen_dir, name + ".lean")
        p.write_text("\n".join(lines) + "\n", encoding="utf-8")
        paths.append(str(p))
    return paths


def emit(statutes, outdir, only=None, shard_weight=SHARD_WEIGHT, proof_cost=PROOF_COST,
         heavy_weight=HEAVY_WEIGHT, quiet=False, texts=None, constitution=None):
    index = sorted(st["code"] for st in statutes)
    index_pos = {c: i for i, c in enumerate(index)}
    statute_pos = {st["code"]: i for i, st in enumerate(statutes)}
    if only is not None:
        if only not in statute_pos:
            raise SystemExit(f"--only {only}: no such statute code in the cache")
        if os.path.abspath(outdir) == os.path.abspath(ROOT):
            raise SystemExit("--only requires a separate --outdir so production Gen/ shards are not overwritten")
    gen_dir = os.path.join(outdir, "Gen")
    res_dir = os.path.join(outdir, "results")
    os.makedirs(gen_dir, exist_ok=True)
    write_index(outdir, index)
    if only is None:
        for pattern in ("pk-acts-*.lean", "pk-cross-*.lean", "pk-certificates*.lean"):
            for old in glob.glob(os.path.join(gen_dir, pattern)):
                os.remove(old)

    shards = pack_shards(statutes, shard_weight)
    rows = defaultdict(list)
    candidates = []
    totals = Counter()
    written = []
    for si, members in enumerate(shards, 1):
        if only is not None and statute_pos[only] not in members:
            continue
        name = shard_name(si, len(shards))
        emit_members = [statute_pos[only]] if only is not None else members
        sw = sum(weight(statutes[i]) for i in emit_members)
        heavy = "true" if sw > heavy_weight or any(len(statutes[i]["sections"]) >= 600
                                                   for i in emit_members) else "false"
        # Line 1 is machine-read by tools/build-all.sh (heavy shards run alone).
        out = [f"-- shard-weight: {sw} heavy={heavy}",
               f"-- Generated shard {name} by tools/generate.py from src-data/parse-cache.json.",
               "-- Do not edit by hand.",
               "-- Instruments: " + ", ".join(esc(statutes[i]["code"]) for i in emit_members),
               "import PkLaw.Basic", "import PkLaw.Index", "",
               "set_option maxRecDepth 20000", "set_option maxHeartbeats 0",
               # Without this, Lean checks the theorems of a file in parallel
               # and the kernel memory of every proof chunk is live at once.
               "set_option Elab.async false", "",
               "namespace PkLaw.Gen", "", "open PkLaw", "", SHARD_LEMMAS]
        for i in emit_members:
            st = statutes[i]
            n = i + 1
            int_t, ext_t, def_t = witnesses(st, index, index_pos)
            fault_idx = defaultdict(list)
            for k, t in enumerate(int_t):
                fault_idx[pinpoint_fault(st["sections"], t)].append(k)
            fi, fo = fault_idx["missing_sec"], fault_idx["omitted_sec"]
            fe = sim_external(index, ext_t)
            fd = sim_defrefs(st, def_t)
            # Invariant: external faults are exactly the refs not resolved in the index.
            assert fe == [k for k, r in enumerate(st["externalRefs"])
                          if not is_index_resolved(r, index_pos)], st["code"]
            fault_idx.update(external=fe, defrefs=fd)
            structure = structural_faults(st["sections"])
            out.append(f"-- {esc(st['code'])}: {esc(st['title'])}")
            out += lean_statute(st, n, int_t, ext_t, def_t, fault_idx, structure, proof_cost)
            out.append("")

            code, title = st["code"], st["title"]
            ir, er, dr = st["internalRefs"], st["externalRefs"], st["defRefs"]
            for k in fi:
                rows["internal"].append([code, title, ir[k]["site"], ir[k]["target"],
                                         ir[k]["raw"], ir[k]["context"]])
                cand = cert_candidate("internal_missing_sec", code, ir[k]["site"], code, ir[k]["target"])
                if cand is not None:
                    candidates.append(cand)
            for k in fo:
                rows["omitted"].append([code, title, ir[k]["site"], ir[k]["target"],
                                        ir[k]["raw"], ir[k]["context"]])
            for kind in ("missing_sub", "omitted_sub"):
                for k in fault_idx[kind]:
                    r = ir[k]
                    site, label, sub, p, q, target_ctx = int_t[k]
                    sec = st["sections"][p]
                    rows["subs"].append([code, title, site, label, sub, r["ref_kind"], kind,
                                         r["raw"], r["context"], sec["ctx"],
                                         "" if kind == "missing_sub" else sec["subs"][q]["status"]])
                    if kind == "missing_sub":
                        cand = cert_candidate("internal_missing_sub", code, site, code,
                                              label, sub, ctx=sec["ctx"])
                        if cand is not None:
                            candidates.append(cand)
            for kind, (_, _, ck) in PINPOINTS.items():
                totals[ck] += len(fault_idx[kind])
            for k in fe:
                rows["external"].append([code, title, er[k]["site"], er[k]["target_text"],
                                         er[k]["target_section"], er[k]["raw"], er[k]["context"]])
            for k in fd:
                rows["defRefs"].append([code, title, dr[k]["site"], dr[k]["target"],
                                        dr[k]["context"]])
            ds, us, gaps = structure
            for key, repeats in Counter(ds).items():
                rows["dups"].append([code, title, key, repeats + 1])
            totals["duplicateSections"] += len(ds)
            rows["dup_subs"].extend([code, title, key, sub] for key, sub in us)
            for gap in gaps:
                rows["gaps"].append([code, title, gap])
                cand = cert_candidate("body_gap", code, "body", code, str(gap))
                if cand is not None:
                    candidates.append(cand)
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
                                       st["image_only_pages"], st["extraction_status"], len(st["sections"]), n_om])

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
    certs = Counter()
    if only is None:
        os.makedirs(res_dir, exist_ok=True)
        written.extend(emit_cross(statutes, constitution, gen_dir, proof_cost, rows["cross"],
                                  totals, candidates, shard_weight))
        # Sidecars are keyed by ctx:label, not by occurrence. They cannot
        # certify a subdivision of a duplicated section key.
        safe_texts = {k: dict(v) for k, v in (texts or {}).items()}
        for code, _, key, _ in rows["dups"]:
            safe_texts.get(code, {}).pop(key, None)
        if texts is not None and constitution and "sections" in constitution:
            ctexts = safe_texts.setdefault("CONST-1973", {})
            for sec in constitution["sections"]:
                if sec.get("text"):
                    ctexts[sec["ctx"] + ":" + sec["label"]] = sec["text"]
            for key in duplicates(s["ctx"] + ":" + s["label"] for s in constitution["sections"]):
                ctexts.pop(key, None)
        certs.update(emit_certificates(outdir, candidates, safe_texts))
        written.extend(sorted(glob.glob(os.path.join(gen_dir, "pk-certificates*.lean"))))
    audited = totals["contentsAudited"]
    kernel = {ck: totals[ck] for _, _, ck in PINPOINTS.values()}
    for prefix in ("cross", "const"):
        for sfx, _, _ in PINPOINTS.values():
            ck = prefix + (sfx.replace("Section", "Article") if prefix == "const" else sfx) + "s"
            kernel[ck] = totals[ck]
    kernel.update(external=totals["k:external"], defRefs=totals["k:defRefs"],
                  duplicateSections=totals["duplicateSections"], duplicateSubs=len(rows["dup_subs"]),
                  bodySectionGaps=len(rows["gaps"]),
                  wordsCertsProved=certs["kernel_proved_absent"] + certs["kernel_proved_absent_in_window"],
                  wordsCertsSuspect=certs["text_contains_desig_parser_suspect"])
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
        "kernelFaults": {**kernel, "internal": totals["k:internal"],
                         "omittedRefs": totals["k:omitted"],
                         "external": totals["k:external"],
                         "defRefs": totals["k:defRefs"]},
        "certificateAudit": dict(certs),
        "executableChecks": {
            "duplicates": len(rows["dups"]),
            "crossStatuteSectionFaults": totals["crossMissingSections"] + totals["crossOmittedSections"],
            "crossStatuteSectionBreakdown": {
                "checked": totals["crossChecked"],
                "missing_section": totals["crossMissingSections"],
                "omitted_section": totals["crossOmittedSections"]},
            "constitutionChecked": totals["constitutionChecked"],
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
        write_csv(rp("faults-subdivisions.csv"),
                  ["source_code", "source_title", "site", "target_section", "target_sub", "ref_kind",
                   "fault_kind", "raw", "context", "target_ctx", "target_status"], rows["subs"])
        write_csv(rp("faults-external.csv"),
                  ["source_code", "source_title", "site", "target_text", "target_section", "raw", "context"],
                  rows["external"])
        write_csv(rp("faults-defRefs.csv"),
                  ["source_code", "source_title", "site", "target", "context"], rows["defRefs"])
        write_csv(rp("faults-cross-section.csv"),
                  ["source_code", "source_title", "site", "target_code", "target_title",
                   "target_section", "fault_kind", "raw", "context", "target_sub"], rows["cross"])
        write_csv(rp("duplicates.csv"), ["source_code", "source_title", "ctx_label", "count"], rows["dups"])
        write_csv(rp("duplicate-subs.csv"), ["source_code", "source_title", "ctx_label", "target_sub"],
                  rows["dup_subs"])
        write_csv(rp("section-gaps.csv"), ["source_code", "source_title", "target_section"], rows["gaps"])
        write_csv(rp("contents-audit.csv"),
                  ["code", "title", "contents_count", "parsed_body_count", "matched_count",
                   "missing_from_body", "extra_in_body", "recall"], rows["contents"])
        write_csv(rp("extraction-audit.csv"),
                  ["code", "title", "pages", "image_only_pages", "extraction_status", "sections_count", "omitted_count"],
                  rows["extraction"])
    elif not quiet:
        print(f"--only {only}: wrote {written[0]} (results/ not written in --only mode)",
              file=sys.stderr)
    if not quiet:
        print(json.dumps(counts, indent=1, ensure_ascii=False))
    return counts, written


# ---------------- self-test ----------------

SELFTEST_DIR = "/tmp/pklaw-p2-gen-selftest/selftest"


def self_test(keep=False):
    """Exercise the public CLI, a real Lake build, axiom reports and deliberate lies."""
    import tempfile
    base = Path(SELFTEST_DIR)
    base.mkdir(parents=True, exist_ok=True)
    project = Path(tempfile.mkdtemp(dir=base))
    env = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin:") + os.environ.get("PATH", ""))
    def run(args, success=True):
        p = subprocess.run(args, cwd=project, env=env, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if (p.returncode == 0) != success:
            raise AssertionError(f"{args}: exit {p.returncode}\n{p.stdout[-6000:]}")
        return p.stdout
    def dump(name, data):
        (project / name).write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
    def sec(label, *subs, ctx="body", status="inForce"):
        return dict(ctx=ctx, label=label, status=status, omitted=status!="inForce",
                    subs=[dict(path=p, status=s) for p,s in subs])
    def ref(label, sub="", site="body:1", kind=None):
        return dict(site=site, target=label, target_sub=sub, ref_kind=kind or ("section_sub" if sub else "section"),
                    raw="section " + label, context='text, "quoted"\nline')
    def ext(code, label, sub="", ok=True):
        return dict(site="sch1:1", target_code=code if ok else "", target_text=code,
                    target_section=label, target_sub=sub, raw="article", context="ctx", resolved=ok)
    try:
        (project / "PkLaw").mkdir()
        (project / "tools").mkdir()
        for file in ("lakefile.toml", "lean-toolchain", "PkLaw/Trees.lean", "PkLaw/Basic.lean",
                     "PkLaw/Words.lean", "tools/build-all.sh"):
            shutil.copyfile(Path(ROOT, file), project / file)
        (project / "PkLaw.lean").write_text("import PkLaw.Basic\nimport PkLaw.Constitution\nimport PkLaw.Words\n")
        # This stub is the formal target. The sidecar only supplies witness positions.
        (project/"PkLaw/Constitution.lean").write_text('import PkLaw.Basic\nnamespace PkLaw\n'
            'def constitution1973 : Instr := ⟨"CONST-1973", "Constitution", 1973, '
            '[⟨"body", "10", .inForce, [⟨"1", .repealed⟩]⟩, ⟨"body", "11", .omitted, []⟩], [], [], [], []⟩\nend PkLaw\n')
        a = dict(code="A", title='Test "\\ ق', year=2001, extraction_status="native_text", sections=[
            sec("1", ("1","omitted"), ("1","inForce"), ("1/b","repealed"), ("1/prov","inForce"), ("1/prov","inForce")),
            sec("3", status="omitted"), sec("4"), sec("4", ("2","inForce")),
            sec("1", ("7","inForce"), ctx="sch1"), sec("3", ctx="sch1", status="repealed")],
            contents_sections=["1","2","3","4"], defs=["thing"],
            internalRefs=[ref("3"),ref("99"),ref("1","1"),ref("1","1/b",kind="bare_sub"),
                          ref("1","1/c"),ref("1","1/d"),ref("1","x","sch1:1",kind="bare_sub"),
                          ref("1","1","sch1:1"),ref("4","2"),ref("1","7","sch1:1",kind="bare_sub")],
            externalRefs=[ext("B","1"),ext("B","9"),ext("B","2"),ext("B","1","2"),
                          ext("B","1","3"),ext("Ghost","4",ok=False),ext('Other "law"',"",ok=False)],
            constitutionRefs=[dict(site="body:1",target_article=l,target_sub=p,raw="Article",context="ctx")
                              for l,p in [("9",""),("10","1"),("10","2"),("11","")]],
            defRefs=[dict(site="body:1",target=d,context="ctx") for d in ("thing","absent","thing")])
        b = dict(code="B",title="Other Act",extraction_status="native_text",sections=[
            sec("1",("2","omitted")), sec("2",status="repealed"),
            sec("schedule", *(("expl","inForce") for _ in range(SECTION_ITEM_BUDGET)), ctx="sch1")])
        dump("cache.json", {"statutes":[a,b]})
        dump("const.json",dict(instrument=dict(code="CONST-1973",title="Constitution"),
                               sections=[dict(sec("10",("1","repealed")),text="10. Text."),sec("11",status="omitted")]))
        dump("texts.json", {"A":{"body:1":"1. Custody (d) on paper.", "body:3":"3. [Omitted].",
                                 "sch1:1":"1. Schedule.", "__body__":"1. Custody (d) on paper.\n3. [Omitted].\n4. Lists."},
                            "B":{"body:1":"1. No subdivision.", "body:2":"2. Repealed."}})
        cli = [sys.executable, str(Path(__file__).resolve()), "emit", "--cache","cache.json",
               "--texts","texts.json","--constitution-json","const.json","--proof-cost","4",
               "--shard-weight","350","--heavy-weight","350"]
        run(cli+["--outdir","."])
        res = project / "results"
        def rows(name):
            with (res/name).open(encoding="utf-8", newline="") as f:
                return list(csv.DictReader(f))
        k = json.loads((res/"counts.json").read_text())["kernelFaults"]
        for key, value in dict(missingSections=1, omittedSections=1, missingSubs=3, omittedSubs=1,
                               external=2, defRefs=1, duplicateSections=1, duplicateSubs=1, bodySectionGaps=1,
                               crossMissingSections=1,crossOmittedSections=1,crossMissingSubs=1,crossOmittedSubs=1,
                               constMissingArticles=1,constOmittedArticles=1,constMissingSubs=1,constOmittedSubs=1).items():
            assert k[key] == value, (key, k)
        assert k["wordsCertsProved"] > 0 and k["wordsCertsSuspect"] == 1, k
        assert len(rows("certificates-audit.csv")) == 9
        assert [r["target_text"] for r in rows("faults-external.csv")] == ["Ghost",'Other "law"']
        assert len(rows("faults-cross-section.csv")) == 8
        assert [(r["target_sub"], r["ref_kind"]) for r in rows("faults-subdivisions.csv") if r["fault_kind"]=="omitted_sub"] == [("1/b","bare_sub")]
        assert rows("faults-internal.csv")[0]["context"] == 'text, "quoted"\nline'
        assert rows("section-gaps.csv")[0]["target_section"] == "2"
        gen = project / "Gen"
        shards = sorted(gen.glob("*.lean"))
        stfile = sorted(gen.glob("pk-acts-*.lean"))[0]
        stsrc = stfile.read_text()
        for kind in (*PINPOINTS,"external","defrefs","dup_secs","dup_subs","body_gaps"):
            assert f"theorem instr_1_{kind} :" in stsrc
        assert "theorem instr_1_missing_sub_1 :" in stsrc
        assert '⟨"body:1", "1", "1", 0, 1, "body"⟩' in stsrc
        assert '⟨"sch1:1", "1", "1", 0, 1, "body"⟩' in stsrc  # explicit section in a schedule
        assert '⟨"body:1", "4", "2", 3, 0, "body"⟩' in stsrc  # second duplicate contains (2)
        assert '⟨"sch1:1", "1", "7", 4, 0, "sch1"⟩' in stsrc  # bare subdivision in its schedule
        print(run(["sh","tools/build-all.sh","2"]))
        # Run #print axioms on every public theorem, including all component proofs.
        for file in [project/"PkLaw/Index.lean", *shards]:
            txt = file.read_text()
            thms = re.findall(r"^theorem (\w+)\b", txt, re.M)
            assert thms, file
            at = txt.rindex("\nend ")
            (project/"audit.lean").write_text(txt[:at]+"\n"+"\n".join("#print axioms "+t for t in thms)+txt[at:])
            output = run(["lake","env","lean","audit.lean"])
            assert output.count("does not depend on any axioms") == len(thms), output[-3000:]
            print(f"axiom-free: {len(thms)} theorems in {file.name}")
        (gen/"pk-acts-extra.lean").write_text(stsrc)
        cov_log = run(["sh","tools/build-all.sh","1"], success=False)
        assert "FAIL shard count mismatch" in cov_log, cov_log
        (gen/"pk-acts-extra.lean").unlink()
        cert_shard = sorted(gen.glob("pk-certificates*.lean"))[0]
        cert_orig = cert_shard.read_text()
        cert_shard.write_text("")
        empty_log = run(["sh","tools/build-all.sh","1"], success=False)
        assert "FAIL empty or theorem-free shard" in empty_log, empty_log
        check_one_dir = project / "check_one_empty"
        check_one_dir.mkdir()
        c1_out = run(["sh","tools/build-all.sh","--check-one",f"Gen/{cert_shard.name}",str(check_one_dir)])
        assert "FAIL " in c1_out, c1_out
        cert_shard.write_text(cert_orig)
        counts_backup = (res/"counts.json").read_text()
        (res/"counts.json").unlink()
        nocounts_log = run(["sh","tools/build-all.sh","1"], success=False)
        assert "FAIL missing results/counts.json" in nocounts_log, nocounts_log
        (res/"counts.json").write_text(counts_backup)
        dump("bad_empty.json", {"statutes": [], "summary": {"parsed_statutes": 2}})
        dump("bad_short.json", {"statutes": [a], "summary": {"parsed_statutes": 2}})
        for bad_cache in ("bad_empty.json", "bad_short.json"):
            bad_out = run([sys.executable, str(Path(__file__).resolve()), "emit", "--cache", bad_cache, "--outdir", "."], success=False)
            assert "ValueError" in bad_out, bad_out
        assert len(list(gen.glob("pk-*.lean"))) == len(shards)
        sorry_shard = gen/"pk-sorry-check.lean"
        sorry_shard.write_text("theorem bad_sorry : True := by sorry\n")
        sorry_log = run(["sh","tools/build-all.sh","1"], success=False)
        assert "FAIL forbidden token" in sorry_log, sorry_log
        sorry_shard.unlink()
        ax_shard = gen/"pk-axiom-check.lean"
        ax_shard.write_text("axiom bogus : False\ntheorem bad_ax : 1 = 2 := bogus.elim\n")
        ax_log = run(["sh","tools/build-all.sh","1"], success=False)
        assert "FAIL forbidden token" in ax_log, ax_log
        ax_shard.unlink()
        cert_shard.write_text(cert_orig + "\n@[simp] theorem bad_propext : (True ∧ True) = True := propext ⟨fun h => h.1, fun h => ⟨h, h⟩⟩\n")
        attr_log = run(["sh","tools/build-all.sh","1"], success=False)
        assert f"FAIL Gen/{cert_shard.name}" in attr_log, attr_log
        cert_shard.write_text(cert_orig)
        bad = stsrc.replace('[("body:1", "3")]', '[("body:1", "33")]')
        assert bad != stsrc
        (gen/"pk-acts-01.lean").write_text(bad)
        # Change the supposedly missing subdivision in the actual constitutional target,
        # without changing the JSON (or any expected list in the cross-ref shard).
        cp = project/"PkLaw/Constitution.lean"
        cp.write_text(cp.read_text().replace('⟨"1", .repealed⟩', '⟨"2", .inForce⟩'))
        log = run(["sh","tools/build-all.sh","1"], success=False)
        assert "FAIL Gen/pk-acts-01.lean" in log and "FAIL Gen/pk-cross-" in log, log
        assert "FAIL Gen/pk-acts-01.lean" in (res/"build-log.txt").read_text()
        run(cli+["--outdir","only","--only","B"])
        singles = list((project/"only/Gen").glob("*.lean"))
        assert len(singles) == 1 and not (project/"only/results").exists()
        run(["lake","env","lean",str(singles[0])])
        print("SELF-TEST PASSED")
        return True
    finally:
        if keep:
            print(f"kept {project}")
        else:
            shutil.rmtree(project)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("mode", nargs="?", choices=["emit"])
    ap.add_argument("--cache", default=os.path.join(ROOT, "src-data", "parse-cache.json"))
    ap.add_argument("--outdir", default=ROOT)
    ap.add_argument("--texts", help="JSON map of instrument to section text (defaults to src-data/section-texts.json for full emit)")
    ap.add_argument("--allow-no-texts", action="store_true", help="opt in to emitting without section texts (skips Words.lean certificates)")
    ap.add_argument("--constitution-json", help="Article positions for the formalized Constitution")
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
    stats = load_cache(a.cache)
    def read_json(path):
        return json.loads(Path(path).read_text(encoding="utf-8")) if path else None
    constitution = a.constitution_json
    if not constitution and not a.only and any(st["constitutionRefs"] for st in stats):
        default = Path(ROOT, "results", "constitution-sections.json")
        if default.is_file():
            constitution = default
    cdoc = read_json(constitution)
    texts_path = a.texts
    if not texts_path and not a.only and not a.allow_no_texts:
        default_texts = Path(ROOT, "src-data", "section-texts.json")
        if default_texts.is_file():
            texts_path = str(default_texts)
        elif os.path.abspath(a.outdir) == os.path.abspath(ROOT):
            raise SystemExit(
                f"Missing {default_texts}; refusing to drop Words.lean certificates in production outdir "
                "(pass --texts or opt in with --allow-no-texts)"
            )
    texts = read_json(texts_path)
    if cdoc and texts is not None and not a.only:
        # Federal and constitutional extractions have separate publishers;
        # never use a similarly named federal record in place of the NA edition.
        texts.pop("CONST-1973", None)
        cfile = cdoc.get("sources", {}).get("texts", {}).get("file")
        if cfile:
            texts["CONST-1973"] = read_json(Path(constitution).resolve().parent.parent / cfile)["sections"]
    emit(stats, a.outdir, only=a.only, shard_weight=a.shard_weight,
         proof_cost=a.proof_cost, heavy_weight=a.heavy_weight,
         texts=texts, constitution=cdoc)


if __name__ == "__main__":
    main()
