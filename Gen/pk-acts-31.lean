-- shard-weight: 29305 heavy=true
-- Generated shard pk-acts-31 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-VII-1990
import PkLaw.Basic
import PkLaw.Index

set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

namespace PkLaw.Gen

open PkLaw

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

private theorem splitMissingSection (i : Instr) (S : List Section) (a b : List InternalRef)
    (hs : i.sections = S) (h : i.internalRefs = a ++ b) :
    internalMissingSectionFaults i = internalMissingSectionFaults ⟨"", "", 0, S, [], a, [], []⟩ ++
      internalMissingSectionFaults ⟨"", "", 0, S, [], b, [], []⟩ := by
  subst hs; unfold internalMissingSectionFaults; rw [h]; exact PkLaw.filterMap_append _ a b

private theorem splitOmittedSection (i : Instr) (S : List Section) (a b : List InternalRef)
    (hs : i.sections = S) (h : i.internalRefs = a ++ b) :
    internalOmittedSectionFaults i = internalOmittedSectionFaults ⟨"", "", 0, S, [], a, [], []⟩ ++
      internalOmittedSectionFaults ⟨"", "", 0, S, [], b, [], []⟩ := by
  subst hs; unfold internalOmittedSectionFaults; rw [h]; exact PkLaw.filterMap_append _ a b

private theorem splitMissingSub (i : Instr) (S : List Section) (a b : List InternalRef)
    (hs : i.sections = S) (h : i.internalRefs = a ++ b) :
    internalMissingSubFaults i = internalMissingSubFaults ⟨"", "", 0, S, [], a, [], []⟩ ++
      internalMissingSubFaults ⟨"", "", 0, S, [], b, [], []⟩ := by
  subst hs; unfold internalMissingSubFaults; rw [h]; exact PkLaw.filterMap_append _ a b

private theorem splitOmittedSub (i : Instr) (S : List Section) (a b : List InternalRef)
    (hs : i.sections = S) (h : i.internalRefs = a ++ b) :
    internalOmittedSubFaults i = internalOmittedSubFaults ⟨"", "", 0, S, [], a, [], []⟩ ++
      internalOmittedSubFaults ⟨"", "", 0, S, [], b, [], []⟩ := by
  subst hs; unfold internalOmittedSubFaults; rw [h]; exact PkLaw.filterMap_append _ a b

-- ACT-VII-1990: Sales Tax Act, 1990 (Same as on the official website of FBR dated 30-06-2026)
def instr_797_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_797_sections_1 : List Section :=
  [⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:abettor", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"def:active taxpayer", .inForce⟩, ⟨"1A/a", .inForce⟩, ⟨"1A/b", .inForce⟩, ⟨"1A/c", .inForce⟩, ⟨"1A/d", .inForce⟩, ⟨"1AA", .inForce⟩, ⟨"def:advance receipt invoice", .inForce⟩, ⟨"1AAA", .inForce⟩, ⟨"def:algorithmic settlement mechanism", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"def:Appellate Tribunal", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:appropriate officer", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"def:association of persons", .inForce⟩, ⟨"3AA", .inForce⟩, ⟨"def:banking company", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"def:Cargo Tracking System", .inForce⟩, ⟨"4AA", .inForce⟩, ⟨"def:Chief Commissioner", .inForce⟩, ⟨"4AAA", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:Commissioner", .inForce⟩, ⟨"5A", .inForce⟩, ⟨"def:common taxpayer identification number", .inForce⟩, ⟨"5AA", .inForce⟩, ⟨"def:company", .inForce⟩, ⟨"5AA/a", .inForce⟩, ⟨"5AA/b", .inForce⟩, ⟨"5AA/c", .inForce⟩, ⟨"5AA/d", .inForce⟩, ⟨"5AA/e", .inForce⟩, ⟨"5AA/f", .inForce⟩, ⟨"5AAA", .inForce⟩, ⟨"def:computerized system", .inForce⟩, ⟨"5AB", .inForce⟩, ⟨"def:cottage industry", .inForce⟩, ⟨"5AB/a", .inForce⟩, ⟨"5AB/b", .inForce⟩, ⟨"5AB/c", .inForce⟩, ⟨"5AB/d", .inForce⟩, ⟨"5ABA", .inForce⟩, ⟨"def:courier", .inForce⟩, ⟨"5AC", .inForce⟩, ⟨"def:CREST", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:Customs Act", .inForce⟩, ⟨"6A", .inForce⟩, ⟨"def:defaulter", .inForce⟩, ⟨"6B", .inForce⟩, ⟨"def:default surcharge", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:distributor", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:document", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9A", .inForce⟩, ⟨"def:e-intermediary", .inForce⟩, ⟨"9AA", .omitted⟩, ⟨"9AB", .inForce⟩, ⟨"def:electronic invoicing system", .inForce⟩, ⟨"9B", .inForce⟩, ⟨"def:e-bilty", .inForce⟩, ⟨"9C", .inForce⟩, ⟨"def:e-commerce", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:establishment", .inForce⟩, ⟨"11", .inForce⟩, ⟨"def:exempt supply", .inForce⟩, ⟨"11A", .inForce⟩, ⟨"11B", .inForce⟩, ⟨"def:firm", .inForce⟩, ⟨"12", .inForce⟩, ⟨"def:goods", .inForce⟩, ⟨"12A", .inForce⟩, ⟨"12A/a", .inForce⟩, ⟨"12A/a/i", .inForce⟩, ⟨"12A/a/ii", .inForce⟩, ⟨"12A/a/iii", .inForce⟩, ⟨"12A/a/iv", .inForce⟩, ⟨"12A/b", .inForce⟩, ⟨"12A/prov", .inForce⟩, ⟨"13", .inForce⟩, ⟨"def:importer", .inForce⟩, ⟨"14", .inForce⟩, ⟨"14/a", .inForce⟩, ⟨"14/b", .inForce⟩, ⟨"14/c", .inForce⟩, ⟨"14/d", .inForce⟩, ⟨"14/e", .inForce⟩, ⟨"14A", .inForce⟩, ⟨"def:KIBOR", .inForce⟩, ⟨"15", .inForce⟩, ⟨"def:Local Inland Revenue Office", .inForce⟩, ⟨"15A", .inForce⟩, ⟨"def:licensed integrator", .inForce⟩, ⟨"16", .inForce⟩, ⟨"def:produce", .inForce⟩, ⟨"16/a", .inForce⟩, ⟨"16/b", .inForce⟩, ⟨"16/c", .inForce⟩, ⟨"17", .inForce⟩, ⟨"def:producer", .inForce⟩, ⟨"17/a", .inForce⟩, ⟨"17/b", .inForce⟩, ⟨"17/c", .inForce⟩, ⟨"17/prov", .inForce⟩, ⟨"17A", .inForce⟩, ⟨"def:National faceless centre", .inForce⟩, ⟨"18", .inForce⟩, ⟨"def:Officer of Inland Revenue", .inForce⟩, ⟨"18A", .inForce⟩, ⟨"19", .inForce⟩, ⟨"def:open market price", .inForce⟩, ⟨"20", .inForce⟩, ⟨"20/a", .inForce⟩, ⟨"20/b", .inForce⟩, ⟨"20/c", .inForce⟩, ⟨"20A", .inForce⟩, ⟨"def:payment intermediary", .inForce⟩, ⟨"21", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"21/a", .inForce⟩, ⟨"21/b", .inForce⟩, ⟨"21/c", .inForce⟩, ⟨"21/d", .inForce⟩, ⟨"21/e", .inForce⟩, ⟨"21/f", .inForce⟩, ⟨"22", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"22", .inForce⟩, ⟨"def:production monitoring system", .inForce⟩, ⟨"22A", .inForce⟩, ⟨"def:Provincial sales tax", .inForce⟩, ⟨"23", .inForce⟩, ⟨"def:registered office", .inForce⟩, ⟨"24", .inForce⟩, ⟨"def:registration number", .inForce⟩, ⟨"25", .inForce⟩, ⟨"def:registered person", .inForce⟩, ⟨"25/prov", .inForce⟩, ⟨"26", .omitted⟩, ⟨"27", .inForce⟩, ⟨"27/prov", .inForce⟩, ⟨"28", .inForce⟩, ⟨"def:retailer", .inForce⟩, ⟨"28/prov", .inForce⟩, ⟨"28A", .omitted⟩, ⟨"29", .inForce⟩, ⟨"def:return", .inForce⟩, ⟨"29A", .inForce⟩, ⟨"def:sales tax", .inForce⟩, ⟨"29A/a", .inForce⟩, ⟨"29A/b", .inForce⟩, ⟨"29A/c", .inForce⟩, ⟨"29AA", .inForce⟩, ⟨"def:sales tax account", .inForce⟩, ⟨"30", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"31", .inForce⟩, ⟨"31A", .inForce⟩, ⟨"def:special audit", .inForce⟩, ⟨"32", .inForce⟩, ⟨"def:Special Judge", .inForce⟩, ⟨"33", .inForce⟩, ⟨"def:supply", .inForce⟩, ⟨"33/a", .inForce⟩, ⟨"33/b", .inForce⟩, ⟨"33/c", .inForce⟩, ⟨"33/d", .inForce⟩, ⟨"33/prov", .inForce⟩, ⟨"33A", .inForce⟩, ⟨"def:supply chain", .inForce⟩, ⟨"34", .inForce⟩, ⟨"35", .inForce⟩, ⟨"def:taxable activity", .inForce⟩, ⟨"35/a", .inForce⟩, ⟨"35/b", .inForce⟩, ⟨"35/c", .inForce⟩, ⟨"35/d", .inForce⟩, ⟨"35/a", .inForce⟩, ⟨"35/b", .inForce⟩, ⟨"35/c", .inForce⟩, ⟨"36", .inForce⟩, ⟨"def:tax fraction", .inForce⟩, ⟨"37", .inForce⟩, ⟨"def:tax fraud", .inForce⟩, ⟨"37/a", .inForce⟩, ⟨"37/b", .inForce⟩, ⟨"37/c", .inForce⟩, ⟨"37/d", .inForce⟩, ⟨"37/e", .inForce⟩, ⟨"37/f", .inForce⟩, ⟨"37/g", .inForce⟩, ⟨"37/h", .inForce⟩, ⟨"37/i", .inForce⟩, ⟨"37/j", .inForce⟩, ⟨"37/k", .inForce⟩, ⟨"38", .omitted⟩, ⟨"39", .inForce⟩, ⟨"def:taxable goods", .inForce⟩, ⟨"40", .inForce⟩, ⟨"def:tax invoice", .inForce⟩, ⟨"41", .inForce⟩, ⟨"def:taxable supply", .inForce⟩, ⟨"42", .omitted⟩, ⟨"43", .inForce⟩, ⟨"def:tax period", .inForce⟩, ⟨"43A", .inForce⟩, ⟨"def:Tier-1 retailer", .inForce⟩, ⟨"43A/a", .inForce⟩, ⟨"43A/b", .inForce⟩, ⟨"43A/c", .inForce⟩, ⟨"43A/d", .inForce⟩, ⟨"43A/gb", .inForce⟩, ⟨"43A/h", .inForce⟩, ⟨"43A/prov", .inForce⟩, ⟨"44", .inForce⟩, ⟨"44/a", .inForce⟩, ⟨"44/b", .inForce⟩, ⟨"44/c", .inForce⟩, ⟨"44/prov", .inForce⟩, ⟨"44/c/i", .inForce⟩, ⟨"44/c/ii", .inForce⟩, ⟨"44A", .inForce⟩, ⟨"def:trust", .inForce⟩, ⟨"44AA", .inForce⟩, ⟨"def:unit trust", .inForce⟩, ⟨"45", .omitted⟩, ⟨"46", .inForce⟩, ⟨"def:value of supply", .inForce⟩, ⟨"46/a", .inForce⟩, ⟨"46/prov", .inForce⟩, ⟨"46/a/i", .inForce⟩, ⟨"46/a/ii", .inForce⟩, ⟨"46/a/iii", .inForce⟩, ⟨"46/b", .inForce⟩, ⟨"46/c", .inForce⟩, ⟨"46/d", .inForce⟩, ⟨"46/e", .inForce⟩, ⟨"46/f", .inForce⟩, ⟨"46/g", .inForce⟩, ⟨"46/h", .inForce⟩, ⟨"46/i", .inForce⟩, ⟨"46/expl", .inForce⟩, ⟨"46/j", .inForce⟩, ⟨"46A", .inForce⟩, ⟨"def:whistleblower", .inForce⟩, ⟨"47", .inForce⟩, ⟨"48", .inForce⟩, ⟨"def:zero-rated supply", .inForce⟩]⟩]
def instr_797_sections_2 : List Section :=
  [⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"1B/a", .inForce⟩, ⟨"1B/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/aa", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"3B", .inForce⟩, ⟨"4", .omitted⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7A", .inForce⟩, ⟨"7A/i", .inForce⟩, ⟨"7A/ii", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/prov", .inForce⟩, ⟨"9A", .inForce⟩, ⟨"9AA", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .omitted⟩, ⟨"12", .inForce⟩, ⟨"12/prov", .inForce⟩]⟩,
   ⟨"body", "3A", .omitted, []⟩,
   ⟨"body", "3AA", .omitted, []⟩,
   ⟨"body", "3AAA", .omitted, []⟩,
   ⟨"body", "3B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .omitted⟩, ⟨"prov", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .omitted⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/ca", .inForce⟩, ⟨"1/caa", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .omitted⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .omitted⟩]⟩,
   ⟨"body", "8A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "8B", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .omitted, []⟩,
   ⟨"body", "11A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11B", .inForce, []⟩,
   ⟨"body", "11C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11D", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11E", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11F", .inForce, []⟩,
   ⟨"body", "11G", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "11H", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "12", .omitted, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .omitted⟩, ⟨"3", .inForce⟩, ⟨"4", .omitted⟩, ⟨"5", .omitted⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14A", .inForce, []⟩,
   ⟨"body", "14AB", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "14AC", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "14AD", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "14AE", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "15", .omitted, []⟩,
   ⟨"body", "16", .omitted, []⟩,
   ⟨"body", "17", .omitted, []⟩,
   ⟨"body", "18", .omitted, []⟩,
   ⟨"body", "19", .omitted, []⟩,
   ⟨"body", "20", .omitted, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "21A", .inForce, []⟩]
def instr_797_sections_3 : List Section :=
  [⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/da", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/ea", .inForce⟩, ⟨"1/eb", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/ff", .omitted⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8A", .inForce⟩, ⟨"8A/a", .inForce⟩, ⟨"8A/b", .inForce⟩, ⟨"8A/c", .inForce⟩, ⟨"8A/d", .inForce⟩, ⟨"8A/e", .inForce⟩, ⟨"8A/e/i", .inForce⟩, ⟨"8A/e/ii", .inForce⟩, ⟨"8A/expl", .inForce⟩, ⟨"8B", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"9", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/prov", .inForce⟩]⟩,
   ⟨"body", "25A", .inForce, []⟩,
   ⟨"body", "25AA", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2A/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "26A", .omitted, []⟩,
   ⟨"body", "26AA", .omitted, []⟩,
   ⟨"body", "26AB", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/ea", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/fa", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/i/ia", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2B", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "30A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "30AA", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "30AB", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "30B", .inForce, []⟩,
   ⟨"body", "30C", .inForce, []⟩,
   ⟨"body", "30CA", .inForce, []⟩,
   ⟨"body", "30D", .inForce, []⟩,
   ⟨"body", "30DD", .inForce, []⟩,
   ⟨"body", "30DDD", .inForce, []⟩,
   ⟨"body", "30DDDA", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30DDDB", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "30E", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "32AA", .omitted, []⟩,
   ⟨"body", "32B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/i/a", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"body", "33A", .omitted, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .omitted⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "34A", .inForce, []⟩,
   ⟨"body", "35", .omitted, []⟩,
   ⟨"body", "35A", .omitted, []⟩,
   ⟨"body", "36", .omitted, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩]
def instr_797_sections_4 : List Section :=
  [⟨"body", "37A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"6/ii", .inForce⟩, ⟨"6/iii", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"8/c/i", .inForce⟩, ⟨"8/c/ii", .inForce⟩, ⟨"8/c/iii", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/i", .inForce⟩, ⟨"9/ii", .inForce⟩, ⟨"9/iii", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/prov", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"13/prov", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"15/a", .inForce⟩, ⟨"15/b", .inForce⟩]⟩,
   ⟨"body", "37B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩]⟩,
   ⟨"body", "37C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37D", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "37E", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "37F", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37G", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37H", .inForce, []⟩,
   ⟨"body", "37I", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "38A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "38B", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "39", .omitted, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40A", .omitted, []⟩,
   ⟨"body", "40B", .inForce, []⟩,
   ⟨"body", "40C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "40D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "40E", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40F", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "41", .omitted, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .omitted, []⟩,
   ⟨"body", "43A", .omitted, []⟩,
   ⟨"body", "44", .omitted, []⟩,
   ⟨"body", "45", .omitted, []⟩,
   ⟨"body", "45A", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "45B", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1A/a", .inForce⟩, ⟨"1A/b", .inForce⟩, ⟨"1A/c", .inForce⟩, ⟨"1A/d", .inForce⟩, ⟨"1A/e", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"1B/a", .inForce⟩, ⟨"1B/a/i", .inForce⟩, ⟨"1B/a/ii", .inForce⟩, ⟨"1B/b", .inForce⟩, ⟨"1B/b/i", .inForce⟩, ⟨"1B/b/ii", .inForce⟩, ⟨"1C", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .omitted⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "45C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .omitted⟩, ⟨"3", .omitted⟩, ⟨"4", .omitted⟩, ⟨"5", .omitted⟩, ⟨"6", .omitted⟩, ⟨"7", .omitted⟩, ⟨"8", .omitted⟩, ⟨"9", .omitted⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "47A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "47AA", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "47AAA", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩]⟩,
   ⟨"body", "47AB", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"ca", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "49A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_797_sections_5 : List Section :=
  [⟨"body", "50A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "50B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "52A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "56A", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "56AB", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "56B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "56C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "58A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "58B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "58C", .inForce, []⟩,
   ⟨"body", "59", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .omitted⟩]⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "61A", .inForce, []⟩,
   ⟨"body", "62", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "67A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, []⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "72A", .inForce, []⟩,
   ⟨"body", "72B", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "72C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "72D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "74A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, []⟩,
   ⟨"body", "76", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, []⟩,
   ⟨"sch3", "18", .inForce, []⟩,
   ⟨"sch3", "19", .omitted, []⟩,
   ⟨"sch3", "20", .omitted, []⟩,
   ⟨"sch3", "21", .inForce, []⟩,
   ⟨"sch3", "22", .inForce, []⟩,
   ⟨"sch3", "23", .omitted, []⟩,
   ⟨"sch3", "24", .omitted, []⟩,
   ⟨"sch3", "25", .omitted, []⟩,
   ⟨"sch3", "26", .omitted, []⟩,
   ⟨"sch3", "27", .omitted, []⟩,
   ⟨"sch3", "28", .omitted, []⟩,
   ⟨"sch3", "29", .omitted, []⟩,
   ⟨"sch3", "30", .omitted, []⟩,
   ⟨"sch3", "31", .omitted, []⟩,
   ⟨"sch3", "32", .omitted, []⟩,
   ⟨"sch3", "33", .inForce, []⟩,
   ⟨"sch3", "34", .omitted, []⟩,
   ⟨"sch3", "35", .omitted, []⟩,
   ⟨"sch3", "36", .omitted, []⟩,
   ⟨"sch3", "37", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch3", "51", .inForce, []⟩,
   ⟨"sch3", "52", .inForce, []⟩,
   ⟨"sch3", "53", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch3", "55", .inForce, []⟩,
   ⟨"sch3", "56", .inForce, []⟩,
   ⟨"sch3", "57", .inForce, []⟩,
   ⟨"sch3", "58", .inForce, []⟩,
   ⟨"sch3", "59", .inForce, []⟩,
   ⟨"sch3", "60", .inForce, []⟩,
   ⟨"sch3", "61", .inForce, []⟩,
   ⟨"sch3", "62", .inForce, []⟩,
   ⟨"sch3", "63", .inForce, []⟩,
   ⟨"sch3", "64", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch3", "65", .inForce, []⟩,
   ⟨"sch3", "66", .inForce, []⟩,
   ⟨"sch3", "67", .inForce, []⟩,
   ⟨"sch3", "68", .inForce, []⟩,
   ⟨"sch3", "69", .inForce, []⟩,
   ⟨"sch3", "70", .inForce, []⟩,
   ⟨"sch3", "71", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch3", "72", .inForce, []⟩,
   ⟨"sch3", "73", .inForce, []⟩,
   ⟨"sch3", "74", .inForce, []⟩,
   ⟨"sch3", "75", .inForce, []⟩,
   ⟨"sch5", "1", .omitted, []⟩,
   ⟨"sch5", "2", .inForce, []⟩,
   ⟨"sch5", "3", .inForce, []⟩,
   ⟨"sch5", "4", .omitted, []⟩,
   ⟨"sch5", "5", .inForce, []⟩,
   ⟨"sch5", "6", .omitted, []⟩,
   ⟨"sch5", "6A", .inForce, []⟩,
   ⟨"sch5", "7", .inForce, []⟩,
   ⟨"sch5", "8", .inForce, []⟩,
   ⟨"sch5", "8A", .inForce, []⟩,
   ⟨"sch5", "9", .inForce, []⟩]
def instr_797_sections_6 : List Section :=
  [⟨"sch5", "10", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch5", "11", .omitted, []⟩,
   ⟨"sch5", "12", .inForce, [⟨"i", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xvii", .omitted⟩, ⟨"xviii", .omitted⟩, ⟨"xix", .inForce⟩, ⟨"xx", .omitted⟩, ⟨"xxi", .omitted⟩, ⟨"xxii", .omitted⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .omitted⟩, ⟨"xxv", .omitted⟩, ⟨"xxvi", .omitted⟩, ⟨"xxvii", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"sch5", "13", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"iv/a", .inForce⟩, ⟨"iv/b", .inForce⟩, ⟨"iv/c", .inForce⟩, ⟨"iv/d", .inForce⟩, ⟨"iv/e", .inForce⟩, ⟨"iv/f", .inForce⟩]⟩,
   ⟨"sch5", "15", .inForce, []⟩,
   ⟨"sch5", "16", .inForce, []⟩,
   ⟨"sch5", "17", .inForce, []⟩,
   ⟨"sch5", "18", .inForce, []⟩,
   ⟨"sch5", "19", .omitted, []⟩,
   ⟨"sch5", "20", .inForce, []⟩,
   ⟨"sch5", "21", .inForce, []⟩,
   ⟨"sch6", "1", .inForce, []⟩,
   ⟨"sch6", "2", .inForce, []⟩,
   ⟨"sch6", "3", .inForce, []⟩,
   ⟨"sch6", "4", .omitted, []⟩,
   ⟨"sch6", "5", .omitted, []⟩,
   ⟨"sch6", "6", .omitted, []⟩,
   ⟨"sch6", "7", .omitted, []⟩,
   ⟨"sch6", "8", .omitted, []⟩,
   ⟨"sch6", "9", .omitted, []⟩,
   ⟨"sch6", "10", .omitted, []⟩,
   ⟨"sch6", "11", .inForce, []⟩,
   ⟨"sch6", "12", .inForce, []⟩,
   ⟨"sch6", "13", .inForce, []⟩,
   ⟨"sch6", "14", .inForce, []⟩,
   ⟨"sch6", "15", .omitted, []⟩,
   ⟨"sch6", "16", .inForce, []⟩,
   ⟨"sch6", "17", .inForce, []⟩,
   ⟨"sch6", "18", .inForce, []⟩,
   ⟨"sch6", "19", .inForce, []⟩,
   ⟨"sch6", "20", .omitted, []⟩,
   ⟨"sch6", "21", .inForce, []⟩,
   ⟨"sch6", "22", .omitted, []⟩,
   ⟨"sch6", "23", .inForce, []⟩,
   ⟨"sch6", "24", .omitted, []⟩,
   ⟨"sch6", "25", .omitted, []⟩,
   ⟨"sch6", "26", .omitted, []⟩,
   ⟨"sch6", "27", .inForce, []⟩,
   ⟨"sch6", "28", .omitted, []⟩,
   ⟨"sch6", "29", .omitted, []⟩,
   ⟨"sch6", "29A", .omitted, []⟩,
   ⟨"sch6", "9B", .omitted, []⟩,
   ⟨"sch6", "29C", .omitted, []⟩,
   ⟨"sch6", "30", .omitted, []⟩,
   ⟨"sch6", "31", .inForce, []⟩,
   ⟨"sch6", "32", .inForce, []⟩,
   ⟨"sch6", "33", .inForce, []⟩,
   ⟨"sch6", "34", .omitted, []⟩,
   ⟨"sch6", "35", .omitted, []⟩,
   ⟨"sch6", "36", .omitted, []⟩,
   ⟨"sch6", "37", .omitted, []⟩,
   ⟨"sch6", "38", .inForce, []⟩,
   ⟨"sch6", "39", .omitted, []⟩,
   ⟨"sch6", "40", .omitted, []⟩,
   ⟨"sch6", "41", .omitted, []⟩,
   ⟨"sch6", "42", .omitted, []⟩,
   ⟨"sch6", "43", .omitted, []⟩,
   ⟨"sch6", "44", .omitted, []⟩,
   ⟨"sch6", "45", .inForce, []⟩,
   ⟨"sch6", "46", .omitted, []⟩,
   ⟨"sch6", "47", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch6", "48", .inForce, []⟩,
   ⟨"sch6", "49", .inForce, []⟩,
   ⟨"sch6", "50", .inForce, []⟩,
   ⟨"sch6", "51", .inForce, []⟩,
   ⟨"sch6", "52", .inForce, []⟩,
   ⟨"sch6", "52A", .inForce, []⟩,
   ⟨"sch6", "53", .inForce, []⟩,
   ⟨"sch6", "54", .inForce, []⟩,
   ⟨"sch6", "55", .inForce, []⟩,
   ⟨"sch6", "56", .omitted, []⟩,
   ⟨"sch6", "57", .inForce, []⟩,
   ⟨"sch6", "58", .inForce, []⟩,
   ⟨"sch6", "59", .inForce, []⟩,
   ⟨"sch6", "60", .inForce, []⟩,
   ⟨"sch6", "61", .inForce, []⟩,
   ⟨"sch6", "62", .omitted, []⟩,
   ⟨"sch6", "63", .inForce, []⟩,
   ⟨"sch6", "64", .omitted, []⟩,
   ⟨"sch6", "65", .omitted, []⟩,
   ⟨"sch6", "66", .omitted, []⟩,
   ⟨"sch6", "67", .omitted, []⟩,
   ⟨"sch6", "68", .omitted, []⟩,
   ⟨"sch6", "69", .omitted, []⟩,
   ⟨"sch6", "70", .omitted, []⟩,
   ⟨"sch6", "71", .inForce, []⟩,
   ⟨"sch6", "72", .inForce, []⟩,
   ⟨"sch6", "73", .omitted, []⟩,
   ⟨"sch6", "73A", .omitted, []⟩,
   ⟨"sch6", "74", .omitted, []⟩,
   ⟨"sch6", "75", .omitted, []⟩,
   ⟨"sch6", "76", .omitted, []⟩,
   ⟨"sch6", "77", .omitted, []⟩,
   ⟨"sch6", "78", .omitted, []⟩,
   ⟨"sch6", "79", .omitted, []⟩,
   ⟨"sch6", "80", .omitted, []⟩,
   ⟨"sch6", "81", .inForce, []⟩,
   ⟨"sch6", "82", .omitted, []⟩,
   ⟨"sch6", "83", .omitted, []⟩,
   ⟨"sch6", "84", .inForce, []⟩,
   ⟨"sch6", "85", .omitted, []⟩,
   ⟨"sch6", "86", .inForce, []⟩,
   ⟨"sch6", "87", .inForce, []⟩,
   ⟨"sch6", "88", .inForce, []⟩,
   ⟨"sch6", "89", .inForce, []⟩,
   ⟨"sch6", "90", .inForce, []⟩,
   ⟨"sch6", "91", .omitted, []⟩,
   ⟨"sch6", "92", .inForce, []⟩,
   ⟨"sch6", "94", .inForce, []⟩,
   ⟨"sch6", "95", .omitted, []⟩,
   ⟨"sch6", "96", .inForce, []⟩,
   ⟨"sch6", "97", .inForce, []⟩,
   ⟨"sch6", "98", .inForce, []⟩,
   ⟨"sch6", "99", .inForce, []⟩,
   ⟨"sch6", "100", .inForce, [⟨"iv", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"sch6", "100C", .inForce, [⟨"iv", .inForce⟩]⟩,
   ⟨"sch6", "101", .omitted, []⟩,
   ⟨"sch6", "102", .inForce, []⟩,
   ⟨"sch6", "103", .omitted, []⟩,
   ⟨"sch6", "104", .inForce, []⟩,
   ⟨"sch6", "105", .inForce, []⟩,
   ⟨"sch6", "106", .omitted, []⟩,
   ⟨"sch6", "107", .inForce, []⟩,
   ⟨"sch6", "108", .omitted, []⟩,
   ⟨"sch6", "109", .inForce, []⟩,
   ⟨"sch6", "110", .inForce, []⟩,
   ⟨"sch6", "111", .inForce, []⟩,
   ⟨"sch6", "112", .inForce, []⟩,
   ⟨"sch6", "1", .inForce, []⟩,
   ⟨"sch6", "2", .inForce, []⟩,
   ⟨"sch6", "3", .inForce, []⟩,
   ⟨"sch6", "4", .inForce, []⟩,
   ⟨"sch6", "5", .inForce, []⟩,
   ⟨"sch6", "6", .inForce, []⟩,
   ⟨"sch6", "7", .inForce, []⟩,
   ⟨"sch6", "8", .inForce, []⟩,
   ⟨"sch6", "9", .inForce, []⟩,
   ⟨"sch6", "10", .inForce, []⟩,
   ⟨"sch6", "11", .inForce, []⟩,
   ⟨"sch6", "12", .inForce, []⟩,
   ⟨"sch6", "13", .inForce, []⟩,
   ⟨"sch6", "14", .inForce, []⟩,
   ⟨"sch6", "15", .inForce, []⟩,
   ⟨"sch6", "16", .inForce, []⟩,
   ⟨"sch6", "17", .inForce, []⟩,
   ⟨"sch6", "18", .inForce, []⟩,
   ⟨"sch6", "19", .inForce, []⟩,
   ⟨"sch6", "20", .inForce, []⟩,
   ⟨"sch6", "21", .inForce, []⟩,
   ⟨"sch6", "22", .inForce, []⟩,
   ⟨"sch6", "23", .inForce, []⟩,
   ⟨"sch6", "24", .inForce, []⟩,
   ⟨"sch6", "25", .inForce, []⟩,
   ⟨"sch6", "1", .inForce, []⟩,
   ⟨"sch6", "2", .inForce, []⟩,
   ⟨"sch6", "3", .inForce, []⟩,
   ⟨"sch6", "4", .inForce, []⟩,
   ⟨"sch6", "5", .inForce, []⟩,
   ⟨"sch6", "6", .inForce, []⟩,
   ⟨"sch6", "7", .inForce, []⟩,
   ⟨"sch6", "1", .inForce, []⟩,
   ⟨"sch6", "2", .inForce, []⟩,
   ⟨"sch6", "3", .inForce, []⟩,
   ⟨"sch6", "4", .inForce, []⟩,
   ⟨"sch6", "5", .inForce, []⟩,
   ⟨"sch6", "6", .inForce, []⟩,
   ⟨"sch6", "7", .inForce, []⟩,
   ⟨"sch6", "8", .inForce, []⟩,
   ⟨"sch6", "9", .inForce, []⟩,
   ⟨"sch6", "10", .inForce, []⟩,
   ⟨"sch6", "1", .inForce, []⟩,
   ⟨"sch6", "2", .inForce, []⟩,
   ⟨"sch6", "3", .inForce, []⟩,
   ⟨"sch6", "4", .inForce, []⟩,
   ⟨"sch6", "5", .inForce, []⟩,
   ⟨"sch6", "6", .inForce, []⟩,
   ⟨"sch6", "7", .inForce, []⟩,
   ⟨"sch6", "8", .inForce, []⟩,
   ⟨"sch6", "9", .inForce, []⟩,
   ⟨"sch6", "10", .inForce, []⟩,
   ⟨"sch6", "11", .inForce, []⟩,
   ⟨"sch6", "1", .inForce, []⟩,
   ⟨"sch6", "2", .inForce, []⟩,
   ⟨"sch6", "1", .inForce, []⟩,
   ⟨"sch6", "2", .inForce, []⟩,
   ⟨"sch6", "3", .inForce, []⟩,
   ⟨"sch6", "4", .inForce, []⟩,
   ⟨"sch6", "5", .inForce, []⟩,
   ⟨"sch6", "6", .inForce, []⟩,
   ⟨"sch6", "7", .inForce, []⟩,
   ⟨"sch6", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch6", "9", .inForce, []⟩,
   ⟨"sch6", "10", .inForce, []⟩,
   ⟨"sch6", "11", .inForce, []⟩,
   ⟨"sch6", "12", .inForce, []⟩,
   ⟨"sch6", "1", .inForce, []⟩,
   ⟨"sch6", "2", .inForce, []⟩,
   ⟨"sch6", "3", .inForce, []⟩,
   ⟨"sch6", "4", .inForce, []⟩,
   ⟨"sch6", "5", .inForce, []⟩,
   ⟨"sch6", "6", .inForce, []⟩,
   ⟨"sch6", "7", .inForce, []⟩,
   ⟨"sch6", "8", .inForce, []⟩,
   ⟨"sch6", "9", .inForce, []⟩]
def instr_797_sections_7 : List Section :=
  [⟨"sch6", "10", .inForce, []⟩,
   ⟨"sch6", "11", .inForce, []⟩,
   ⟨"sch6", "12", .inForce, []⟩,
   ⟨"sch6", "13", .inForce, []⟩,
   ⟨"sch6", "14", .inForce, []⟩,
   ⟨"sch6", "15", .inForce, []⟩,
   ⟨"sch6", "16", .inForce, []⟩,
   ⟨"sch6", "17", .inForce, []⟩,
   ⟨"sch6", "18", .inForce, []⟩,
   ⟨"sch6", "113", .inForce, []⟩,
   ⟨"sch6", "114", .inForce, []⟩,
   ⟨"sch6", "115", .omitted, []⟩,
   ⟨"sch6", "116", .inForce, []⟩,
   ⟨"sch6", "117", .inForce, []⟩,
   ⟨"sch6", "118", .inForce, []⟩,
   ⟨"sch6", "119", .inForce, []⟩,
   ⟨"sch6", "120", .omitted, []⟩,
   ⟨"sch6", "121", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"sch6", "122", .inForce, []⟩,
   ⟨"sch6", "123", .omitted, []⟩,
   ⟨"sch6", "124", .omitted, []⟩,
   ⟨"sch6", "125", .omitted, []⟩,
   ⟨"sch6", "126", .inForce, []⟩,
   ⟨"sch6", "127", .inForce, []⟩,
   ⟨"sch6", "128", .omitted, []⟩,
   ⟨"sch6", "129", .inForce, []⟩,
   ⟨"sch6", "130", .inForce, []⟩,
   ⟨"sch6", "131", .inForce, []⟩,
   ⟨"sch6", "132", .inForce, []⟩,
   ⟨"sch6", "133", .inForce, []⟩,
   ⟨"sch6", "2N", .inForce, []⟩,
   ⟨"sch6", "2", .inForce, []⟩,
   ⟨"sch6", "134", .inForce, []⟩,
   ⟨"sch6", "135", .inForce, []⟩,
   ⟨"sch6", "136", .inForce, []⟩,
   ⟨"sch6", "137", .inForce, []⟩,
   ⟨"sch6", "138", .inForce, []⟩,
   ⟨"sch6", "139", .inForce, []⟩,
   ⟨"sch6", "140", .inForce, []⟩,
   ⟨"sch6", "141", .inForce, []⟩,
   ⟨"sch6", "142", .inForce, []⟩,
   ⟨"sch6", "143", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"ii/a", .inForce⟩, ⟨"ii/b", .inForce⟩, ⟨"ii/c", .inForce⟩, ⟨"ii/d", .inForce⟩]⟩,
   ⟨"sch6", "144", .inForce, []⟩,
   ⟨"sch6", "145", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"x", .inForce⟩]⟩,
   ⟨"sch6", "146", .inForce, []⟩,
   ⟨"sch6", "147", .inForce, []⟩,
   ⟨"sch6", "148", .inForce, []⟩,
   ⟨"sch6", "149", .inForce, []⟩,
   ⟨"sch6", "151", .inForce, []⟩,
   ⟨"sch6", "152", .inForce, []⟩,
   ⟨"sch6", "154", .inForce, []⟩,
   ⟨"sch6", "155", .inForce, []⟩,
   ⟨"sch6", "156", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"sch6", "157", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch6", "158", .inForce, []⟩,
   ⟨"sch6", "159", .inForce, []⟩,
   ⟨"sch6", "160", .inForce, []⟩,
   ⟨"sch6", "161", .inForce, []⟩,
   ⟨"sch6", "162", .inForce, []⟩,
   ⟨"sch6", "163", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch6", "164", .inForce, []⟩,
   ⟨"sch6", "165", .inForce, []⟩,
   ⟨"sch6", "166", .inForce, []⟩,
   ⟨"sch6", "167", .inForce, []⟩,
   ⟨"sch6", "168", .inForce, []⟩,
   ⟨"sch6", "169", .inForce, []⟩,
   ⟨"sch6", "170", .inForce, []⟩,
   ⟨"sch6", "171", .inForce, []⟩,
   ⟨"sch6", "172", .inForce, []⟩,
   ⟨"sch6", "173", .inForce, []⟩,
   ⟨"sch6", "174", .omitted, []⟩,
   ⟨"sch6", "175", .inForce, []⟩,
   ⟨"sch6", "176", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"sch6", "177", .inForce, []⟩,
   ⟨"sch6", "178", .inForce, []⟩,
   ⟨"sch6", "179", .inForce, []⟩,
   ⟨"sch6", "180", .inForce, []⟩,
   ⟨"sch6", "181", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch6", "181A", .inForce, []⟩,
   ⟨"sch6", "184", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch6", "185", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"1", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"sch6", "146", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"sch6", "1", .inForce, []⟩,
   ⟨"sch6", "2", .inForce, []⟩,
   ⟨"sch6", "3", .inForce, []⟩,
   ⟨"sch6", "4", .inForce, []⟩,
   ⟨"sch6", "5", .omitted, []⟩,
   ⟨"sch6", "6", .inForce, []⟩,
   ⟨"sch6", "7", .omitted, []⟩,
   ⟨"sch6", "08", .inForce, []⟩,
   ⟨"sch6", "9", .inForce, []⟩,
   ⟨"sch6", "10", .inForce, []⟩,
   ⟨"sch6", "11", .omitted, []⟩,
   ⟨"sch6", "12", .omitted, []⟩,
   ⟨"sch6", "13", .omitted, []⟩,
   ⟨"sch6", "14", .omitted, []⟩,
   ⟨"sch6", "15", .inForce, []⟩,
   ⟨"sch6", "16", .inForce, []⟩,
   ⟨"sch6", "17", .omitted, []⟩,
   ⟨"sch6", "18", .omitted, []⟩,
   ⟨"sch6", "19", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch6", "20", .omitted, []⟩,
   ⟨"sch6", "21", .omitted, []⟩,
   ⟨"sch6", "22", .inForce, []⟩,
   ⟨"sch6", "23", .inForce, []⟩,
   ⟨"sch6", "24", .omitted, []⟩,
   ⟨"sch6", "25", .omitted, []⟩,
   ⟨"sch6", "26", .inForce, []⟩,
   ⟨"sch6", "27", .inForce, []⟩,
   ⟨"sch6", "28", .inForce, []⟩,
   ⟨"sch6", "29", .inForce, []⟩,
   ⟨"sch6", "30", .inForce, []⟩,
   ⟨"sch6", "31", .inForce, []⟩,
   ⟨"sch6", "32", .inForce, []⟩,
   ⟨"sch6", "33", .inForce, []⟩,
   ⟨"sch6", "34", .inForce, []⟩,
   ⟨"sch6", "35", .inForce, []⟩,
   ⟨"sch6", "36", .inForce, []⟩,
   ⟨"sch6", "37", .inForce, []⟩,
   ⟨"sch6", "38", .inForce, []⟩,
   ⟨"sch6", "39", .inForce, []⟩,
   ⟨"sch6", "51", .inForce, []⟩,
   ⟨"sch6", "52", .inForce, []⟩,
   ⟨"sch6", "53", .inForce, []⟩,
   ⟨"sch6", "54", .inForce, []⟩,
   ⟨"sch6", "55", .inForce, []⟩,
   ⟨"sch6", "56", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch6", "57", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch6", "1", .inForce, []⟩,
   ⟨"sch6", "2", .inForce, []⟩,
   ⟨"sch6", "3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"iii/a", .inForce⟩, ⟨"iii/b", .inForce⟩]⟩,
   ⟨"sch7", "1", .inForce, []⟩,
   ⟨"sch7", "3", .inForce, []⟩,
   ⟨"sch7", "4", .inForce, []⟩,
   ⟨"sch7", "5", .inForce, []⟩,
   ⟨"sch7", "6", .inForce, []⟩,
   ⟨"sch7", "7", .inForce, []⟩,
   ⟨"sch7", "8", .inForce, []⟩,
   ⟨"sch7", "9", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch7", "10", .inForce, []⟩,
   ⟨"sch7", "11", .inForce, []⟩,
   ⟨"sch7", "12", .inForce, []⟩,
   ⟨"sch7", "2", .inForce, []⟩,
   ⟨"sch7", "14", .inForce, []⟩,
   ⟨"sch7", "15B", .inForce, []⟩,
   ⟨"sch7", "17", .inForce, []⟩,
   ⟨"sch7", "18", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩]⟩,
   ⟨"sch7", "19", .inForce, []⟩,
   ⟨"sch7", "2", .inForce, [⟨"ii", .inForce⟩]⟩,
   ⟨"sch7", "1", .inForce, []⟩,
   ⟨"sch7", "2", .inForce, []⟩,
   ⟨"sch7", "3", .inForce, []⟩,
   ⟨"sch7", "4", .inForce, []⟩,
   ⟨"sch7", "5", .inForce, []⟩,
   ⟨"sch7", "6", .inForce, []⟩,
   ⟨"sch7", "7", .inForce, []⟩,
   ⟨"sch7", "8", .inForce, []⟩,
   ⟨"sch7", "9", .inForce, []⟩,
   ⟨"sch7", "10", .inForce, []⟩,
   ⟨"sch7", "11", .inForce, [⟨"prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩]⟩,
   ⟨"sch7", "1", .inForce, []⟩,
   ⟨"sch7", "2", .inForce, []⟩,
   ⟨"sch7", "3", .inForce, []⟩,
   ⟨"sch7", "4", .inForce, []⟩]
def instr_797_sections_8 : List Section :=
  [⟨"sch7", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"sch7", "17", .inForce, []⟩,
   ⟨"sch8", "1", .omitted, []⟩,
   ⟨"sch8", "2", .omitted, []⟩,
   ⟨"sch8", "3", .omitted, []⟩,
   ⟨"sch8", "4", .inForce, []⟩,
   ⟨"sch8", "5", .omitted, []⟩,
   ⟨"sch8", "6", .inForce, []⟩,
   ⟨"sch8", "7", .inForce, []⟩,
   ⟨"sch8", "8", .inForce, []⟩,
   ⟨"sch8", "9", .inForce, []⟩,
   ⟨"sch8", "10", .inForce, []⟩,
   ⟨"sch8", "11", .inForce, []⟩,
   ⟨"sch8", "12", .inForce, []⟩,
   ⟨"sch8", "13", .inForce, []⟩,
   ⟨"sch8", "14", .inForce, []⟩,
   ⟨"sch8", "15", .inForce, []⟩,
   ⟨"sch8", "16", .inForce, []⟩,
   ⟨"sch8", "17", .inForce, []⟩,
   ⟨"sch8", "18", .omitted, []⟩,
   ⟨"sch8", "19", .omitted, []⟩,
   ⟨"sch8", "20", .inForce, []⟩,
   ⟨"sch8", "21", .omitted, []⟩,
   ⟨"sch8", "22", .omitted, []⟩,
   ⟨"sch8", "23", .inForce, []⟩,
   ⟨"sch8", "25", .omitted, []⟩,
   ⟨"sch8", "26", .inForce, []⟩,
   ⟨"sch8", "31", .inForce, []⟩,
   ⟨"sch8", "32", .inForce, []⟩,
   ⟨"sch8", "33", .inForce, []⟩,
   ⟨"sch8", "34", .inForce, []⟩,
   ⟨"sch8", "43", .inForce, []⟩,
   ⟨"sch8", "44", .inForce, []⟩,
   ⟨"sch8", "45", .inForce, []⟩,
   ⟨"sch8", "46", .inForce, []⟩,
   ⟨"sch8", "47", .inForce, []⟩,
   ⟨"sch8", "50", .omitted, []⟩,
   ⟨"sch8", "51", .omitted, []⟩,
   ⟨"sch8", "52", .omitted, []⟩,
   ⟨"sch8", "53", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩]⟩,
   ⟨"sch8", "54", .inForce, []⟩,
   ⟨"sch8", "55", .inForce, []⟩,
   ⟨"sch8", "56", .inForce, []⟩,
   ⟨"sch8", "57", .inForce, []⟩,
   ⟨"sch8", "58", .omitted, []⟩,
   ⟨"sch8", "59", .inForce, []⟩,
   ⟨"sch8", "60", .inForce, []⟩,
   ⟨"sch8", "61", .inForce, []⟩,
   ⟨"sch8", "62", .inForce, []⟩,
   ⟨"sch8", "63", .inForce, []⟩,
   ⟨"sch8", "64", .inForce, []⟩,
   ⟨"sch8", "65", .omitted, []⟩,
   ⟨"sch8", "66", .inForce, []⟩,
   ⟨"sch8", "67", .omitted, []⟩,
   ⟨"sch8", "68", .inForce, []⟩,
   ⟨"sch8", "69", .inForce, []⟩,
   ⟨"sch8", "70", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"sch8", "71", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch8", "72", .inForce, []⟩,
   ⟨"sch8", "73", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch8", "74", .inForce, []⟩,
   ⟨"sch8", "78", .inForce, []⟩,
   ⟨"sch8", "79", .inForce, []⟩,
   ⟨"sch8", "80", .inForce, []⟩,
   ⟨"sch8", "81", .inForce, [⟨"ii", .inForce⟩]⟩,
   ⟨"sch8", "82", .inForce, [⟨"i", .inForce⟩]⟩,
   ⟨"sch8", "84", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩]⟩,
   ⟨"sch8", "85", .inForce, []⟩,
   ⟨"sch8", "86", .inForce, []⟩,
   ⟨"sch8", "87", .inForce, []⟩,
   ⟨"sch8", "88", .inForce, [⟨"i", .inForce⟩]⟩,
   ⟨"sch8", "89", .inForce, [⟨"ii", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"sch8", "90", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩]⟩,
   ⟨"sch8", "1", .inForce, []⟩,
   ⟨"sch8", "2", .inForce, []⟩,
   ⟨"sch8", "3", .inForce, []⟩,
   ⟨"sch8", "4", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch9", "1", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"sch9", "1", .inForce, [⟨"i", .inForce⟩, ⟨"i/a", .inForce⟩, ⟨"i/b", .inForce⟩, ⟨"i/c", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"sch10", "1", .inForce, []⟩,
   ⟨"sch10", "2", .inForce, []⟩,
   ⟨"sch10", "3", .inForce, [⟨"2", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"sch10", "1", .inForce, []⟩,
   ⟨"sch10", "2", .inForce, []⟩,
   ⟨"sch10", "3", .inForce, []⟩,
   ⟨"sch10", "4", .inForce, []⟩,
   ⟨"sch10", "5", .inForce, []⟩,
   ⟨"sch11", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch11", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch11", "3", .inForce, []⟩,
   ⟨"sch11", "4", .inForce, []⟩,
   ⟨"sch11", "5", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch11", "6", .inForce, []⟩,
   ⟨"sch11", "8", .inForce, []⟩,
   ⟨"sch11", "9", .inForce, []⟩,
   ⟨"sch11", "10", .inForce, []⟩,
   ⟨"sch11", "11", .inForce, []⟩,
   ⟨"sch11", "12", .inForce, []⟩,
   ⟨"sch11", "13", .inForce, []⟩,
   ⟨"sch11", "14", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩]⟩,
   ⟨"sch12", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/xiv", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"sch12", "1", .inForce, []⟩,
   ⟨"sch12", "2", .inForce, []⟩,
   ⟨"sch12", "3", .inForce, [⟨"i", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩]
def instr_797_sections : List Section :=
  instr_797_sections_0 ++ (instr_797_sections_1 ++ (instr_797_sections_2 ++ (instr_797_sections_3 ++ (instr_797_sections_4 ++ (instr_797_sections_5 ++ (instr_797_sections_6 ++ (instr_797_sections_7 ++ (instr_797_sections_8))))))))
def instr_797_defs : List String :=
  ["abettor", "active taxpayer", "advance receipt invoice", "algorithmic settlement mechanism", "Appellate Tribunal", "appropriate officer", "association of persons", "banking company", "Cargo Tracking System", "Chief Commissioner", "Commissioner", "common taxpayer identification number", "company", "computerized system", "cottage industry", "courier", "CREST", "Customs Act", "defaulter", "default surcharge", "distributor", "document", "e-intermediary", "electronic invoicing system", "e-bilty", "e-commerce", "establishment", "exempt supply", "firm", "goods", "importer", "KIBOR", "Local Inland Revenue Office", "licensed integrator", "produce", "producer", "National faceless centre", "Officer of Inland Revenue", "open market price", "payment intermediary", "person", "prescribed", "production monitoring system", "Provincial sales tax", "registered office", "registration number", "registered person", "retailer", "return", "sales tax", "sales tax account", "Schedule", "special audit", "Special Judge", "supply", "supply chain", "taxable activity", "tax fraction", "tax fraud", "taxable goods", "tax invoice", "taxable supply", "tax period", "Tier-1 retailer", "trust", "unit trust", "value of supply", "whistleblower", "zero-rated supply"]
def instr_797_internalRefs_0 : List InternalRef :=
  [⟨"body:2", "2", "37", 1, 194, "body"⟩, ⟨"body:2", "21", "", 40, 6, "body"⟩, ⟨"body:2", "26", "", 48, 10, "body"⟩, ⟨"body:2", "114", "", 692, 0, "body"⟩, ⟨"body:2", "47AA", "", 114, 10, "body"⟩, ⟨"body:2", "30", "", 55, 19, "body"⟩, ⟨"body:2", "30", "", 55, 19, "body"⟩, ⟨"body:2", "30", "", 55, 19, "body"⟩, ⟨"body:2", "34", "", 76, 8, "body"⟩, ⟨"body:2", "26", "", 48, 10, "body"⟩, ⟨"body:2", "52A", "", 125, 6, "body"⟩, ⟨"body:2", "14", "", 28, 12, "body"⟩, ⟨"body:2", "13", "", 27, 10, "body"⟩, ⟨"body:2", "30", "", 55, 19, "body"⟩, ⟨"body:2", "76", "", 163, 2, "body"⟩, ⟨"body:2", "32A", "", 70, 10, "body"⟩, ⟨"body:2", "3", "", 2, 34, "body"⟩, ⟨"body:2", "73", "", 159, 13, "body"⟩, ⟨"body:2", "13", "", 27, 10, "body"⟩, ⟨"body:2", "23", "", 43, 17, "body"⟩, ⟨"body:2", "13", "", 27, 10, "body"⟩, ⟨"body:2", "4", "", 7, 8, "body"⟩, ⟨"body:2", "4", "", 7, 8, "body"⟩, ⟨"body:2", "2", "35/b", 1, 186, "body"⟩, ⟨"body:2", "2", "44/a", 1, 227, "body"⟩, ⟨"body:2", "2", "44/b", 1, 228, "body"⟩, ⟨"body:2", "2", "44/c", 1, 229, "body"⟩, ⟨"body:3", "8", "6", 12, 20, "body"⟩, ⟨"body:3", "4", "", 7, 8, "body"⟩, ⟨"body:3", "2", "5AB", 1, 44, "body"⟩, ⟨"body:3", "2", "46", 1, 238, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1B", 2, 4, "body"⟩, ⟨"body:3", "3", "2", 2, 7, "body"⟩, ⟨"body:3", "3", "5", 2, 19, "body"⟩, ⟨"body:3", "3", "6", 2, 20, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "3/a", 2, 13, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "3", 2, 12, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "2", 2, 7, "body"⟩, ⟨"body:3", "3", "4", 2, 18, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "2/b", 2, 11, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1A", 2, 3, "body"⟩, ⟨"body:3", "3", "5", 2, 19, "body"⟩, ⟨"body:3", "3", "9", 2, 26, "body"⟩, ⟨"body:3B", "3B", "1", 6, 0, "body"⟩, ⟨"body:3B", "3B", "1", 6, 0, "body"⟩, ⟨"body:4", "3", "", 2, 34, "body"⟩, ⟨"body:6", "2", "46", 1, 238, "body"⟩, ⟨"body:7", "8", "", 12, 22, "body"⟩, ⟨"body:7", "73", "", 159, 13, "body"⟩, ⟨"body:7", "3", "1A", 2, 3, "body"⟩, ⟨"body:7", "9", "", 15, 1, "body"⟩, ⟨"body:7", "7", "1", 10, 0, "body"⟩, ⟨"body:7", "7", "2", 10, 2, "body"⟩, ⟨"body:8", "3", "", 2, 34, "body"⟩, ⟨"body:8", "26", "5", 48, 9, "body"⟩, ⟨"body:8", "23", "", 43, 17, "body"⟩, ⟨"body:8B", "3", "9A", 2, 28, "body"⟩, ⟨"body:8B", "8B", "1", 14, 0, "body"⟩, ⟨"body:8B", "8B", "1", 14, 0, "body"⟩, ⟨"body:8B", "8B", "1", 14, 0, "body"⟩, ⟨"body:8B", "8B", "2", 14, 2, "body"⟩, ⟨"body:8B", "8B", "1", 14, 0, "body"⟩, ⟨"body:8B", "8B", "2", 14, 2, "body"⟩, ⟨"body:8B", "8B", "1", 14, 0, "body"⟩, ⟨"body:8B", "8B", "2", 14, 2, "body"⟩, ⟨"body:8B", "8B", "3", 14, 5, "body"⟩, ⟨"body:8B", "8B", "2", 14, 2, "body"⟩, ⟨"body:10", "8B", "1", 14, 0, "body"⟩, ⟨"body:11A", "48", "", 117, 11, "body"⟩, ⟨"body:11A", "33", "", 74, 26, "body"⟩, ⟨"body:11C", "11C", "1", 20, 0, "body"⟩, ⟨"body:11D", "26", "2A", 48, 3, "body"⟩, ⟨"body:11D", "25", "", 45, 27, "body"⟩, ⟨"body:11D", "38A", "", 92, 1, "body"⟩, ⟨"body:11D", "2", "25", 1, 147, "body"⟩, ⟨"body:11D", "11D", "1/b", 21, 2, "body"⟩, ⟨"body:11D", "11D", "1/a", 21, 1, "body"⟩, ⟨"body:11D", "11D", "1", 21, 0, "body"⟩, ⟨"body:11E", "33", "", 74, 26, "body"⟩, ⟨"body:11E", "34", "", 76, 8, "body"⟩, ⟨"body:11E", "11E", "1", 22, 0, "body"⟩, ⟨"body:11E", "11E", "1/a", 22, 1, "body"⟩, ⟨"body:11F", "3", "7", 2, 21, "body"⟩, ⟨"body:11F", "33", "", 74, 26, "body"⟩, ⟨"body:11F", "34", "", 76, 8, "body"⟩, ⟨"body:11G", "11D", "", 21, 7, "body"⟩, ⟨"body:11G", "11F", "", 23, 0, "body"⟩, ⟨"body:11G", "11D", "", 21, 7, "body"⟩, ⟨"body:11G", "11E", "", 22, 7, "body"⟩, ⟨"body:11G", "11F", "", 23, 0, "body"⟩, ⟨"body:11G", "11D", "", 21, 7, "body"⟩, ⟨"body:11G", "11E", "", 22, 7, "body"⟩, ⟨"body:11G", "11F", "", 23, 0, "body"⟩, ⟨"body:11G", "6", "", 9, 9, "body"⟩, ⟨"body:11G", "3", "7", 2, 21, "body"⟩, ⟨"body:11H", "25", "", 45, 27, "body"⟩, ⟨"body:11H", "72B", "", 156, 4, "body"⟩, ⟨"body:11H", "11E", "", 22, 7, "body"⟩, ⟨"body:11H", "57", "", 134, 4, "body"⟩, ⟨"body:11H", "25", "", 45, 27, "body"⟩, ⟨"body:11H", "37", "", 81, 7, "body"⟩, ⟨"body:11H", "11H", "2", 25, 1, "body"⟩, ⟨"body:11H", "11H", "1", 25, 0, "body"⟩, ⟨"body:13", "3", "", 2, 34, "body"⟩, ⟨"body:13", "13", "1", 27, 0, "body"⟩, ⟨"body:13", "13", "2", 27, 1, "body"⟩, ⟨"body:13", "13", "2", 27, 1, "body"⟩, ⟨"body:13", "13", "6", 27, 7, "body"⟩, ⟨"body:14", "3", "9", 2, 26, "body"⟩, ⟨"body:14", "3", "9", 2, 26, "body"⟩, ⟨"body:14", "14", "1A", 28, 7, "body"⟩, ⟨"body:14AC", "14AC", "2", 31, 4, "body"⟩, ⟨"body:14AD", "14AC", "4", 31, 6, "body"⟩, ⟨"body:14AD", "14AC", "", 31, 10, "body"⟩, ⟨"body:14AE", "14AC", "", 31, 10, "body"⟩, ⟨"body:14AE", "14AD", "", 32, 9, "body"⟩, ⟨"body:14AE", "14AE", "1", 33, 0, "body"⟩, ⟨"body:14AE", "14AE", "1", 33, 0, "body"⟩, ⟨"body:14AE", "14AE", "1", 33, 0, "body"⟩, ⟨"body:21", "23", "5", 43, 14, "body"⟩, ⟨"body:21", "23", "6", 43, 15, "body"⟩, ⟨"body:21", "40C", "", 98, 6, "body"⟩, ⟨"body:22", "73", "", 159, 13, "body"⟩, ⟨"body:23", "40C", "", 98, 6, "body"⟩, ⟨"body:23", "23", "5", 43, 14, "body"⟩, ⟨"body:25", "72B", "", 156, 4, "body"⟩, ⟨"body:25", "72B", "", 156, 4, "body"⟩, ⟨"body:25", "11E", "", 22, 7, "body"⟩, ⟨"body:25", "11E", "1", 22, 0, "body"⟩, ⟨"body:25", "11D", "", 21, 7, "body"⟩, ⟨"body:25", "33", "", 74, 26, "body"⟩, ⟨"body:25", "11E", "", 22, 7, "body"⟩, ⟨"body:25", "34", "", 76, 8, "body"⟩, ⟨"body:25", "33", "", 74, 26, "body"⟩, ⟨"body:25", "11E", "", 22, 7, "body"⟩, ⟨"body:25", "34", "", 76, 8, "body"⟩, ⟨"body:25", "33", "", 74, 26, "body"⟩, ⟨"body:25", "25", "1", 45, 0, "body"⟩, ⟨"body:25", "25", "1", 45, 0, "body"⟩, ⟨"body:25", "25", "1", 45, 0, "body"⟩, ⟨"body:25", "25", "1", 45, 0, "body"⟩, ⟨"body:25", "25", "1", 45, 0, "body"⟩, ⟨"body:25", "25", "5", 45, 8, "body"⟩, ⟨"body:25", "25", "6", 45, 9, "body"⟩, ⟨"body:25", "25", "7", 45, 10, "body"⟩, ⟨"body:25", "25", "9", 45, 22, "body"⟩, ⟨"body:25AA", "25AA", "1", 47, 0, "body"⟩, ⟨"body:26", "27", "a", 52, 0, "body"⟩, ⟨"body:26", "27", "b", 52, 1, "body"⟩, ⟨"body:26", "33", "", 74, 26, "body"⟩, ⟨"body:26", "33", "", 74, 26, "body"⟩, ⟨"body:26", "34", "", 76, 8, "body"⟩, ⟨"body:26", "33", "", 74, 26, "body"⟩, ⟨"body:26", "26", "1", 48, 0, "body"⟩, ⟨"body:26", "26", "1", 48, 0, "body"⟩, ⟨"body:26", "26", "2", 48, 2, "body"⟩, ⟨"body:26", "26", "3", 48, 5, "body"⟩, ⟨"body:26AB", "26", "", 48, 10, "body"⟩, ⟨"body:26AB", "2", "9", 1, 64, "body"⟩, ⟨"body:26AB", "34", "", 76, 8, "body"⟩, ⟨"body:26AB", "6", "", 9, 9, "body"⟩, ⟨"body:26AB", "26AB", "1", 51, 0, "body"⟩, ⟨"body:26AB", "26AB", "1", 51, 0, "body"⟩, ⟨"body:26AB", "26AB", "3", 51, 2, "body"⟩, ⟨"body:26AB", "26AB", "3", 51, 2, "body"⟩, ⟨"body:26AB", "26AB", "4", 51, 6, "body"⟩, ⟨"body:26AB", "26AB", "3", 51, 2, "body"⟩, ⟨"body:26AB", "26AB", "4", 51, 6, "body"⟩, ⟨"body:27", "26", "", 48, 10, "body"⟩, ⟨"body:28", "21", "", 40, 6, "body"⟩, ⟨"body:30A", "30", "", 55, 19, "body"⟩, ⟨"body:30AA", "30", "", 55, 19, "body"⟩, ⟨"body:30AA", "30", "", 55, 19, "body"⟩, ⟨"body:30AA", "30", "", 55, 19, "body"⟩, ⟨"body:30AA", "32", "", 69, 7, "body"⟩, ⟨"body:30AA", "30AA", "5", 57, 5, "body"⟩, ⟨"body:30AB", "30", "", 55, 19, "body"⟩, ⟨"body:30AB", "30", "", 55, 19, "body"⟩, ⟨"body:30AB", "30", "", 55, 19, "body"⟩, ⟨"body:30DDDB", "30", "", 55, 19, "body"⟩, ⟨"body:31", "30", "", 55, 19, "body"⟩, ⟨"body:32A", "30", "", 55, 19, "body"⟩, ⟨"body:32A", "25", "", 45, 27, "body"⟩, ⟨"body:32A", "37", "", 81, 7, "body"⟩, ⟨"body:32A", "38", "", 91, 4, "body"⟩, ⟨"body:32A", "32A", "1", 70, 0, "body"⟩, ⟨"body:32A", "32A", "1", 70, 0, "body"⟩, ⟨"body:32B", "30", "1/a", 55, 1, "body"⟩, ⟨"body:32B", "30", "1/b", 55, 2, "body"⟩, ⟨"body:32B", "30", "1/c", 55, 3, "body"⟩, ⟨"body:32B", "30", "1/d", 55, 4, "body"⟩, ⟨"body:32B", "30", "1/e", 55, 5, "body"⟩]
def instr_797_internalRefs_1 : List InternalRef :=
  [⟨"body:32B", "30", "1/f", 55, 7, "body"⟩, ⟨"body:32C", "32C", "2", 73, 1, "body"⟩, ⟨"body:33", "25", "", 45, 27, "body"⟩, ⟨"body:33", "26", "5", 48, 9, "body"⟩, ⟨"body:33", "2", "37", 1, 194, "body"⟩, ⟨"body:33", "37B", "11", 83, 12, "body"⟩, ⟨"body:33", "2", "37", 1, 194, "body"⟩, ⟨"body:33", "37B", "11", 83, 12, "body"⟩, ⟨"body:33", "2", "37", 1, 194, "body"⟩, ⟨"body:33", "3", "", 2, 34, "body"⟩, ⟨"body:33", "40C", "", 98, 6, "body"⟩, ⟨"body:33", "3", "", 2, 34, "body"⟩, ⟨"body:33", "40C", "", 98, 6, "body"⟩, ⟨"body:33", "23", "", 43, 17, "body"⟩, ⟨"body:33", "40C", "", 98, 6, "body"⟩, ⟨"body:33", "40C", "", 98, 6, "body"⟩, ⟨"body:33", "40C", "6", 98, 5, "body"⟩, ⟨"body:33", "2", "", 1, 260, "body"⟩, ⟨"body:33", "3", "", 2, 34, "body"⟩, ⟨"body:33", "40D", "", 99, 5, "body"⟩, ⟨"body:33", "40D", "", 99, 5, "body"⟩, ⟨"body:33", "56AB", "", 131, 11, "body"⟩, ⟨"body:33", "34", "", 76, 8, "body"⟩, ⟨"body:33", "34", "", 76, 8, "body"⟩, ⟨"body:33", "33", "9A", 74, 26, "body"⟩, ⟨"body:34", "11", "", 17, 0, "body"⟩, ⟨"body:34A", "33", "", 74, 26, "body"⟩, ⟨"body:34A", "34", "", 76, 8, "body"⟩, ⟨"body:37", "37", "1", 81, 0, "body"⟩, ⟨"body:37A", "11E", "", 22, 7, "body"⟩, ⟨"body:37A", "37", "", 81, 7, "body"⟩, ⟨"body:37A", "38", "", 91, 4, "body"⟩, ⟨"body:37A", "38A", "", 92, 1, "body"⟩, ⟨"body:37A", "38B", "", 93, 8, "body"⟩, ⟨"body:37A", "40", "", 95, 2, "body"⟩, ⟨"body:37A", "2", "37/a", 1, 196, "body"⟩, ⟨"body:37A", "2", "37/b", 1, 197, "body"⟩, ⟨"body:37A", "2", "37/c", 1, 198, "body"⟩, ⟨"body:37A", "2", "37/d", 1, 199, "body"⟩, ⟨"body:37A", "2", "37/e", 1, 200, "body"⟩, ⟨"body:37A", "2", "37/f", 1, 201, "body"⟩, ⟨"body:37A", "2", "37", 1, 194, "body"⟩, ⟨"body:37A", "37A", "", 82, 34, "body"⟩, ⟨"body:37A", "37B", "", 83, 15, "body"⟩, ⟨"body:37A", "37A", "5", 82, 6, "body"⟩, ⟨"body:37A", "37A", "6", 82, 7, "body"⟩, ⟨"body:37A", "37A", "8", 82, 12, "body"⟩, ⟨"body:37B", "37A", "", 82, 34, "body"⟩, ⟨"body:37B", "37B", "1", 83, 0, "body"⟩, ⟨"body:37B", "37B", "2", 83, 1, "body"⟩, ⟨"body:37B", "37B", "2", 83, 1, "body"⟩, ⟨"body:37B", "37B", "3", 83, 2, "body"⟩, ⟨"body:37B", "37B", "4", 83, 4, "body"⟩, ⟨"body:37B", "37B", "10", 83, 11, "body"⟩, ⟨"body:37B", "37B", "6", 83, 7, "body"⟩, ⟨"body:37D", "37D", "1/a", 85, 1, "body"⟩, ⟨"body:37D", "37D", "1/c", 85, 3, "body"⟩, ⟨"body:37D", "37D", "3", 85, 5, "body"⟩, ⟨"body:37G", "37G", "1", 88, 0, "body"⟩, ⟨"body:38", "38", "1", 91, 0, "body"⟩, ⟨"body:38", "38", "1", 91, 0, "body"⟩, ⟨"body:38B", "38B", "1/a", 93, 1, "body"⟩, ⟨"body:38B", "38B", "2", 93, 4, "body"⟩, ⟨"body:38B", "38B", "3", 93, 5, "body"⟩, ⟨"body:40", "40", "1", 95, 0, "body"⟩, ⟨"body:40C", "40C", "2", 98, 1, "body"⟩, ⟨"body:40F", "40F", "1", 101, 0, "body"⟩, ⟨"body:40F", "40F", "1", 101, 0, "body"⟩, ⟨"body:40F", "40F", "2", 101, 1, "body"⟩, ⟨"body:45A", "46", "", 111, 11, "body"⟩, ⟨"body:45A", "45A", "1", 108, 0, "body"⟩, ⟨"body:45B", "10", "", 16, 4, "body"⟩, ⟨"body:45B", "11A", "", 18, 1, "body"⟩, ⟨"body:45B", "11D", "", 21, 7, "body"⟩, ⟨"body:45B", "11E", "", 22, 7, "body"⟩, ⟨"body:45B", "11F", "", 23, 0, "body"⟩, ⟨"body:45B", "21", "", 40, 6, "body"⟩, ⟨"body:45B", "33", "", 74, 26, "body"⟩, ⟨"body:45B", "34", "", 76, 8, "body"⟩, ⟨"body:45B", "66", "", 147, 1, "body"⟩, ⟨"body:45B", "45B", "1", 109, 0, "body"⟩, ⟨"body:45B", "45B", "1B", 109, 8, "body"⟩, ⟨"body:45B", "45B", "1", 109, 0, "body"⟩, ⟨"body:45C", "45B", "", 109, 21, "body"⟩, ⟨"body:45C", "45B", "", 109, 21, "body"⟩, ⟨"body:46", "45B", "", 109, 21, "body"⟩, ⟨"body:47A", "47A", "1/a", 113, 1, "body"⟩, ⟨"body:47AA", "47AA", "3", 114, 2, "body"⟩, ⟨"body:47AA", "47AA", "4", 114, 7, "body"⟩, ⟨"body:47AA", "47AA", "4", 114, 7, "body"⟩, ⟨"body:47AA", "47AA", "4", 114, 7, "body"⟩, ⟨"body:47AAA", "47", "", 112, 2, "body"⟩, ⟨"body:47AB", "46", "1/c", 111, 11, "body"⟩, ⟨"body:47AB", "47", "1", 112, 0, "body"⟩, ⟨"body:48", "45B", "", 109, 21, "body"⟩, ⟨"body:48", "46", "", 111, 11, "body"⟩, ⟨"body:48", "48", "1A", 117, 8, "body"⟩, ⟨"body:49A", "49A", "1", 119, 0, "body"⟩, ⟨"body:49A", "49A", "2", 119, 5, "body"⟩, ⟨"body:49A", "49A", "2", 119, 5, "body"⟩, ⟨"body:49A", "49A", "4", 119, 7, "body"⟩, ⟨"body:49A", "49A", "2", 119, 5, "body"⟩, ⟨"body:49A", "49A", "2", 119, 5, "body"⟩, ⟨"body:49A", "49A", "4", 119, 7, "body"⟩, ⟨"body:49A", "49A", "5", 119, 10, "body"⟩, ⟨"body:50", "50", "1", 120, 0, "body"⟩, ⟨"body:50B", "50B", "1", 122, 0, "body"⟩, ⟨"body:52A", "14", "", 28, 12, "body"⟩, ⟨"body:52A", "14", "", 28, 12, "body"⟩, ⟨"body:52A", "52A", "1", 125, 0, "body"⟩, ⟨"body:52A", "52A", "2", 125, 1, "body"⟩, ⟨"body:52A", "52A", "2", 125, 1, "body"⟩, ⟨"body:56", "56", "2/b", 129, 7, "body"⟩, ⟨"body:56", "56", "1", 129, 0, "body"⟩, ⟨"body:56AB", "56B", "", 132, 2, "body"⟩, ⟨"body:56AB", "56AB", "1", 131, 0, "body"⟩, ⟨"body:56AB", "56AB", "1", 131, 0, "body"⟩, ⟨"body:56B", "32B", "", 72, 2, "body"⟩, ⟨"body:57", "57", "1", 134, 0, "body"⟩, ⟨"body:57", "57", "1", 134, 0, "body"⟩, ⟨"body:57", "57", "1", 134, 0, "body"⟩, ⟨"body:58", "58", "1", 135, 0, "body"⟩, ⟨"body:58", "58", "1", 135, 0, "body"⟩, ⟨"body:58A", "58A", "2", 136, 8, "body"⟩, ⟨"body:58A", "58A", "3", 136, 9, "body"⟩, ⟨"body:58A", "58A", "4", 136, 17, "body"⟩, ⟨"body:58B", "58", "", 135, 4, "body"⟩, ⟨"body:58B", "58B", "5", 137, 4, "body"⟩, ⟨"body:58B", "58B", "1", 137, 0, "body"⟩, ⟨"body:59", "14", "", 28, 12, "body"⟩, ⟨"body:59", "23", "", 43, 17, "body"⟩, ⟨"body:63", "62", "", 143, 1, "body"⟩, ⟨"body:67", "10", "", 16, 4, "body"⟩, ⟨"body:67", "10", "", 16, 4, "body"⟩, ⟨"body:67", "66", "", 147, 1, "body"⟩, ⟨"body:67A", "67", "", 148, 1, "body"⟩, ⟨"body:67A", "67A", "1", 149, 0, "body"⟩, ⟨"body:72B", "25", "", 45, 27, "body"⟩, ⟨"body:72B", "72B", "1", 156, 0, "body"⟩, ⟨"body:73", "73", "1", 159, 0, "body"⟩, ⟨"body:74", "30", "", 55, 19, "body"⟩, ⟨"body:74", "30", "", 55, 19, "body"⟩, ⟨"body:74A", "30A", "", 56, 4, "body"⟩, ⟨"body:75", "3", "", 2, 34, "body"⟩, ⟨"body:76", "76", "1", 163, 0, "body"⟩, ⟨"sch9:1", "6", "", 9, 9, "body"⟩, ⟨"sch12:1", "10", "", 16, 4, "body"⟩, ⟨"sch12:1", "3", "9AA", 2, 29, "body"⟩]
def instr_797_internalRefs : List InternalRef :=
  instr_797_internalRefs_0 ++ (instr_797_internalRefs_1)
def instr_797_externalRefs_0 : List (String × String × Nat) :=
  [("body:2", "ORD-XLIX-2001", 824), ("body:2", "ORD-XLIX-2001", 824), ("body:2", "ORD-XLIX-2001", 824), ("body:2", "ORD-XLIX-2001", 824), ("body:2", "ORD-LVII-1962", 726), ("body:2", "ORD-XLIX-2001", 824), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "ORD-XLIX-2001", 824), ("body:2", "ACT-IV-1969", 87), ("body:2", "ACT-XIX-2017", 374), ("body:2", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 950), ("body:2", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 950), ("body:2", "Islamabad Capital Territory (Tax on Services) Ordinance, 2001", 962), ("body:2", "ACT-IV-1969", 87), ("body:2", "ORD-XLIX-2001", 824), ("body:2", "ORD-XLIX-2001", 824), ("body:2", "ORD-XLIX-2001", 824), ("body:4", "ACT-IV-1969", 87), ("body:4", "ACT-IV-1969", 87), ("body:5", "ACT-IV-1969", 87), ("body:5", "ACT-IV-1969", 87), ("body:6", "ACT-IV-1969", 87), ("body:6", "ACT-XII-1992", 310), ("body:6", "Finance Act, 1998", 962), ("body:6", "ACT-IV-1969", 87), ("body:7", "ACT-IV-1969", 87), ("body:8", "ACT-IV-1969", 87), ("body:8B", "Companies Ordinance, 1984", 962), ("body:11B", "ORD-XLIX-2001", 824), ("body:11D", "ORD-XLIX-2001", 824), ("body:11D", "ORD-XLIX-2001", 824), ("body:22", "Companies Ordinance, 1984", 962), ("body:23", "ACT-IV-1969", 87), ("body:32A", "ORD-X-1961", 775), ("body:32A", "ACT-XIV-1966", 342), ("body:32B", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 950), ("body:32B", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 950), ("body:32B", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 950), ("body:32B", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 950), ("body:32B", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 950), ("body:32B", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 950), ("body:37", "ACT-V-1908", 165), ("body:37", "ACT-V-1908", 165), ("body:37", "ACT-XLV-1860", 399), ("body:37", "ACT-V-1908", 165), ("body:37A", "ACT-V-1908", 165), ("body:37A", "ACT-V-1898", 164), ("body:37A", "ACT-V-1898", 164), ("body:37A", "ACT-V-1898", 164), ("body:37B", "ACT-V-1898", 164), ("body:37B", "ACT-V-1898", 164), ("body:37D", "ACT-V-1898", 164), ("body:37E", "ACT-V-1898", 164), ("body:37F", "ACT-V-1898", 164), ("body:37F", "ACT-V-1898", 164), ("body:37I", "ACT-V-1898", 164), ("body:37I", "ACT-IX-1908", 106), ("body:40", "ACT-V-1898", 164), ("body:40C", "ACT-IV-1969", 87), ("body:40D", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:46", "ORD-XLIX-2001", 824), ("body:47", "ORD-XLIX-2001", 824), ("body:47A", "ACT-VII-2023", 236), ("body:47A", "ORD-XLIX-2001", 824), ("body:47AAA", "ACT-IX-1908", 106), ("body:47AAA", "Finance Act 2026", 962), ("body:47AB", "Tax Laws (Amendment) Act, 2024", 962), ("body:48", "ACT-V-1908", 165), ("body:56", "ACT-V-1908", 165), ("body:56", "ACT-V-1908", 165), ("body:56A", "ORD-XLIX-2001", 824), ("body:56AB", "ORD-VIII-2000", 771), ("body:56AB", "ORD-XVIII-1979", 846), ("body:56B", "ORD-XLIX-2001", 824), ("body:56B", "Freedom of Information Ordinance, 2002", 962), ("body:58", "ACT-XIX-2017", 374)]
def instr_797_externalRefs_1 : List (String × String × Nat) :=
  [("body:58A", "ORD-XLIX-2001", 824), ("body:58C", "ACT-XIX-2017", 374), ("body:62", "ACT-IV-1969", 87), ("body:67A", "ACT-III-2015", 69), ("body:71", "Finance Act, 1999", 962), ("body:74A", "Finance Act, 2018", 962), ("body:75", "ACT-IV-1969", 87), ("sch3:37", "ACT-IV-1969", 87), ("sch3:53", "ACT-IV-1969", 87), ("sch3:64", "ACT-IV-1969", 87), ("sch3:71", "ACT-IV-1969", 87), ("sch5:8A", "ACT-XXXV-2022", 642), ("sch6:47", "ACT-IV-1969", 87), ("sch6:59", "ACT-IV-1969", 87), ("sch6:100", "ACT-IV-1969", 87), ("sch6:100C", "ACT-IV-1969", 87), ("sch6:133", "ORD-II-1971", 678), ("sch6:145", "ACT-IV-1969", 87), ("sch6:148", "ACT-IV-1969", 87), ("sch6:148", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 950), ("sch6:148", "ORD-XLIX-2001", 824), ("sch6:152", "Constitution (Twenty-fifth Amendment) Act, 2018", 962), ("sch6:163", "ACT-IV-1969", 87), ("sch6:165", "ACT-IV-1969", 87), ("sch6:167", "ACT-IV-1969", 87), ("sch6:172", "ACT-IV-1969", 87), ("sch6:173", "ACT-IV-1969", 87), ("sch6:185", "ACT-IV-1969", 87), ("sch6:185", "ACT-IV-1969", 87), ("sch6:146", "ACT-IV-1969", 87), ("sch6:146", "ACT-IV-1969", 87), ("sch6:19", "ACT-IV-1969", 87), ("sch6:2", "ACT-IV-1969", 87), ("sch6:3", "ACT-IV-1969", 87), ("sch6:3", "ACT-IV-1969", 87), ("sch7:12", "ACT-IV-1969", 87), ("sch7:19", "SEZ Act, 2012", 962), ("sch7:11", "ACT-IV-1969", 87), ("sch7:11", "ACT-IV-1969", 87), ("sch7:5", "ACT-IV-1969", 87), ("sch7:5", "ACT-IV-1969", 87), ("sch8:81", "ACT-XXXI-1976", 603), ("sch8:82", "ACT-IV-1969", 87), ("sch8:90", "ACT-IV-1969", 87), ("sch8:4", "ACT-IV-1969", 87), ("sch11:1", "ORD-XLIX-2001", 824), ("sch11:2", "ORD-XLIX-2001", 824), ("sch11:4", "Taxpayers the Income Tax Ordinance, 2001", 962), ("sch12:1", "ACT-IV-1969", 87)]
def instr_797_externalRefs : List (String × String × Nat) :=
  instr_797_externalRefs_0 ++ (instr_797_externalRefs_1)
def instr_797_defRefs : List (String × String × Nat) :=
  []
def instr_797 : Instr :=
  { code := "ACT-VII-1990",
    title := "Sales Tax Act, 1990 (Same as on the official website of FBR dated 30-06-2026)",
    year := 1990,
    sections := instr_797_sections,
    defs := instr_797_defs,
    internalRefs := instr_797_internalRefs,
    externalRefs := instr_797_externalRefs,
    defRefs := instr_797_defRefs }
def instr_797_missing_sec_expected_0 : List (String × String) :=
  [("body:2", "114")]
theorem instr_797_missing_sec_0 : internalMissingSectionFaults ⟨"", "", 0, instr_797_sections, [], instr_797_internalRefs_0, [], []⟩ = instr_797_missing_sec_expected_0 := by decide +kernel
def instr_797_missing_sec_expected_1 : List (String × String) :=
  []
theorem instr_797_missing_sec_1 : internalMissingSectionFaults ⟨"", "", 0, instr_797_sections, [], instr_797_internalRefs_1, [], []⟩ = instr_797_missing_sec_expected_1 := by decide +kernel
theorem instr_797_missing_sec : internalMissingSectionFaults instr_797 = instr_797_missing_sec_expected_0 ++ (instr_797_missing_sec_expected_1) :=
  ((splitMissingSection instr_797 instr_797_sections instr_797_internalRefs_0 (instr_797_internalRefs_1) rfl rfl).trans
    (appEq instr_797_missing_sec_0 instr_797_missing_sec_1))
def instr_797_omitted_sec_expected_0 : List (String × String) :=
  []
theorem instr_797_omitted_sec_0 : internalOmittedSectionFaults ⟨"", "", 0, instr_797_sections, [], instr_797_internalRefs_0, [], []⟩ = instr_797_omitted_sec_expected_0 := by decide +kernel
def instr_797_omitted_sec_expected_1 : List (String × String) :=
  [("body:34", "11")]
theorem instr_797_omitted_sec_1 : internalOmittedSectionFaults ⟨"", "", 0, instr_797_sections, [], instr_797_internalRefs_1, [], []⟩ = instr_797_omitted_sec_expected_1 := by decide +kernel
theorem instr_797_omitted_sec : internalOmittedSectionFaults instr_797 = instr_797_omitted_sec_expected_0 ++ (instr_797_omitted_sec_expected_1) :=
  ((splitOmittedSection instr_797 instr_797_sections instr_797_internalRefs_0 (instr_797_internalRefs_1) rfl rfl).trans
    (appEq instr_797_omitted_sec_0 instr_797_omitted_sec_1))
def instr_797_missing_sub_expected_0 : List (String × String × String) :=
  []
theorem instr_797_missing_sub_0 : internalMissingSubFaults ⟨"", "", 0, instr_797_sections, [], instr_797_internalRefs_0, [], []⟩ = instr_797_missing_sub_expected_0 := by decide +kernel
def instr_797_missing_sub_expected_1 : List (String × String × String) :=
  [("body:33", "33", "9A"), ("body:47AB", "46", "1/c")]
theorem instr_797_missing_sub_1 : internalMissingSubFaults ⟨"", "", 0, instr_797_sections, [], instr_797_internalRefs_1, [], []⟩ = instr_797_missing_sub_expected_1 := by decide +kernel
theorem instr_797_missing_sub : internalMissingSubFaults instr_797 = instr_797_missing_sub_expected_0 ++ (instr_797_missing_sub_expected_1) :=
  ((splitMissingSub instr_797 instr_797_sections instr_797_internalRefs_0 (instr_797_internalRefs_1) rfl rfl).trans
    (appEq instr_797_missing_sub_0 instr_797_missing_sub_1))
def instr_797_omitted_sub_expected_0 : List (String × String × String) :=
  [("body:3", "3", "4")]
theorem instr_797_omitted_sub_0 : internalOmittedSubFaults ⟨"", "", 0, instr_797_sections, [], instr_797_internalRefs_0, [], []⟩ = instr_797_omitted_sub_expected_0 := by decide +kernel
def instr_797_omitted_sub_expected_1 : List (String × String × String) :=
  []
theorem instr_797_omitted_sub_1 : internalOmittedSubFaults ⟨"", "", 0, instr_797_sections, [], instr_797_internalRefs_1, [], []⟩ = instr_797_omitted_sub_expected_1 := by decide +kernel
theorem instr_797_omitted_sub : internalOmittedSubFaults instr_797 = instr_797_omitted_sub_expected_0 ++ (instr_797_omitted_sub_expected_1) :=
  ((splitOmittedSub instr_797 instr_797_sections instr_797_internalRefs_0 (instr_797_internalRefs_1) rfl rfl).trans
    (appEq instr_797_omitted_sub_0 instr_797_omitted_sub_1))
def instr_797_external_expected_0 : List (String × String) :=
  [("body:2", "Companies Ordinance, 1984"), ("body:2", "Islamabad Capital Territory (Tax on Services) Ordinance, 2001"), ("body:6", "Finance Act, 1998"), ("body:8B", "Companies Ordinance, 1984"), ("body:22", "Companies Ordinance, 1984"), ("body:40D", "the Constitution of the Islamic Republic of Pakistan"), ("body:47AAA", "Finance Act 2026"), ("body:47AB", "Tax Laws (Amendment) Act, 2024"), ("body:56B", "Freedom of Information Ordinance, 2002")]
theorem instr_797_external_0 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_797_externalRefs_0, []⟩ = instr_797_external_expected_0 := by decide +kernel
def instr_797_external_expected_1 : List (String × String) :=
  [("body:71", "Finance Act, 1999"), ("body:74A", "Finance Act, 2018"), ("sch6:152", "Constitution (Twenty-fifth Amendment) Act, 2018"), ("sch7:19", "SEZ Act, 2012"), ("sch11:4", "Taxpayers the Income Tax Ordinance, 2001")]
theorem instr_797_external_1 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_797_externalRefs_1, []⟩ = instr_797_external_expected_1 := by decide +kernel
theorem instr_797_external : externalFaults statuteIndex statuteIndexTree instr_797 = instr_797_external_expected_0 ++ (instr_797_external_expected_1) :=
  ((splitExternal statuteIndex statuteIndexTree instr_797 instr_797_externalRefs_0 (instr_797_externalRefs_1) rfl).trans
    (appEq instr_797_external_0 instr_797_external_1))
theorem instr_797_defrefs : defRefFaults instr_797 = [] := by decide +kernel
theorem instr_797_dup_secs : duplicateSectionKeys instr_797 = ["sch6:1", "sch6:2", "sch6:3", "sch6:4", "sch6:5", "sch6:6", "sch6:7", "sch6:8", "sch6:9", "sch6:10", "sch6:11", "sch6:12", "sch6:13", "sch6:14", "sch6:15", "sch6:16", "sch6:17", "sch6:18", "sch6:19", "sch6:20", "sch6:21", "sch6:22", "sch6:23", "sch6:24", "sch6:25", "sch6:1", "sch6:2", "sch6:3", "sch6:4", "sch6:5", "sch6:6", "sch6:7", "sch6:1", "sch6:2", "sch6:3", "sch6:4", "sch6:5", "sch6:6", "sch6:7", "sch6:8", "sch6:9", "sch6:10", "sch6:1", "sch6:2", "sch6:3", "sch6:4", "sch6:5", "sch6:6", "sch6:7", "sch6:8", "sch6:9", "sch6:10", "sch6:11", "sch6:1", "sch6:2", "sch6:1", "sch6:2", "sch6:3", "sch6:4", "sch6:5", "sch6:6", "sch6:7", "sch6:8", "sch6:9", "sch6:10", "sch6:11", "sch6:12", "sch6:1", "sch6:2", "sch6:3", "sch6:4", "sch6:5", "sch6:6", "sch6:7", "sch6:8", "sch6:9", "sch6:10", "sch6:11", "sch6:12", "sch6:13", "sch6:14", "sch6:15", "sch6:16", "sch6:17", "sch6:18", "sch6:2", "sch6:146", "sch6:1", "sch6:2", "sch6:3", "sch6:4", "sch6:5", "sch6:6", "sch6:7", "sch6:9", "sch6:10", "sch6:11", "sch6:12", "sch6:13", "sch6:14", "sch6:15", "sch6:16", "sch6:17", "sch6:18", "sch6:19", "sch6:20", "sch6:21", "sch6:22", "sch6:23", "sch6:24", "sch6:25", "sch6:26", "sch6:27", "sch6:28", "sch6:29", "sch6:30", "sch6:31", "sch6:32", "sch6:33", "sch6:34", "sch6:35", "sch6:36", "sch6:37", "sch6:38", "sch6:39", "sch6:51", "sch6:52", "sch6:53", "sch6:54", "sch6:55", "sch6:56", "sch6:57", "sch6:1", "sch6:2", "sch6:3", "sch7:2", "sch7:1", "sch7:2", "sch7:3", "sch7:4", "sch7:5", "sch7:6", "sch7:7", "sch7:8", "sch7:9", "sch7:10", "sch7:11", "sch7:1", "sch7:2", "sch7:3", "sch7:4", "sch7:5", "sch7:17", "sch8:1", "sch8:2", "sch8:3", "sch8:4", "sch9:1", "sch10:1", "sch10:2", "sch10:3", "sch12:1"] := by decide +kernel
def instr_797_dup_subs_expected_0 : List (String × String) := []
theorem instr_797_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_797_sections_0, [], [], [], []⟩ = instr_797_dup_subs_expected_0 := by decide +kernel
def instr_797_dup_subs_expected_1 : List (String × String) := [("body:2", "22"), ("body:2", "35/a"), ("body:2", "35/b"), ("body:2", "35/c")]
theorem instr_797_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_797_sections_1, [], [], [], []⟩ = instr_797_dup_subs_expected_1 := by decide +kernel
def instr_797_dup_subs_expected_2 : List (String × String) := []
theorem instr_797_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_797_sections_2, [], [], [], []⟩ = instr_797_dup_subs_expected_2 := by decide +kernel
def instr_797_dup_subs_expected_3 : List (String × String) := [("body:25", "9"), ("body:33", "1"), ("body:33", "1"), ("body:33", "1"), ("body:33", "1/ii"), ("body:33", "1"), ("body:33", "1"), ("body:33", "1"), ("body:33", "1/ii"), ("body:33", "1"), ("body:33", "1"), ("body:33", "1"), ("body:33", "1"), ("body:33", "1/iii"), ("body:33", "1")]
theorem instr_797_dup_subs_3 : duplicateSubPaths ⟨"", "", 0, instr_797_sections_3, [], [], [], []⟩ = instr_797_dup_subs_expected_3 := by decide +kernel
def instr_797_dup_subs_expected_4 : List (String × String) := [("body:37A", "8/b")]
theorem instr_797_dup_subs_4 : duplicateSubPaths ⟨"", "", 0, instr_797_sections_4, [], [], [], []⟩ = instr_797_dup_subs_expected_4 := by decide +kernel
def instr_797_dup_subs_expected_5 : List (String × String) := []
theorem instr_797_dup_subs_5 : duplicateSubPaths ⟨"", "", 0, instr_797_sections_5, [], [], [], []⟩ = instr_797_dup_subs_expected_5 := by decide +kernel
def instr_797_dup_subs_expected_6 : List (String × String) := [("sch5:12", "xi"), ("sch6:100", "i"), ("sch6:100", "ii"), ("sch6:100", "iii"), ("sch6:100", "iv")]
theorem instr_797_dup_subs_6 : duplicateSubPaths ⟨"", "", 0, instr_797_sections_6, [], [], [], []⟩ = instr_797_dup_subs_expected_6 := by decide +kernel
def instr_797_dup_subs_expected_7 : List (String × String) := [("sch6:145", "vii"), ("sch6:145", "iii"), ("sch6:185", "1"), ("sch6:146", "1")]
theorem instr_797_dup_subs_7 : duplicateSubPaths ⟨"", "", 0, instr_797_sections_7, [], [], [], []⟩ = instr_797_dup_subs_expected_7 := by decide +kernel
def instr_797_dup_subs_expected_8 : List (String × String) := [("sch7:5", "1"), ("sch12:1", "1")]
theorem instr_797_dup_subs_8 : duplicateSubPaths ⟨"", "", 0, instr_797_sections_8, [], [], [], []⟩ = instr_797_dup_subs_expected_8 := by decide +kernel
theorem instr_797_dup_subs : duplicateSubPaths instr_797 = instr_797_dup_subs_expected_0 ++ (instr_797_dup_subs_expected_1 ++ (instr_797_dup_subs_expected_2 ++ (instr_797_dup_subs_expected_3 ++ (instr_797_dup_subs_expected_4 ++ (instr_797_dup_subs_expected_5 ++ (instr_797_dup_subs_expected_6 ++ (instr_797_dup_subs_expected_7 ++ (instr_797_dup_subs_expected_8)))))))) := ((splitDupSub instr_797_sections_0 (instr_797_sections_1 ++ (instr_797_sections_2 ++ (instr_797_sections_3 ++ (instr_797_sections_4 ++ (instr_797_sections_5 ++ (instr_797_sections_6 ++ (instr_797_sections_7 ++ (instr_797_sections_8))))))))).trans (appEq instr_797_dup_subs_0 ((splitDupSub instr_797_sections_1 (instr_797_sections_2 ++ (instr_797_sections_3 ++ (instr_797_sections_4 ++ (instr_797_sections_5 ++ (instr_797_sections_6 ++ (instr_797_sections_7 ++ (instr_797_sections_8)))))))).trans (appEq instr_797_dup_subs_1 ((splitDupSub instr_797_sections_2 (instr_797_sections_3 ++ (instr_797_sections_4 ++ (instr_797_sections_5 ++ (instr_797_sections_6 ++ (instr_797_sections_7 ++ (instr_797_sections_8))))))).trans (appEq instr_797_dup_subs_2 ((splitDupSub instr_797_sections_3 (instr_797_sections_4 ++ (instr_797_sections_5 ++ (instr_797_sections_6 ++ (instr_797_sections_7 ++ (instr_797_sections_8)))))).trans (appEq instr_797_dup_subs_3 ((splitDupSub instr_797_sections_4 (instr_797_sections_5 ++ (instr_797_sections_6 ++ (instr_797_sections_7 ++ (instr_797_sections_8))))).trans (appEq instr_797_dup_subs_4 ((splitDupSub instr_797_sections_5 (instr_797_sections_6 ++ (instr_797_sections_7 ++ (instr_797_sections_8)))).trans (appEq instr_797_dup_subs_5 ((splitDupSub instr_797_sections_6 (instr_797_sections_7 ++ (instr_797_sections_8))).trans (appEq instr_797_dup_subs_6 ((splitDupSub instr_797_sections_7 (instr_797_sections_8)).trans (appEq instr_797_dup_subs_7 instr_797_dup_subs_8))))))))))))))))
theorem instr_797_body_gaps : bodySectionGaps instr_797 = [] := by decide +kernel

end PkLaw.Gen
