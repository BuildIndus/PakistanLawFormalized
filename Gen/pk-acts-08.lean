-- shard-weight: 71922 heavy=false
-- Generated shard pk-acts-08 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-XII-1968, ACT-XIX-2010, ORD-XXXI-1971, ACT-XXX-2017, ORD-XXXVIII-2000, ACT-XI-2018, ORD-XLIV-1961, ORD-V-2003, ACT-IX-1872, ORD-XXXII-1965, ACT-XXV-1997, ORD-XXIV-2001, ACT-LII-1976, ORD-XXXIV-1960, ORD-XXXIV-1962, ORD-L-2000, ACT-IX-2018, ACT-XXXII-2016, ORD-XIII-1978, ACT-XIV-1966, ACT-XVII-2017, ACT-XXXVIII-1957, ACT-XIV-1923, ACT-XXIII-1918, ORD-II-1944, ACT-XII-1925, ORD-XXXI-1977, ACT-XX-1926, ORD-LXIV-2002, ACT-III-1923, ACT-XIII-2015, ACT-VII-1870, ACT-XLVI-2021, ACT-XI-2015, ACT-XVII-1976, ACT-XIV-1908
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

-- ACT-XII-1968: Companies Profits (Workers Participation) Act, 1968
def instr_115_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:company", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"d", .inForce⟩, ⟨"dd", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:scheme", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "8A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, [⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, [⟨"a", .inForce⟩, ⟨"f", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "9", .inForce, []⟩,
   ⟨"sch1", "10", .inForce, []⟩,
   ⟨"sch1", "11", .inForce, []⟩,
   ⟨"sch1", "12", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "13", .inForce, []⟩,
   ⟨"sch1", "14", .inForce, []⟩,
   ⟨"sch1", "15", .inForce, []⟩,
   ⟨"sch1", "16", .inForce, []⟩]
def instr_115_defs : List String :=
  ["company", "Fund", "rules", "scheme"]
def instr_115_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 15, "body"⟩, ⟨"body:2", "3", "", 2, 5, "body"⟩, ⟨"body:3", "3", "1/b", 2, 2, "body"⟩, ⟨"body:4", "3", "", 2, 5, "body"⟩, ⟨"body:4", "4", "7", 3, 8, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:8A", "3", "", 2, 5, "body"⟩]
def instr_115_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Act, 1913", 962), ("body:2", "Industrial Relations Ordinance, 2002", 962), ("body:7", "ACT-IV-1936", 84), ("sch1:3", "Workers Ordinance, 1969", 962), ("sch1:3", "ORD-XXXVI-1971", 935), ("sch1:3", "ACT-IV-1936", 84)]
def instr_115_defRefs : List (String × String × Nat) :=
  []
def instr_115 : Instr :=
  { code := "ACT-XII-1968",
    title := "Companies Profits (Workers Participation) Act, 1968",
    year := 1968,
    sections := instr_115_sections,
    defs := instr_115_defs,
    internalRefs := instr_115_internalRefs,
    externalRefs := instr_115_externalRefs,
    defRefs := instr_115_defRefs }
theorem instr_115_missing_sec : internalMissingSectionFaults instr_115 = [] := by decide +kernel
theorem instr_115_omitted_sec : internalOmittedSectionFaults instr_115 = [] := by decide +kernel
theorem instr_115_missing_sub : internalMissingSubFaults instr_115 = [] := by decide +kernel
theorem instr_115_omitted_sub : internalOmittedSubFaults instr_115 = [] := by decide +kernel
theorem instr_115_external : externalFaults statuteIndex statuteIndexTree instr_115 = [("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Act, 1913"), ("body:2", "Industrial Relations Ordinance, 2002"), ("sch1:3", "Workers Ordinance, 1969")] := by decide +kernel
theorem instr_115_defrefs : defRefFaults instr_115 = [] := by decide +kernel
theorem instr_115_dup_secs : duplicateSectionKeys instr_115 = ["sch1:2", "sch1:3"] := by decide +kernel
theorem instr_115_dup_subs : duplicateSubPaths instr_115 = [] := by decide +kernel
theorem instr_115_body_gaps : bodySectionGaps instr_115 = [] := by decide +kernel

-- ACT-XIX-2010: Competition Act, 2010
def instr_116_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:acquisition", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:agreement", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:goods", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:merger", .inForce⟩, ⟨"def:merge", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:Minister", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:Ordinance", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:relevant market", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:services", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:Tribunal", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:undertaking", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/a", .inForce⟩, ⟨"10/b", .inForce⟩, ⟨"10/c", .inForce⟩, ⟨"10/d", .inForce⟩, ⟨"10/prov", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/a", .inForce⟩, ⟨"11/b", .inForce⟩, ⟨"11/c", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"14/a", .inForce⟩, ⟨"14/b", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩, ⟨"6/f", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_116_sections_1 : List Section :=
  [⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"3", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/expl", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/d/i", .inForce⟩, ⟨"2/d/ii", .inForce⟩, ⟨"2/d/iii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/a/i", .inForce⟩, ⟨"5/a/ii", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, []⟩]
def instr_116_sections : List Section :=
  instr_116_sections_0 ++ (instr_116_sections_1)
def instr_116_defs : List String :=
  ["acquisition", "agreement", "Chairman", "Commission", "goods", "Member", "merger", "merge", "Minister", "Ordinance", "relevant market", "regulations", "rules", "services", "Tribunal", "undertaking"]
def instr_116_internalRefs : List InternalRef :=
  [⟨"body:2", "12", "", 11, 3, "body"⟩, ⟨"body:3", "3", "2", 2, 1, "body"⟩, ⟨"body:4", "5", "", 4, 5, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "4", "", 3, 11, "body"⟩, ⟨"body:5", "9", "", 8, 5, "body"⟩, ⟨"body:5", "55", "", 54, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "9", "", 8, 5, "body"⟩, ⟨"body:7", "9", "", 8, 5, "body"⟩, ⟨"body:11", "31", "", 30, 9, "body"⟩, ⟨"body:11", "3", "", 2, 11, "body"⟩, ⟨"body:11", "31", "", 30, 9, "body"⟩, ⟨"body:11", "11", "3", 10, 2, "body"⟩, ⟨"body:11", "11", "6", 10, 5, "body"⟩, ⟨"body:11", "11", "10", 10, 9, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "4", 10, 3, "body"⟩, ⟨"body:19", "14", "6", 13, 7, "body"⟩, ⟨"body:19", "19", "2", 18, 1, "body"⟩, ⟨"body:22", "22", "1", 21, 0, "body"⟩, ⟨"body:25", "25", "2", 24, 1, "body"⟩, ⟨"body:25", "25", "4", 24, 5, "body"⟩, ⟨"body:25", "25", "5", 24, 8, "body"⟩, ⟨"body:25", "25", "6", 24, 9, "body"⟩, ⟨"body:25", "25", "4/a", 24, 6, "body"⟩, ⟨"body:25", "25", "4", 24, 5, "body"⟩, ⟨"body:26", "26", "1", 25, 0, "body"⟩, ⟨"body:30", "31", "", 30, 9, "body"⟩, ⟨"body:30", "38", "", 37, 14, "body"⟩, ⟨"body:30", "30", "1", 29, 0, "body"⟩, ⟨"body:30", "30", "1", 29, 0, "body"⟩, ⟨"body:31", "4", "", 3, 11, "body"⟩, ⟨"body:31", "10", "", 9, 6, "body"⟩, ⟨"body:31", "11", "i", 10, 24, "body"⟩, ⟨"body:32", "30", "", 29, 8, "body"⟩, ⟨"body:32", "31", "", 30, 9, "body"⟩, ⟨"body:32", "32", "1", 31, 0, "body"⟩, ⟨"body:34", "34", "1", 33, 0, "body"⟩, ⟨"body:34", "34", "2/a", 33, 2, "body"⟩, ⟨"body:34", "34", "2/a", 33, 2, "body"⟩, ⟨"body:34", "34", "1", 33, 0, "body"⟩, ⟨"body:34", "34", "2", 33, 1, "body"⟩, ⟨"body:34", "34", "3", 33, 7, "body"⟩, ⟨"body:34", "34", "2", 33, 1, "body"⟩, ⟨"body:35", "34", "", 33, 14, "body"⟩, ⟨"body:35", "35", "1", 34, 0, "body"⟩, ⟨"body:35", "35", "2", 34, 2, "body"⟩, ⟨"body:35", "35", "3", 34, 3, "body"⟩, ⟨"body:35", "35", "4", 34, 4, "body"⟩, ⟨"body:37", "30", "", 29, 8, "body"⟩, ⟨"body:37", "37", "1", 36, 0, "body"⟩, ⟨"body:37", "37", "2", 36, 1, "body"⟩, ⟨"body:38", "40", "", 39, 15, "body"⟩, ⟨"body:38", "38", "1", 37, 0, "body"⟩, ⟨"body:39", "38", "", 37, 14, "body"⟩, ⟨"body:39", "38", "", 37, 14, "body"⟩, ⟨"body:39", "39", "1", 38, 0, "body"⟩, ⟨"body:40", "40", "1", 39, 0, "body"⟩, ⟨"body:40", "40", "2", 39, 1, "body"⟩, ⟨"body:40", "40", "4", 39, 10, "body"⟩, ⟨"body:40", "40", "2", 39, 1, "body"⟩, ⟨"body:41", "41", "1", 40, 0, "body"⟩, ⟨"body:47", "47", "1", 46, 0, "body"⟩, ⟨"body:48", "35", "3", 34, 3, "body"⟩, ⟨"body:51", "51", "1", 50, 0, "body"⟩, ⟨"body:51", "51", "1", 50, 0, "body"⟩, ⟨"body:51", "51", "1", 50, 0, "body"⟩, ⟨"body:51", "51", "6", 50, 12, "body"⟩, ⟨"body:51", "51", "6", 50, 12, "body"⟩, ⟨"body:51", "51", "7", 50, 16, "body"⟩, ⟨"body:51", "51", "4", 50, 6, "body"⟩, ⟨"body:51", "51", "5", 50, 7, "body"⟩, ⟨"body:51", "51", "7", 50, 16, "body"⟩, ⟨"body:51", "51", "8", 50, 17, "body"⟩, ⟨"body:51", "51", "1", 50, 0, "body"⟩, ⟨"body:52", "49", "", 48, 0, "body"⟩, ⟨"body:52", "52", "a", 51, 0, "body"⟩, ⟨"body:53", "35", "3", 34, 3, "body"⟩, ⟨"body:57", "57", "2", 56, 1, "body"⟩, ⟨"body:58", "58", "2", 57, 1, "body"⟩, ⟨"body:61", "61", "c", 60, 2, "body"⟩]
def instr_116_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Ordinance, 1984", 962), ("body:27", "ACT-XLV-1860", 399), ("body:33", "ACT-V-1908", 165), ("body:33", "ACT-XLV-1860", 399), ("body:33", "ACT-XLV-1860", 399), ("body:33", "ACT-V-1898", 164), ("body:40", "ACT-V-1908", 165), ("body:46", "ACT-V-1908", 165), ("body:61", "Monopolies and Restrictive Trade Practices (Control and Prevention) Ordinance, 1970", 962)]
def instr_116_defRefs : List (String × String × Nat) :=
  []
def instr_116 : Instr :=
  { code := "ACT-XIX-2010",
    title := "Competition Act, 2010",
    year := 2010,
    sections := instr_116_sections,
    defs := instr_116_defs,
    internalRefs := instr_116_internalRefs,
    externalRefs := instr_116_externalRefs,
    defRefs := instr_116_defRefs }
theorem instr_116_missing_sec : internalMissingSectionFaults instr_116 = [] := by decide +kernel
theorem instr_116_omitted_sec : internalOmittedSectionFaults instr_116 = [] := by decide +kernel
theorem instr_116_missing_sub : internalMissingSubFaults instr_116 = [("body:31", "11", "i")] := by decide +kernel
theorem instr_116_omitted_sub : internalOmittedSubFaults instr_116 = [] := by decide +kernel
theorem instr_116_external : externalFaults statuteIndex statuteIndexTree instr_116 = [("body:2", "Companies Ordinance, 1984"), ("body:61", "Monopolies and Restrictive Trade Practices (Control and Prevention) Ordinance, 1970")] := by decide +kernel
theorem instr_116_defrefs : defRefFaults instr_116 = [] := by decide +kernel
theorem instr_116_dup_secs : duplicateSectionKeys instr_116 = [] := by decide +kernel
def instr_116_dup_subs_expected_0 : List (String × String) := []
theorem instr_116_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_116_sections_0, [], [], [], []⟩ = instr_116_dup_subs_expected_0 := by decide +kernel
def instr_116_dup_subs_expected_1 : List (String × String) := [("body:34", "3")]
theorem instr_116_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_116_sections_1, [], [], [], []⟩ = instr_116_dup_subs_expected_1 := by decide +kernel
theorem instr_116_dup_subs : duplicateSubPaths instr_116 = instr_116_dup_subs_expected_0 ++ (instr_116_dup_subs_expected_1) := ((splitDupSub instr_116_sections_0 (instr_116_sections_1)).trans (appEq instr_116_dup_subs_0 instr_116_dup_subs_1))
theorem instr_116_body_gaps : bodySectionGaps instr_116 = [] := by decide +kernel

-- ORD-XXXI-1971: Compulsory Service in the Armed Forces Ordinance, 1971
def instr_117_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Armed Forces", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:essential persons", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:ex-servicemen", .inForce⟩, ⟨"dd", .inForce⟩, ⟨"def:Inducting Authority", .inForce⟩, ⟨"e", .inForce⟩, ⟨"ee", .inForce⟩, ⟨"def:Interview Board", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Manpower Tribunal", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Service Headquarters", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/expl", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "9A", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/bb", .inForce⟩, ⟨"1/bbb", .inForce⟩, ⟨"1/bbbb", .inForce⟩, ⟨"1/bbbbb", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "13", .omitted, []⟩]
def instr_117_defs : List String :=
  ["Armed Forces", "Code", "essential persons", "ex-servicemen", "Inducting Authority", "Interview Board", "Manpower Tribunal", "prescribed", "Service Headquarters"]
def instr_117_internalRefs : List InternalRef :=
  [⟨"body:1", "9", "", 8, 12, "body"⟩, ⟨"body:1", "10", "", 10, 13, "body"⟩, ⟨"body:4", "5", "", 4, 0, "body"⟩, ⟨"body:4", "6", "", 5, 4, "body"⟩, ⟨"body:4", "8", "", 7, 2, "body"⟩, ⟨"body:4", "10", "", 10, 13, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "4", 3, 3, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "2", 3, 1, "body"⟩, ⟨"body:5", "4", "", 3, 8, "body"⟩, ⟨"body:8", "4", "1", 3, 0, "body"⟩, ⟨"body:9", "4", "4", 3, 3, "body"⟩, ⟨"body:9", "10", "", 10, 13, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "2", 8, 4, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "2", 8, 4, "body"⟩, ⟨"body:9", "9", "2", 8, 4, "body"⟩, ⟨"body:9", "9", "3/b", 8, 7, "body"⟩, ⟨"body:9", "9", "3/a", 8, 6, "body"⟩, ⟨"body:9", "9", "3", 8, 5, "body"⟩, ⟨"body:9", "9", "4", 8, 8, "body"⟩, ⟨"body:9A", "3", "", 2, 4, "body"⟩, ⟨"body:10", "4", "", 3, 8, "body"⟩, ⟨"body:10", "4", "4", 3, 3, "body"⟩, ⟨"body:10", "9", "2", 8, 4, "body"⟩, ⟨"body:10", "9", "2", 8, 4, "body"⟩]
def instr_117_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:2", "ORD-X-1948", 773), ("body:2", "ORD-XXXII-1965", 916), ("body:3", "Medical and Dental Council Ordinance, 1962", 962), ("body:10", "ACT-V-1898", 164)]
def instr_117_defRefs : List (String × String × Nat) :=
  []
def instr_117 : Instr :=
  { code := "ORD-XXXI-1971",
    title := "Compulsory Service in the Armed Forces Ordinance, 1971",
    year := 1971,
    sections := instr_117_sections,
    defs := instr_117_defs,
    internalRefs := instr_117_internalRefs,
    externalRefs := instr_117_externalRefs,
    defRefs := instr_117_defRefs }
theorem instr_117_missing_sec : internalMissingSectionFaults instr_117 = [] := by decide +kernel
theorem instr_117_omitted_sec : internalOmittedSectionFaults instr_117 = [] := by decide +kernel
theorem instr_117_missing_sub : internalMissingSubFaults instr_117 = [] := by decide +kernel
theorem instr_117_omitted_sub : internalOmittedSubFaults instr_117 = [] := by decide +kernel
theorem instr_117_external : externalFaults statuteIndex statuteIndexTree instr_117 = [("body:3", "Medical and Dental Council Ordinance, 1962")] := by decide +kernel
theorem instr_117_defrefs : defRefFaults instr_117 = [] := by decide +kernel
theorem instr_117_dup_secs : duplicateSectionKeys instr_117 = [] := by decide +kernel
theorem instr_117_dup_subs : duplicateSubPaths instr_117 = [] := by decide +kernel
theorem instr_117_body_gaps : bodySectionGaps instr_117 = [] := by decide +kernel

-- ACT-XXX-2017: Compulsory Teaching of the Holy Quran Act, 2017
def instr_118_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:educational institution", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Naazrah Quran", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩]
def instr_118_defs : List String :=
  ["educational institution", "Naazrah Quran", "prescribed", "rules"]
def instr_118_internalRefs : List InternalRef :=
  []
def instr_118_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXIV-2012", 539)]
def instr_118_defRefs : List (String × String × Nat) :=
  []
def instr_118 : Instr :=
  { code := "ACT-XXX-2017",
    title := "Compulsory Teaching of the Holy Quran Act, 2017",
    year := 2017,
    sections := instr_118_sections,
    defs := instr_118_defs,
    internalRefs := instr_118_internalRefs,
    externalRefs := instr_118_externalRefs,
    defRefs := instr_118_defRefs }
theorem instr_118_missing_sec : internalMissingSectionFaults instr_118 = [] := by decide +kernel
theorem instr_118_omitted_sec : internalOmittedSectionFaults instr_118 = [] := by decide +kernel
theorem instr_118_missing_sub : internalMissingSubFaults instr_118 = [] := by decide +kernel
theorem instr_118_omitted_sub : internalOmittedSubFaults instr_118 = [] := by decide +kernel
theorem instr_118_external : externalFaults statuteIndex statuteIndexTree instr_118 = [] := by decide +kernel
theorem instr_118_defrefs : defRefFaults instr_118 = [] := by decide +kernel
theorem instr_118_dup_secs : duplicateSectionKeys instr_118 = [] := by decide +kernel
theorem instr_118_dup_subs : duplicateSubPaths instr_118 = [] := by decide +kernel
theorem instr_118_body_gaps : bodySectionGaps instr_118 = [] := by decide +kernel

-- ORD-XXXVIII-2000: COMSATS Institute of Information Technology Ordinance, 2000
def instr_119_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:COMSATS", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:Patron", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:Rector", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:Statutes", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:teacher", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩]⟩]
def instr_119_sections_1 : List Section :=
  [⟨"sch1", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩]⟩,
   ⟨"sch1", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"sch1", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩]⟩,
   ⟨"sch1", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩]
def instr_119_sections : List Section :=
  instr_119_sections_0 ++ (instr_119_sections_1)
def instr_119_defs : List String :=
  ["Academic Council", "Authority", "Board", "Chancellor", "COMSATS", "Dean", "Department", "Director", "Faculty", "Institute", "Patron", "prescribed", "Rector", "Statutes", "teacher"]
def instr_119_internalRefs : List InternalRef :=
  [⟨"body:2", "7", "", 6, 5, "body"⟩, ⟨"body:2", "13", "", 12, 15, "body"⟩, ⟨"body:27", "26", "", 25, 8, "body"⟩]
def instr_119_externalRefs : List (String × String × Nat) :=
  []
def instr_119_defRefs : List (String × String × Nat) :=
  []
def instr_119 : Instr :=
  { code := "ORD-XXXVIII-2000",
    title := "COMSATS Institute of Information Technology Ordinance, 2000",
    year := 2000,
    sections := instr_119_sections,
    defs := instr_119_defs,
    internalRefs := instr_119_internalRefs,
    externalRefs := instr_119_externalRefs,
    defRefs := instr_119_defRefs }
theorem instr_119_missing_sec : internalMissingSectionFaults instr_119 = [] := by decide +kernel
theorem instr_119_omitted_sec : internalOmittedSectionFaults instr_119 = [] := by decide +kernel
theorem instr_119_missing_sub : internalMissingSubFaults instr_119 = [] := by decide +kernel
theorem instr_119_omitted_sub : internalOmittedSubFaults instr_119 = [] := by decide +kernel
theorem instr_119_external : externalFaults statuteIndex statuteIndexTree instr_119 = [] := by decide +kernel
theorem instr_119_defrefs : defRefFaults instr_119 = [] := by decide +kernel
theorem instr_119_dup_secs : duplicateSectionKeys instr_119 = [] := by decide +kernel
def instr_119_dup_subs_expected_0 : List (String × String) := []
theorem instr_119_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_119_sections_0, [], [], [], []⟩ = instr_119_dup_subs_expected_0 := by decide +kernel
def instr_119_dup_subs_expected_1 : List (String × String) := []
theorem instr_119_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_119_sections_1, [], [], [], []⟩ = instr_119_dup_subs_expected_1 := by decide +kernel
theorem instr_119_dup_subs : duplicateSubPaths instr_119 = instr_119_dup_subs_expected_0 ++ (instr_119_dup_subs_expected_1) := ((splitDupSub instr_119_sections_0 (instr_119_sections_1)).trans (appEq instr_119_dup_subs_0 instr_119_dup_subs_1))
theorem instr_119_body_gaps : bodySectionGaps instr_119 = [] := by decide +kernel

-- ACT-XI-2018: COMSATS University Islamabad Act, 2018
def instr_120_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Affiliated college", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Campus", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:College", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:COMSATS", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Constituent college", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:Pro-Chancellor", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:Pro-Rector", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:Rector", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:Representation Committees", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:Senate", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:Teachers", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"def:University Teacher", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"xxxi", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"1/b/viii", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_120_sections_1 : List Section :=
  [⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_120_sections : List Section :=
  instr_120_sections_0 ++ (instr_120_sections_1)
def instr_120_defs : List String :=
  ["Academic Council", "Affiliated college", "Authority", "Campus", "Chairman", "Chancellor", "College", "Commission", "COMSATS", "Constituent college", "Dean", "Department", "Faculty", "Government", "prescribed", "Principal", "Pro-Chancellor", "Pro-Rector", "Rector", "Representation Committees", "Review Panel", "Search Committee", "Senate", "Rules", "Syndicate", "Teachers", "University", "University Teacher"]
def instr_120_internalRefs : List InternalRef :=
  [⟨"body:2", "25", "", 24, 14, "body"⟩, ⟨"body:2", "8", "", 7, 8, "body"⟩, ⟨"body:2", "12", "", 11, 10, "body"⟩, ⟨"body:8", "19", "", 18, 19, "body"⟩, ⟨"body:18", "25", "", 24, 14, "body"⟩, ⟨"body:18", "18", "1/h", 17, 9, "body"⟩, ⟨"body:18", "18", "1/i", 17, 10, "body"⟩, ⟨"body:18", "18", "1/j", 17, 11, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:18", "18", "1/h", 17, 9, "body"⟩, ⟨"body:18", "18", "1/i", 17, 10, "body"⟩, ⟨"body:19", "27", "", 26, 19, "body"⟩, ⟨"body:19", "28", "", 27, 13, "body"⟩, ⟨"body:21", "7", "j", 6, 9, "body"⟩, ⟨"body:21", "25", "", 24, 14, "body"⟩, ⟨"body:21", "21", "1/e", 20, 5, "body"⟩, ⟨"body:23", "25", "", 24, 14, "body"⟩, ⟨"body:25", "18", "", 17, 26, "body"⟩, ⟨"body:25", "22", "", 21, 22, "body"⟩, ⟨"body:25", "24", "", 23, 15, "body"⟩, ⟨"body:27", "27", "1/a", 26, 1, "body"⟩, ⟨"body:27", "27", "1/l", 26, 12, "body"⟩]
def instr_120_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:3", "ORD-LIII-2002", 717), ("body:22", "ACT-II-1882", 23), ("body:35", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:36", "ACT-XIX-1925", 359), ("body:42", "ORD-XXXVIII-2000", 943), ("body:42", "ORD-XXXVIII-2000", 943), ("body:42", "ORD-XXXVIII-2000", 943), ("body:42", "ORD-XXXVIII-2000", 943), ("body:42", "ORD-XXXVIII-2000", 943)]
def instr_120_defRefs : List (String × String × Nat) :=
  []
def instr_120 : Instr :=
  { code := "ACT-XI-2018",
    title := "COMSATS University Islamabad Act, 2018",
    year := 2018,
    sections := instr_120_sections,
    defs := instr_120_defs,
    internalRefs := instr_120_internalRefs,
    externalRefs := instr_120_externalRefs,
    defRefs := instr_120_defRefs }
theorem instr_120_missing_sec : internalMissingSectionFaults instr_120 = [] := by decide +kernel
theorem instr_120_omitted_sec : internalOmittedSectionFaults instr_120 = [] := by decide +kernel
theorem instr_120_missing_sub : internalMissingSubFaults instr_120 = [] := by decide +kernel
theorem instr_120_omitted_sub : internalOmittedSubFaults instr_120 = [] := by decide +kernel
theorem instr_120_external : externalFaults statuteIndex statuteIndexTree instr_120 = [("body:35", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_120_defrefs : defRefFaults instr_120 = [] := by decide +kernel
theorem instr_120_dup_secs : duplicateSectionKeys instr_120 = [] := by decide +kernel
def instr_120_dup_subs_expected_0 : List (String × String) := [("body:2", "vi"), ("body:2", "xviii"), ("body:4", "xix")]
theorem instr_120_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_120_sections_0, [], [], [], []⟩ = instr_120_dup_subs_expected_0 := by decide +kernel
def instr_120_dup_subs_expected_1 : List (String × String) := []
theorem instr_120_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_120_sections_1, [], [], [], []⟩ = instr_120_dup_subs_expected_1 := by decide +kernel
theorem instr_120_dup_subs : duplicateSubPaths instr_120 = instr_120_dup_subs_expected_0 ++ (instr_120_dup_subs_expected_1) := ((splitDupSub instr_120_sections_0 (instr_120_sections_1)).trans (appEq instr_120_dup_subs_0 instr_120_dup_subs_1))
theorem instr_120_body_gaps : bodySectionGaps instr_120 = [] := by decide +kernel

-- ORD-XLIV-1961: Conciliation Courts Ordinance, 1961
def instr_121_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:cognizable offence", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Conciliation Court", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Controlling Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:decree", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:District Judge", .inForce⟩, ⟨"f", .inForce⟩, ⟨"f", .inForce⟩, ⟨"ff", .inForce⟩, ⟨"def:law relating to local government", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:party", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Union Council", .inForce⟩, ⟨"i/ii", .inForce⟩, ⟨"def:ward", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"sch1", "partI", .inForce, [⟨"sectionA", .inForce⟩, ⟨"sectionB", .inForce⟩]⟩,
   ⟨"sch1", "partI/sectionA", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"510", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"sch1", "partI/sectionA/1", .inForce, []⟩,
   ⟨"sch1", "partI/sectionA/2", .inForce, []⟩,
   ⟨"sch1", "partI/sectionA/510", .inForce, []⟩,
   ⟨"sch1", "partI/sectionA/3", .inForce, []⟩,
   ⟨"sch1", "partI/sectionA/4", .inForce, []⟩,
   ⟨"sch1", "partI/sectionA/5", .inForce, []⟩,
   ⟨"sch1", "partI/sectionA/6", .inForce, []⟩,
   ⟨"sch1", "partI/sectionA/7", .inForce, []⟩,
   ⟨"sch1", "partI/sectionB", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "partI/sectionB/1", .inForce, []⟩,
   ⟨"sch1", "partI/sectionB/2", .inForce, []⟩,
   ⟨"sch1", "partI/sectionB/3", .inForce, []⟩,
   ⟨"sch1", "partII", .inForce, [⟨"sectionA", .inForce⟩, ⟨"sectionB", .inForce⟩]⟩,
   ⟨"sch1", "partII/sectionA", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"sch1", "partII/sectionA/1", .inForce, []⟩,
   ⟨"sch1", "partII/sectionA/2", .inForce, []⟩,
   ⟨"sch1", "partII/sectionA/3", .inForce, []⟩,
   ⟨"sch1", "partII/sectionA/4", .inForce, []⟩,
   ⟨"sch1", "partII/sectionA/5", .inForce, []⟩,
   ⟨"sch1", "partII/sectionA/6", .inForce, []⟩,
   ⟨"sch1", "partII/sectionA/7", .inForce, []⟩,
   ⟨"sch1", "partII/sectionA/8", .inForce, []⟩,
   ⟨"sch1", "partII/sectionA/9", .inForce, []⟩,
   ⟨"sch1", "partII/sectionB", .inForce, []⟩]
def instr_121_defs : List String :=
  ["cognizable offence", "Conciliation Court", "Controlling Authority", "decree", "District Judge", "law relating to local government", "party", "prescribed", "Union Council", "ward"]
def instr_121_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:10", "5", "4/b", 4, 5, "body"⟩, ⟨"body:10", "8", "3", 7, 4, "body"⟩, ⟨"body:13", "11", "", 10, 6, "body"⟩, ⟨"body:13", "12", "", 11, 5, "body"⟩, ⟨"body:14", "4", "", 3, 4, "body"⟩]
def instr_121_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:2", "ACT-V-1908", 165), ("body:2", "Punjab Local Government Ordinance, 1979", 962), ("body:2", "Sind Local Government Ordinance, 1979", 962), ("body:2", "North-West Frontier Province Local Government Ordinance, 1979", 962), ("body:2", "Baluchistan Local Government Ordinance, 1980", 962), ("body:2", "Capital Territory Local Government Ordinance, 1979", 962), ("body:2", "ACT-II-1924", 30), ("body:3", "ACT-V-1898", 164), ("body:3", "ACT-V-1908", 165), ("body:7", "ACT-XLV-1860", 399), ("body:7", "ACT-XLV-1860", 399), ("body:11", "ACT-V-1908", 165), ("body:13", "ACT-V-1898", 164), ("body:14", "ACT-IX-1908", 106), ("body:15", "Evidence Act, 1892", 962), ("body:15", "ACT-V-1898", 164), ("body:15", "ACT-V-1908", 165), ("body:15", "ACT-X-1873", 257), ("body:15", "ACT-X-1873", 257), ("body:16", "Legal Practitioners Act, 1873", 962), ("body:16", "Legal Practitioners and Bar Councils Act, 1973", 962), ("sch1:partI/sectionA/1", "ACT-XLV-1860", 399), ("sch1:partI/sectionA/1", "ACT-XLV-1860", 399), ("sch1:partI/sectionA/510", "ACT-XLV-1860", 399), ("sch1:partI/sectionA/3", "ACT-XLV-1860", 399), ("sch1:partI/sectionA/4", "ACT-XLV-1860", 399), ("sch1:partI/sectionA/5", "ACT-XLV-1860", 399), ("sch1:partI/sectionA/6", "ACT-I-1871", 0), ("sch1:partI/sectionA/6", "ACT-I-1871", 0), ("sch1:partI/sectionA/6", "ACT-I-1871", 0), ("sch1:partII/sectionA/1", "ACT-XLV-1860", 399), ("sch1:partII/sectionA/2", "ACT-XLV-1860", 399), ("sch1:partII/sectionA/3", "ACT-XLV-1860", 399), ("sch1:partII/sectionA/4", "ACT-XLV-1860", 399), ("sch1:partII/sectionA/5", "ACT-XLV-1860", 399), ("sch1:partII/sectionA/6", "ACT-XLV-1860", 399), ("sch1:partII/sectionA/7", "ACT-XLV-1860", 399), ("sch1:partII/sectionA/8", "ACT-XLV-1860", 399)]
def instr_121_defRefs : List (String × String × Nat) :=
  []
def instr_121 : Instr :=
  { code := "ORD-XLIV-1961",
    title := "Conciliation Courts Ordinance, 1961",
    year := 1961,
    sections := instr_121_sections,
    defs := instr_121_defs,
    internalRefs := instr_121_internalRefs,
    externalRefs := instr_121_externalRefs,
    defRefs := instr_121_defRefs }
theorem instr_121_missing_sec : internalMissingSectionFaults instr_121 = [] := by decide +kernel
theorem instr_121_omitted_sec : internalOmittedSectionFaults instr_121 = [] := by decide +kernel
theorem instr_121_missing_sub : internalMissingSubFaults instr_121 = [] := by decide +kernel
theorem instr_121_omitted_sub : internalOmittedSubFaults instr_121 = [] := by decide +kernel
theorem instr_121_external : externalFaults statuteIndex statuteIndexTree instr_121 = [("body:2", "Punjab Local Government Ordinance, 1979"), ("body:2", "Sind Local Government Ordinance, 1979"), ("body:2", "North-West Frontier Province Local Government Ordinance, 1979"), ("body:2", "Baluchistan Local Government Ordinance, 1980"), ("body:2", "Capital Territory Local Government Ordinance, 1979"), ("body:15", "Evidence Act, 1892"), ("body:16", "Legal Practitioners Act, 1873"), ("body:16", "Legal Practitioners and Bar Councils Act, 1973")] := by decide +kernel
theorem instr_121_defrefs : defRefFaults instr_121 = [] := by decide +kernel
theorem instr_121_dup_secs : duplicateSectionKeys instr_121 = ["body:16"] := by decide +kernel
theorem instr_121_dup_subs : duplicateSubPaths instr_121 = [("body:2", "c"), ("body:2", "f"), ("body:4", "2"), ("body:8", "2/a")] := by decide +kernel
theorem instr_121_body_gaps : bodySectionGaps instr_121 = [] := by decide +kernel

-- ORD-V-2003: Contempt of Court Ordinance, 2003
def instr_122_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:civil contempt", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:criminal contempt", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:judicial contempt", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:notice", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:pending proceedings", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:personalized criticism", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:superior court", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩]
def instr_122_defs : List String :=
  ["civil contempt", "criminal contempt", "judicial contempt", "notice", "pending proceedings", "personalized criticism", "superior court"]
def instr_122_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "3", 3, 2, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:8", "8", "2", 7, 1, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:13", "13", "2", 12, 2, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩]
def instr_122_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-XLV-1860", 399), ("body:20", "Contempt of Court Act, 1976", 962)]
def instr_122_defRefs : List (String × String × Nat) :=
  []
def instr_122 : Instr :=
  { code := "ORD-V-2003",
    title := "Contempt of Court Ordinance, 2003",
    year := 2003,
    sections := instr_122_sections,
    defs := instr_122_defs,
    internalRefs := instr_122_internalRefs,
    externalRefs := instr_122_externalRefs,
    defRefs := instr_122_defRefs }
theorem instr_122_missing_sec : internalMissingSectionFaults instr_122 = [] := by decide +kernel
theorem instr_122_omitted_sec : internalOmittedSectionFaults instr_122 = [] := by decide +kernel
theorem instr_122_missing_sub : internalMissingSubFaults instr_122 = [] := by decide +kernel
theorem instr_122_omitted_sub : internalOmittedSubFaults instr_122 = [] := by decide +kernel
theorem instr_122_external : externalFaults statuteIndex statuteIndexTree instr_122 = [("body:20", "Contempt of Court Act, 1976")] := by decide +kernel
theorem instr_122_defrefs : defRefFaults instr_122 = [] := by decide +kernel
theorem instr_122_dup_secs : duplicateSectionKeys instr_122 = [] := by decide +kernel
theorem instr_122_dup_subs : duplicateSubPaths instr_122 = [] := by decide +kernel
theorem instr_122_body_gaps : bodySectionGaps instr_122 = [] := by decide +kernel

-- ACT-IX-1872: Contract Act, 1872
def instr_123_sections_0 : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/expl", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "19A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "30A", .inForce, []⟩,
   ⟨"body", "30B", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "30C", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, []⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, []⟩,
   ⟨"body", "72", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩]⟩]
def instr_123_sections_1 : List Section :=
  [⟨"body", "74", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, []⟩,
   ⟨"body", "76", .repealed, []⟩,
   ⟨"body", "77", .repealed, []⟩,
   ⟨"body", "78", .repealed, []⟩,
   ⟨"body", "79", .repealed, []⟩,
   ⟨"body", "80", .repealed, []⟩,
   ⟨"body", "81", .repealed, []⟩,
   ⟨"body", "82", .repealed, []⟩,
   ⟨"body", "83", .repealed, []⟩,
   ⟨"body", "84", .repealed, []⟩,
   ⟨"body", "85", .repealed, []⟩,
   ⟨"body", "86", .repealed, []⟩,
   ⟨"body", "87", .repealed, []⟩,
   ⟨"body", "88", .repealed, []⟩,
   ⟨"body", "89", .repealed, []⟩,
   ⟨"body", "90", .repealed, []⟩,
   ⟨"body", "91", .repealed, []⟩,
   ⟨"body", "92", .repealed, []⟩,
   ⟨"body", "93", .repealed, []⟩,
   ⟨"body", "94", .repealed, []⟩,
   ⟨"body", "95", .repealed, []⟩,
   ⟨"body", "96", .repealed, []⟩,
   ⟨"body", "97", .repealed, []⟩,
   ⟨"body", "98", .repealed, []⟩,
   ⟨"body", "99", .repealed, []⟩,
   ⟨"body", "100", .repealed, []⟩,
   ⟨"body", "101", .repealed, []⟩,
   ⟨"body", "102", .repealed, []⟩,
   ⟨"body", "103", .repealed, []⟩,
   ⟨"body", "104", .repealed, []⟩,
   ⟨"body", "105", .repealed, []⟩,
   ⟨"body", "106", .repealed, []⟩,
   ⟨"body", "107", .repealed, []⟩,
   ⟨"body", "108", .repealed, []⟩,
   ⟨"body", "109", .repealed, []⟩,
   ⟨"body", "110", .repealed, []⟩,
   ⟨"body", "111", .repealed, []⟩,
   ⟨"body", "112", .repealed, []⟩,
   ⟨"body", "113", .repealed, []⟩,
   ⟨"body", "114", .repealed, []⟩,
   ⟨"body", "115", .repealed, []⟩,
   ⟨"body", "116", .repealed, []⟩,
   ⟨"body", "117", .repealed, []⟩,
   ⟨"body", "118", .repealed, []⟩,
   ⟨"body", "119", .repealed, []⟩,
   ⟨"body", "120", .repealed, []⟩,
   ⟨"body", "121", .repealed, []⟩,
   ⟨"body", "122", .repealed, []⟩,
   ⟨"body", "123", .repealed, []⟩,
   ⟨"body", "124", .inForce, []⟩,
   ⟨"body", "125", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "126", .inForce, []⟩,
   ⟨"body", "127", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "128", .inForce, []⟩,
   ⟨"body", "129", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "130", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "131", .inForce, []⟩,
   ⟨"body", "132", .inForce, []⟩,
   ⟨"body", "133", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "134", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "135", .inForce, []⟩,
   ⟨"body", "136", .inForce, []⟩,
   ⟨"body", "137", .inForce, []⟩,
   ⟨"body", "138", .inForce, []⟩,
   ⟨"body", "139", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "140", .inForce, []⟩,
   ⟨"body", "141", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "142", .inForce, []⟩,
   ⟨"body", "143", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "144", .inForce, []⟩,
   ⟨"body", "145", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "146", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "147", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "148", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "149", .inForce, []⟩,
   ⟨"body", "150", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "151", .inForce, []⟩,
   ⟨"body", "152", .inForce, []⟩,
   ⟨"body", "153", .inForce, []⟩,
   ⟨"body", "154", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "155", .inForce, []⟩,
   ⟨"body", "156", .inForce, []⟩,
   ⟨"body", "157", .inForce, []⟩,
   ⟨"body", "158", .inForce, []⟩,
   ⟨"body", "159", .inForce, []⟩,
   ⟨"body", "160", .inForce, []⟩,
   ⟨"body", "161", .inForce, []⟩,
   ⟨"body", "162", .inForce, []⟩,
   ⟨"body", "163", .inForce, []⟩,
   ⟨"body", "164", .inForce, []⟩,
   ⟨"body", "165", .inForce, []⟩,
   ⟨"body", "166", .inForce, []⟩,
   ⟨"body", "167", .inForce, []⟩,
   ⟨"body", "168", .inForce, []⟩,
   ⟨"body", "169", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "170", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "171", .inForce, []⟩,
   ⟨"body", "172", .inForce, []⟩,
   ⟨"body", "173", .inForce, []⟩,
   ⟨"body", "174", .inForce, []⟩,
   ⟨"body", "175", .inForce, []⟩,
   ⟨"body", "176", .inForce, []⟩,
   ⟨"body", "177", .inForce, []⟩,
   ⟨"body", "178", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "178A", .inForce, []⟩,
   ⟨"body", "179", .inForce, []⟩,
   ⟨"body", "180", .inForce, []⟩,
   ⟨"body", "181", .inForce, []⟩,
   ⟨"body", "182", .inForce, []⟩,
   ⟨"body", "183", .inForce, []⟩,
   ⟨"body", "184", .inForce, []⟩,
   ⟨"body", "185", .inForce, []⟩,
   ⟨"body", "186", .inForce, []⟩,
   ⟨"body", "187", .inForce, []⟩,
   ⟨"body", "188", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "189", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "190", .inForce, []⟩,
   ⟨"body", "191", .inForce, []⟩,
   ⟨"body", "192", .inForce, []⟩,
   ⟨"body", "193", .inForce, []⟩,
   ⟨"body", "194", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "195", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "196", .inForce, []⟩,
   ⟨"body", "197", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "198", .inForce, []⟩,
   ⟨"body", "199", .inForce, []⟩,
   ⟨"body", "200", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "201", .inForce, []⟩,
   ⟨"body", "202", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "203", .inForce, []⟩,
   ⟨"body", "204", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "205", .inForce, []⟩,
   ⟨"body", "206", .inForce, []⟩,
   ⟨"body", "207", .inForce, []⟩,
   ⟨"body", "208", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "209", .inForce, []⟩,
   ⟨"body", "210", .inForce, []⟩,
   ⟨"body", "211", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "212", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "213", .inForce, []⟩,
   ⟨"body", "214", .inForce, []⟩,
   ⟨"body", "215", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "216", .inForce, []⟩,
   ⟨"body", "217", .inForce, []⟩,
   ⟨"body", "218", .inForce, []⟩,
   ⟨"body", "219", .inForce, []⟩,
   ⟨"body", "220", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "221", .inForce, []⟩,
   ⟨"body", "222", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "223", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "224", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "225", .inForce, []⟩,
   ⟨"body", "226", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "227", .inForce, []⟩,
   ⟨"body", "228", .inForce, []⟩,
   ⟨"body", "229", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩]
def instr_123_sections_2 : List Section :=
  [⟨"body", "230", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "231", .inForce, []⟩,
   ⟨"body", "232", .inForce, []⟩,
   ⟨"body", "233", .inForce, []⟩,
   ⟨"body", "234", .inForce, []⟩,
   ⟨"body", "235", .inForce, []⟩,
   ⟨"body", "236", .inForce, []⟩,
   ⟨"body", "237", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "238", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "239", .repealed, []⟩,
   ⟨"body", "240", .repealed, []⟩,
   ⟨"body", "241", .repealed, []⟩,
   ⟨"body", "242", .repealed, []⟩,
   ⟨"body", "243", .repealed, []⟩,
   ⟨"body", "244", .repealed, []⟩,
   ⟨"body", "245", .repealed, []⟩,
   ⟨"body", "246", .repealed, []⟩,
   ⟨"body", "247", .repealed, []⟩,
   ⟨"body", "248", .repealed, []⟩,
   ⟨"body", "249", .repealed, []⟩,
   ⟨"body", "250", .repealed, []⟩,
   ⟨"body", "251", .repealed, []⟩,
   ⟨"body", "252", .repealed, []⟩,
   ⟨"body", "253", .repealed, []⟩,
   ⟨"body", "254", .repealed, []⟩,
   ⟨"body", "255", .repealed, []⟩,
   ⟨"body", "256", .repealed, []⟩,
   ⟨"body", "257", .repealed, []⟩,
   ⟨"body", "258", .repealed, []⟩,
   ⟨"body", "259", .repealed, []⟩,
   ⟨"body", "260", .repealed, []⟩,
   ⟨"body", "261", .repealed, []⟩,
   ⟨"body", "262", .repealed, []⟩,
   ⟨"body", "263", .repealed, []⟩,
   ⟨"body", "264", .repealed, []⟩,
   ⟨"body", "265", .repealed, []⟩,
   ⟨"body", "266", .repealed, []⟩]
def instr_123_sections : List Section :=
  instr_123_sections_0 ++ (instr_123_sections_1 ++ (instr_123_sections_2))
def instr_123_defs : List String :=
  []
def instr_123_internalRefs : List InternalRef :=
  [⟨"body:14", "15", "", 14, 1, "body"⟩, ⟨"body:14", "16", "", 15, 9, "body"⟩, ⟨"body:14", "17", "", 16, 10, "body"⟩, ⟨"body:14", "18", "", 17, 3, "body"⟩, ⟨"body:14", "20", "", 20, 4, "body"⟩, ⟨"body:14", "21", "", 21, 0, "body"⟩, ⟨"body:14", "22", "", 22, 0, "body"⟩, ⟨"body:19", "17", "", 16, 10, "body"⟩, ⟨"body:30A", "30", "", 30, 0, "body"⟩, ⟨"body:30B", "30A", "", 31, 0, "body"⟩, ⟨"body:30C", "30A", "", 31, 0, "body"⟩, ⟨"body:30C", "30B", "", 32, 3, "body"⟩, ⟨"body:152", "151", "", 154, 0, "body"⟩, ⟨"body:178A", "19", "", 18, 6, "body"⟩, ⟨"body:178A", "19A", "", 19, 2, "body"⟩]
def instr_123_externalRefs : List (String × String × Nat) :=
  [("body:15", "ACT-XLV-1860", 399), ("body:15", "ACT-XLV-1860", 399), ("body:15", "ACT-XLV-1860", 399), ("body:15", "ACT-XLV-1860", 399), ("body:16", "Evidence Act, 1872", 962), ("body:23", "ACT-XLV-1860", 399), ("body:30", "ACT-XLV-1860", 399), ("body:30", "ACT-XLV-1860", 399), ("body:178", "ACT-III-1930", 56)]
def instr_123_defRefs : List (String × String × Nat) :=
  []
def instr_123 : Instr :=
  { code := "ACT-IX-1872",
    title := "Contract Act, 1872",
    year := 1872,
    sections := instr_123_sections,
    defs := instr_123_defs,
    internalRefs := instr_123_internalRefs,
    externalRefs := instr_123_externalRefs,
    defRefs := instr_123_defRefs }
theorem instr_123_missing_sec : internalMissingSectionFaults instr_123 = [] := by decide +kernel
theorem instr_123_omitted_sec : internalOmittedSectionFaults instr_123 = [] := by decide +kernel
theorem instr_123_missing_sub : internalMissingSubFaults instr_123 = [] := by decide +kernel
theorem instr_123_omitted_sub : internalOmittedSubFaults instr_123 = [] := by decide +kernel
theorem instr_123_external : externalFaults statuteIndex statuteIndexTree instr_123 = [("body:16", "Evidence Act, 1872")] := by decide +kernel
theorem instr_123_defrefs : defRefFaults instr_123 = [] := by decide +kernel
theorem instr_123_dup_secs : duplicateSectionKeys instr_123 = [] := by decide +kernel
def instr_123_dup_subs_expected_0 : List (String × String) := []
theorem instr_123_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_123_sections_0, [], [], [], []⟩ = instr_123_dup_subs_expected_0 := by decide +kernel
def instr_123_dup_subs_expected_1 : List (String × String) := []
theorem instr_123_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_123_sections_1, [], [], [], []⟩ = instr_123_dup_subs_expected_1 := by decide +kernel
def instr_123_dup_subs_expected_2 : List (String × String) := []
theorem instr_123_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_123_sections_2, [], [], [], []⟩ = instr_123_dup_subs_expected_2 := by decide +kernel
theorem instr_123_dup_subs : duplicateSubPaths instr_123 = instr_123_dup_subs_expected_0 ++ (instr_123_dup_subs_expected_1 ++ (instr_123_dup_subs_expected_2)) := ((splitDupSub instr_123_sections_0 (instr_123_sections_1 ++ (instr_123_sections_2))).trans (appEq instr_123_dup_subs_0 ((splitDupSub instr_123_sections_1 (instr_123_sections_2)).trans (appEq instr_123_dup_subs_1 instr_123_dup_subs_2))))
theorem instr_123_body_gaps : bodySectionGaps instr_123 = [] := by decide +kernel

-- ORD-XXXII-1965: Control of Employment Ordinance, 1965
def instr_124_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:industrial undertaking", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/a/i", .inForce⟩, ⟨"4/a/ii", .inForce⟩, ⟨"4/a/iii", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:Manpower Council", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:Tribunal", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩]
def instr_124_defs : List String :=
  ["Board", "industrial undertaking", "Manpower Council", "prescribed", "Tribunal"]
def instr_124_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 11, "body"⟩, ⟨"body:2", "9", "", 8, 7, "body"⟩, ⟨"body:2", "2", "4/a", 1, 6, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "2", 6, 2, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "3", 6, 3, "body"⟩, ⟨"body:7", "7", "3/a", 6, 4, "body"⟩, ⟨"body:7", "7", "3", 6, 3, "body"⟩, ⟨"body:7", "7", "4", 6, 6, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:9", "7", "2", 6, 2, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "2", 8, 1, "body"⟩, ⟨"body:9", "9", "2", 8, 1, "body"⟩, ⟨"body:16", "13", "", 12, 4, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩]
def instr_124_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-X-1948", 773), ("body:7", "ORD-XXXI-1971", 909), ("body:9", "Industrial Relations Ordinance, 1969", 962), ("body:9", "ACT-V-1908", 165), ("body:9", "ACT-V-1898", 164), ("body:9", "ACT-V-1898", 164), ("body:9", "ACT-V-1898", 164), ("body:13", "ACT-V-1898", 164)]
def instr_124_defRefs : List (String × String × Nat) :=
  []
def instr_124 : Instr :=
  { code := "ORD-XXXII-1965",
    title := "Control of Employment Ordinance, 1965",
    year := 1965,
    sections := instr_124_sections,
    defs := instr_124_defs,
    internalRefs := instr_124_internalRefs,
    externalRefs := instr_124_externalRefs,
    defRefs := instr_124_defRefs }
theorem instr_124_missing_sec : internalMissingSectionFaults instr_124 = [] := by decide +kernel
theorem instr_124_omitted_sec : internalOmittedSectionFaults instr_124 = [] := by decide +kernel
theorem instr_124_missing_sub : internalMissingSubFaults instr_124 = [] := by decide +kernel
theorem instr_124_omitted_sub : internalOmittedSubFaults instr_124 = [] := by decide +kernel
theorem instr_124_external : externalFaults statuteIndex statuteIndexTree instr_124 = [("body:9", "Industrial Relations Ordinance, 1969")] := by decide +kernel
theorem instr_124_defrefs : defRefFaults instr_124 = [] := by decide +kernel
theorem instr_124_dup_secs : duplicateSectionKeys instr_124 = [] := by decide +kernel
theorem instr_124_dup_subs : duplicateSubPaths instr_124 = [] := by decide +kernel
theorem instr_124_body_gaps : bodySectionGaps instr_124 = [] := by decide +kernel

-- ACT-XXV-1997: Control of Narcotic Substances Act (CNSA), 1997
def instr_125_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:addict", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:assets", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"c/iv", .inForce⟩, ⟨"c/v", .inForce⟩, ⟨"c/vi", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:cannabis plant", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:coca bush", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:coca derivative", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"g/ii", .inForce⟩, ⟨"g/iii", .inForce⟩, ⟨"g/iv", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:coca leaf", .inForce⟩, ⟨"i", .inForce⟩, ⟨"i/ii", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:controlled delivery", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:controlled substance", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:conveyance", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Director-General", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:foreign court", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:freezing", .inForce⟩, ⟨"oa", .inForce⟩, ⟨"oa/i", .inForce⟩, ⟨"oa/ii", .inForce⟩, ⟨"oa/iii", .inForce⟩, ⟨"oa/iv", .inForce⟩, ⟨"oa/iii", .inForce⟩, ⟨"oa/v", .inForce⟩, ⟨"oa/vi", .inForce⟩, ⟨"oa/vii", .inForce⟩, ⟨"oa/viii", .inForce⟩, ⟨"ob", .inForce⟩, ⟨"def:international convention", .inForce⟩, ⟨"ob/i", .inForce⟩, ⟨"ob/ii", .inForce⟩, ⟨"ob/iii", .inForce⟩, ⟨"ob/iv", .inForce⟩, ⟨"p", .inForce⟩, ⟨"p/i", .inForce⟩, ⟨"p/ii", .inForce⟩, ⟨"p/iii", .inForce⟩, ⟨"p/iv", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:manufactured drug", .inForce⟩, ⟨"q/i", .inForce⟩, ⟨"q/ii", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:medicinal hemp", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:narcotic drug", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:opium", .inForce⟩, ⟨"t/i", .inForce⟩, ⟨"t/ii", .inForce⟩, ⟨"t/iii", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:opium derivative", .inForce⟩, ⟨"u/i", .inForce⟩, ⟨"u/ii", .inForce⟩, ⟨"u/iii", .inForce⟩, ⟨"u/iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:opium poppy", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:poppy straw", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:poppy straw concentrate", .inForce⟩, ⟨"y", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"z", .inForce⟩, ⟨"def:property", .inForce⟩, ⟨"z/i", .inForce⟩, ⟨"z/ii", .inForce⟩, ⟨"z/iii", .inForce⟩, ⟨"z/iv", .inForce⟩, ⟨"za", .inForce⟩, ⟨"def:psychotropic substance", .inForce⟩, ⟨"zb", .inForce⟩, ⟨"zc", .inForce⟩, ⟨"def:Special Court", .inForce⟩, ⟨"zd", .inForce⟩, ⟨"def:tracing", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_125_sections_1 : List Section :=
  [⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "40A", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/ii", .inForce⟩, ⟨"5/ii", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "49A", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/a/i", .inForce⟩, ⟨"3/a/ii", .inForce⟩, ⟨"3/a/iii", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/a", .inForce⟩, ⟨"10/b", .inForce⟩, ⟨"10/c", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/a", .inForce⟩, ⟨"11/b", .inForce⟩, ⟨"12", .inForce⟩, ⟨"12/a", .inForce⟩, ⟨"12/b", .inForce⟩, ⟨"12/b/i", .inForce⟩, ⟨"12/b/ii", .inForce⟩, ⟨"12/b/iii", .inForce⟩, ⟨"13", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, []⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "74A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, []⟩,
   ⟨"body", "76", .inForce, []⟩,
   ⟨"body", "77", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"sch1", "14", .inForce, []⟩,
   ⟨"sch1", "15", .inForce, []⟩,
   ⟨"sch1", "16", .inForce, []⟩,
   ⟨"sch1", "17", .inForce, []⟩,
   ⟨"sch1", "18", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "19", .inForce, []⟩,
   ⟨"sch1", "20", .inForce, []⟩,
   ⟨"sch1", "21", .inForce, []⟩,
   ⟨"sch1", "22", .inForce, []⟩,
   ⟨"sch1", "23", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "24", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "25", .inForce, []⟩,
   ⟨"sch1", "26", .inForce, []⟩,
   ⟨"sch1", "27", .inForce, []⟩,
   ⟨"sch1", "28", .inForce, []⟩,
   ⟨"sch1", "29", .inForce, []⟩,
   ⟨"sch1", "30", .inForce, []⟩,
   ⟨"sch1", "31", .inForce, []⟩,
   ⟨"sch1", "32", .inForce, []⟩,
   ⟨"sch1", "33", .inForce, []⟩,
   ⟨"sch1", "34", .inForce, []⟩]
def instr_125_sections_2 : List Section :=
  [⟨"sch1", "35", .inForce, []⟩,
   ⟨"sch1", "36", .inForce, []⟩,
   ⟨"sch1", "37", .inForce, []⟩,
   ⟨"sch1", "38", .inForce, []⟩,
   ⟨"sch1", "39", .inForce, []⟩,
   ⟨"sch1", "40", .inForce, []⟩,
   ⟨"sch1", "41", .inForce, []⟩,
   ⟨"sch1", "42", .inForce, []⟩,
   ⟨"sch1", "43", .inForce, []⟩,
   ⟨"sch1", "44", .inForce, []⟩,
   ⟨"sch1", "45", .inForce, []⟩,
   ⟨"sch1", "46", .inForce, []⟩,
   ⟨"sch1", "47", .inForce, []⟩,
   ⟨"sch1", "48", .inForce, []⟩,
   ⟨"sch1", "49", .inForce, []⟩,
   ⟨"sch1", "50", .inForce, []⟩,
   ⟨"sch1", "51", .inForce, []⟩,
   ⟨"sch1", "52", .inForce, []⟩,
   ⟨"sch1", "53", .inForce, []⟩,
   ⟨"sch1", "54", .inForce, []⟩,
   ⟨"sch1", "55", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "56", .inForce, []⟩,
   ⟨"sch1", "57", .inForce, []⟩,
   ⟨"sch1", "58", .inForce, []⟩,
   ⟨"sch1", "2H", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "59", .inForce, []⟩,
   ⟨"sch1", "60", .inForce, []⟩,
   ⟨"sch1", "61", .inForce, []⟩,
   ⟨"sch1", "62", .inForce, [⟨"5H", .inForce⟩]⟩,
   ⟨"sch1", "63", .inForce, []⟩,
   ⟨"sch1", "64", .inForce, []⟩,
   ⟨"sch1", "65", .inForce, []⟩,
   ⟨"sch1", "66", .inForce, []⟩,
   ⟨"sch1", "67", .inForce, []⟩,
   ⟨"sch1", "68", .inForce, []⟩,
   ⟨"sch1", "69", .inForce, []⟩,
   ⟨"sch1", "70", .inForce, []⟩,
   ⟨"sch1", "71", .inForce, []⟩,
   ⟨"sch1", "72", .inForce, []⟩,
   ⟨"sch1", "73", .inForce, []⟩,
   ⟨"sch1", "74", .inForce, []⟩,
   ⟨"sch1", "75", .inForce, []⟩,
   ⟨"sch1", "76", .inForce, []⟩,
   ⟨"sch1", "77", .inForce, []⟩,
   ⟨"sch1", "01", .inForce, []⟩,
   ⟨"sch1", "78", .inForce, []⟩,
   ⟨"sch1", "79", .inForce, []⟩,
   ⟨"sch1", "80", .inForce, []⟩,
   ⟨"sch1", "81", .inForce, []⟩,
   ⟨"sch1", "82", .inForce, []⟩,
   ⟨"sch1", "83", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "01", .inForce, []⟩,
   ⟨"sch1", "01", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "84", .inForce, []⟩,
   ⟨"sch1", "85", .inForce, []⟩,
   ⟨"sch2", "divisionI", .inForce, []⟩,
   ⟨"sch2", "divisionII", .inForce, []⟩]
def instr_125_sections : List Section :=
  instr_125_sections_0 ++ (instr_125_sections_1 ++ (instr_125_sections_2))
def instr_125_defs : List String :=
  ["addict", "assets", "cannabis plant", "coca bush", "coca derivative", "coca leaf", "controlled delivery", "controlled substance", "conveyance", "Director-General", "foreign court", "freezing", "international convention", "manufactured drug", "medicinal hemp", "narcotic drug", "opium", "opium derivative", "opium poppy", "poppy straw", "poppy straw concentrate", "prescribed", "property", "psychotropic substance", "Special Court", "tracing"]
def instr_125_internalRefs : List InternalRef :=
  [⟨"body:2", "46", "", 46, 15, "body"⟩, ⟨"body:2", "2", "c/iii", 1, 7, "body"⟩, ⟨"body:2", "2", "oa/i", 1, 42, "body"⟩, ⟨"body:2", "2", "oa/ii", 1, 43, "body"⟩, ⟨"body:2", "2", "oa/iii", 1, 44, "body"⟩, ⟨"body:2", "2", "oa/i", 1, 42, "body"⟩, ⟨"body:2", "2", "oa/ii", 1, 43, "body"⟩, ⟨"body:2", "2", "oa/iii", 1, 44, "body"⟩, ⟨"body:2", "2", "oa/iv", 1, 45, "body"⟩, ⟨"body:3", "2", "g", 1, 19, "body"⟩, ⟨"body:3", "2", "h", 1, 25, "body"⟩, ⟨"body:3", "2", "t", 1, 70, "body"⟩, ⟨"body:3", "2", "u", 1, 75, "body"⟩, ⟨"body:5", "4", "", 3, 1, "body"⟩, ⟨"body:7", "7", "2", 6, 5, "body"⟩, ⟨"body:9", "6", "", 5, 0, "body"⟩, ⟨"body:9", "7", "", 6, 6, "body"⟩, ⟨"body:9", "8", "", 7, 2, "body"⟩, ⟨"body:9", "6", "", 5, 0, "body"⟩, ⟨"body:9", "7", "", 6, 6, "body"⟩, ⟨"body:9", "8", "", 7, 2, "body"⟩, ⟨"body:9", "6", "", 5, 0, "body"⟩, ⟨"body:9", "7", "", 6, 6, "body"⟩, ⟨"body:9", "8", "", 7, 2, "body"⟩, ⟨"body:11", "10", "", 9, 0, "body"⟩, ⟨"body:12", "12", "a", 11, 0, "body"⟩, ⟨"body:13", "12", "", 11, 3, "body"⟩, ⟨"body:15", "14", "", 13, 3, "body"⟩, ⟨"body:19", "13", "", 12, 0, "body"⟩, ⟨"body:20", "21", "", 20, 6, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:22", "21", "", 20, 6, "body"⟩, ⟨"body:24", "24", "2", 23, 1, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:26", "20", "", 19, 2, "body"⟩, ⟨"body:26", "21", "", 20, 6, "body"⟩, ⟨"body:27", "20", "", 19, 2, "body"⟩, ⟨"body:27", "20", "", 19, 2, "body"⟩, ⟨"body:27", "21", "", 20, 6, "body"⟩, ⟨"body:31", "21", "", 20, 6, "body"⟩, ⟨"body:32", "32", "1", 31, 0, "body"⟩, ⟨"body:33", "32", "", 31, 3, "body"⟩, ⟨"body:37", "21", "", 20, 6, "body"⟩, ⟨"body:38", "21", "", 20, 6, "body"⟩, ⟨"body:38", "37", "", 36, 4, "body"⟩, ⟨"body:38", "21", "", 20, 6, "body"⟩, ⟨"body:38", "37", "", 36, 4, "body"⟩, ⟨"body:38", "13", "", 12, 0, "body"⟩, ⟨"body:38", "19", "", 18, 0, "body"⟩, ⟨"body:38", "40", "", 39, 9, "body"⟩, ⟨"body:38", "38", "3", 37, 2, "body"⟩, ⟨"body:38", "38", "1", 37, 0, "body"⟩, ⟨"body:38", "38", "2", 37, 1, "body"⟩, ⟨"body:39", "13", "", 12, 0, "body"⟩, ⟨"body:39", "12", "", 11, 3, "body"⟩, ⟨"body:39", "19", "", 18, 0, "body"⟩, ⟨"body:39", "39", "1", 38, 0, "body"⟩, ⟨"body:39", "39", "2", 38, 1, "body"⟩, ⟨"body:40A", "39", "", 38, 4, "body"⟩, ⟨"body:40A", "40", "", 39, 9, "body"⟩, ⟨"body:41", "37", "", 36, 4, "body"⟩, ⟨"body:41", "40", "", 39, 9, "body"⟩, ⟨"body:41", "37", "", 36, 4, "body"⟩, ⟨"body:41", "40", "", 39, 9, "body"⟩, ⟨"body:43", "39", "", 38, 4, "body"⟩, ⟨"body:43", "44", "", 44, 2, "body"⟩, ⟨"body:43", "43", "1", 43, 0, "body"⟩, ⟨"body:44", "44", "1", 44, 0, "body"⟩, ⟨"body:46", "46", "2", 46, 1, "body"⟩, ⟨"body:46", "46", "2", 46, 1, "body"⟩, ⟨"body:46", "46", "2", 46, 1, "body"⟩, ⟨"body:46", "46", "2", 46, 1, "body"⟩, ⟨"body:49", "45", "", 45, 0, "body"⟩, ⟨"body:49", "46", "", 46, 15, "body"⟩, ⟨"body:50", "50", "1", 51, 0, "body"⟩, ⟨"body:54", "54", "1/a", 55, 1, "body"⟩, ⟨"body:54", "54", "1/b", 55, 2, "body"⟩, ⟨"body:54", "54", "1/c", 55, 3, "body"⟩, ⟨"body:54", "54", "1/d", 55, 4, "body"⟩, ⟨"body:54", "54", "1/e", 55, 5, "body"⟩, ⟨"body:56", "56", "2", 57, 1, "body"⟩, ⟨"body:57", "56", "3", 57, 5, "body"⟩, ⟨"body:57", "37", "2", 36, 1, "body"⟩, ⟨"body:57", "33", "2", 32, 1, "body"⟩, ⟨"body:57", "39", "2", 38, 1, "body"⟩, ⟨"body:58", "57", "", 58, 7, "body"⟩, ⟨"body:58", "58", "2", 59, 1, "body"⟩, ⟨"body:59", "59", "1", 60, 0, "body"⟩, ⟨"body:59", "59", "4", 60, 13, "body"⟩, ⟨"body:59", "59", "5", 60, 17, "body"⟩, ⟨"body:59", "59", "4", 60, 13, "body"⟩, ⟨"body:59", "59", "6", 60, 18, "body"⟩, ⟨"body:59", "59", "8", 60, 20, "body"⟩, ⟨"body:59", "59", "2", 60, 3, "body"⟩, ⟨"body:59", "59", "2", 60, 3, "body"⟩, ⟨"body:60", "60", "1", 61, 0, "body"⟩, ⟨"body:60", "60", "2", 61, 1, "body"⟩, ⟨"body:61", "61", "1", 62, 0, "body"⟩, ⟨"body:61", "61", "1", 62, 0, "body"⟩, ⟨"body:62", "63", "1", 64, 0, "body"⟩, ⟨"body:62", "38", "2", 37, 1, "body"⟩, ⟨"body:62", "62", "1", 63, 0, "body"⟩, ⟨"body:63", "40", "", 39, 9, "body"⟩, ⟨"body:63", "63", "8", 64, 15, "body"⟩, ⟨"body:64", "64", "1", 65, 0, "body"⟩, ⟨"body:67", "67", "1", 68, 0, "body"⟩, ⟨"body:74", "33", "2", 32, 1, "body"⟩]
def instr_125_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XIX-2017", 374), ("body:2", "ACT-XV-2017", 425), ("body:12", "ACT-IV-1969", 87), ("body:12", "PO-4-1979", 959), ("body:12", "Control of Narcotic Substances Ordinance, 1996", 962), ("body:15", "ACT-XLV-1860", 399), ("body:24", "ACT-IV-1969", 87), ("body:25", "ACT-V-1898", 164), ("body:31", "ORD-XLIX-2001", 824), ("body:31", "ACT-VII-1990", 228), ("body:31", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 950), ("body:33", "ACT-V-1898", 164), ("body:39", "Companies Ordinance, 1984", 962), ("body:45", "ACT-V-1898", 164), ("body:47", "ACT-V-1898", 164), ("body:49A", "ACT-V-1898", 164), ("body:51", "ACT-V-1898", 164), ("body:51", "ACT-V-1898", 164), ("body:59", "ACT-V-1898", 164), ("body:66", "ACT-XXI-1972", 498), ("body:72", "ACT-IV-1969", 87), ("body:72", "ACT-IV-1969", 87), ("body:74", "ACT-V-1898", 164), ("body:78", "Opium Act, 1857", 962), ("body:78", "Opium Act, 1878", 962), ("body:78", "Dangerous Drugs Act, 1930", 962), ("body:78", "Control of Narcotic Substances Ordinance, 1997", 962)]
def instr_125_defRefs : List (String × String × Nat) :=
  []
def instr_125 : Instr :=
  { code := "ACT-XXV-1997",
    title := "Control of Narcotic Substances Act (CNSA), 1997",
    year := 1997,
    sections := instr_125_sections,
    defs := instr_125_defs,
    internalRefs := instr_125_internalRefs,
    externalRefs := instr_125_externalRefs,
    defRefs := instr_125_defRefs }
theorem instr_125_missing_sec : internalMissingSectionFaults instr_125 = [] := by decide +kernel
theorem instr_125_omitted_sec : internalOmittedSectionFaults instr_125 = [] := by decide +kernel
theorem instr_125_missing_sub : internalMissingSubFaults instr_125 = [] := by decide +kernel
theorem instr_125_omitted_sub : internalOmittedSubFaults instr_125 = [] := by decide +kernel
theorem instr_125_external : externalFaults statuteIndex statuteIndexTree instr_125 = [("body:12", "Control of Narcotic Substances Ordinance, 1996"), ("body:39", "Companies Ordinance, 1984"), ("body:78", "Opium Act, 1857"), ("body:78", "Opium Act, 1878"), ("body:78", "Dangerous Drugs Act, 1930"), ("body:78", "Control of Narcotic Substances Ordinance, 1997")] := by decide +kernel
theorem instr_125_defrefs : defRefFaults instr_125 = [] := by decide +kernel
theorem instr_125_dup_secs : duplicateSectionKeys instr_125 = ["sch1:1", "sch1:1", "sch1:1", "sch1:1", "sch1:01", "sch1:01", "sch1:6"] := by decide +kernel
def instr_125_dup_subs_expected_0 : List (String × String) := [("body:2", "oa/iii"), ("body:2", "v"), ("body:9", "2"), ("body:9", "2"), ("body:9", "3")]
theorem instr_125_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_125_sections_0, [], [], [], []⟩ = instr_125_dup_subs_expected_0 := by decide +kernel
def instr_125_dup_subs_expected_1 : List (String × String) := [("body:46", "3/i"), ("body:46", "3/ii"), ("body:46", "5/i"), ("body:46", "5/ii")]
theorem instr_125_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_125_sections_1, [], [], [], []⟩ = instr_125_dup_subs_expected_1 := by decide +kernel
def instr_125_dup_subs_expected_2 : List (String × String) := []
theorem instr_125_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_125_sections_2, [], [], [], []⟩ = instr_125_dup_subs_expected_2 := by decide +kernel
theorem instr_125_dup_subs : duplicateSubPaths instr_125 = instr_125_dup_subs_expected_0 ++ (instr_125_dup_subs_expected_1 ++ (instr_125_dup_subs_expected_2)) := ((splitDupSub instr_125_sections_0 (instr_125_sections_1 ++ (instr_125_sections_2))).trans (appEq instr_125_dup_subs_0 ((splitDupSub instr_125_sections_1 (instr_125_sections_2)).trans (appEq instr_125_dup_subs_1 instr_125_dup_subs_2))))
theorem instr_125_body_gaps : bodySectionGaps instr_125 = [] := by decide +kernel

-- ORD-XXIV-2001: Controller General of Accounts (Appointment Functions and Powers) Ordinance, 2001
def instr_126_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:appropriation accounts", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Auditor General", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Controller General", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Finance Accounts", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩]
def instr_126_defs : List String :=
  ["appropriation accounts", "Auditor General", "Controller General", "Finance Accounts"]
def instr_126_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩]
def instr_126_externalRefs : List (String × String × Nat) :=
  [("body:2", "Provisions Order, 2000", 962), ("body:2", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_126_defRefs : List (String × String × Nat) :=
  []
def instr_126 : Instr :=
  { code := "ORD-XXIV-2001",
    title := "Controller General of Accounts (Appointment Functions and Powers) Ordinance, 2001",
    year := 2001,
    sections := instr_126_sections,
    defs := instr_126_defs,
    internalRefs := instr_126_internalRefs,
    externalRefs := instr_126_externalRefs,
    defRefs := instr_126_defRefs }
theorem instr_126_missing_sec : internalMissingSectionFaults instr_126 = [] := by decide +kernel
theorem instr_126_omitted_sec : internalOmittedSectionFaults instr_126 = [] := by decide +kernel
theorem instr_126_missing_sub : internalMissingSubFaults instr_126 = [] := by decide +kernel
theorem instr_126_omitted_sub : internalOmittedSubFaults instr_126 = [] := by decide +kernel
theorem instr_126_external : externalFaults statuteIndex statuteIndexTree instr_126 = [("body:2", "Provisions Order, 2000"), ("body:2", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_126_defrefs : defRefFaults instr_126 = [] := by decide +kernel
theorem instr_126_dup_secs : duplicateSectionKeys instr_126 = [] := by decide +kernel
theorem instr_126_dup_subs : duplicateSubPaths instr_126 = [] := by decide +kernel
theorem instr_126_body_gaps : bodySectionGaps instr_126 = [] := by decide +kernel

-- ACT-LII-1976: Cooperative Farming Act, 1976
def instr_127_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:bye-laws", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:committee", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:co-operative farm", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:District Co-operative Council", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:District Co-operative Federation", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:National Co-operative Council", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:nation building department", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:net profits", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:office-bearers", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:produce index units", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:produce income", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Provincial Co-operative Council", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Provincial Co-operative Federation", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:society", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:tenant", .inForce⟩, ⟨"u", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, []⟩]
def instr_127_defs : List String :=
  ["bye-laws", "committee", "co-operative farm", "District Co-operative Council", "District Co-operative Federation", "member", "National Co-operative Council", "nation building department", "net profits", "office-bearers", "prescribed", "produce index units", "produce income", "Provincial Co-operative Council", "Provincial Co-operative Federation", "Registrar", "rules", "society", "tenant"]
def instr_127_internalRefs : List InternalRef :=
  [⟨"body:3", "39", "", 38, 4, "body"⟩, ⟨"body:3", "35", "", 34, 5, "body"⟩, ⟨"body:3", "43", "", 42, 7, "body"⟩, ⟨"body:3", "41", "", 40, 3, "body"⟩, ⟨"body:3", "37", "", 36, 5, "body"⟩, ⟨"body:3", "13", "", 12, 3, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:11", "4", "1/c", 3, 5, "body"⟩, ⟨"body:14", "14", "2", 13, 1, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:24", "23", "4", 22, 3, "body"⟩, ⟨"body:26", "26", "1", 25, 0, "body"⟩, ⟨"body:27", "27", "1", 26, 0, "body"⟩, ⟨"body:28", "4", "1/b", 3, 2, "body"⟩, ⟨"body:28", "28", "1", 27, 0, "body"⟩, ⟨"body:29", "29", "d", 28, 3, "body"⟩, ⟨"body:32", "32", "1", 31, 0, "body"⟩, ⟨"body:32", "32", "2", 31, 5, "body"⟩, ⟨"body:33", "32", "", 31, 7, "body"⟩, ⟨"body:34", "32", "", 31, 7, "body"⟩, ⟨"body:34", "5", "", 4, 0, "body"⟩, ⟨"body:35", "35", "1", 34, 0, "body"⟩, ⟨"body:39", "39", "2", 38, 1, "body"⟩, ⟨"body:42", "40", "", 39, 4, "body"⟩, ⟨"body:43", "43", "1/c", 42, 3, "body"⟩, ⟨"body:45", "45", "1", 44, 0, "body"⟩, ⟨"body:47", "30", "", 29, 0, "body"⟩, ⟨"body:47", "45", "", 44, 6, "body"⟩, ⟨"body:47", "46", "", 45, 5, "body"⟩, ⟨"body:47", "30", "", 29, 0, "body"⟩, ⟨"body:47", "45", "", 44, 6, "body"⟩, ⟨"body:47", "46", "", 45, 5, "body"⟩, ⟨"body:47", "30", "", 29, 0, "body"⟩, ⟨"body:48", "45", "", 44, 6, "body"⟩, ⟨"body:48", "46", "", 45, 5, "body"⟩, ⟨"body:49", "48", "", 47, 3, "body"⟩, ⟨"body:50", "50", "1", 49, 0, "body"⟩, ⟨"body:50", "50", "1", 49, 0, "body"⟩]
def instr_127_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-VII-1925", 220), ("body:3", "ACT-XVII-1967", 452), ("body:3", "Companies Act, 1913", 962), ("body:3", "ACT-VII-1925", 220), ("body:3", "Punjab Tenancy Act, 1887", 962), ("body:11", "Land Reforms Regulation, 1972", 962), ("body:57", "Co-operative Farming Ordinance, 1976", 962)]
def instr_127_defRefs : List (String × String × Nat) :=
  []
def instr_127 : Instr :=
  { code := "ACT-LII-1976",
    title := "Cooperative Farming Act, 1976",
    year := 1976,
    sections := instr_127_sections,
    defs := instr_127_defs,
    internalRefs := instr_127_internalRefs,
    externalRefs := instr_127_externalRefs,
    defRefs := instr_127_defRefs }
theorem instr_127_missing_sec : internalMissingSectionFaults instr_127 = [] := by decide +kernel
theorem instr_127_omitted_sec : internalOmittedSectionFaults instr_127 = [] := by decide +kernel
theorem instr_127_missing_sub : internalMissingSubFaults instr_127 = [] := by decide +kernel
theorem instr_127_omitted_sub : internalOmittedSubFaults instr_127 = [] := by decide +kernel
theorem instr_127_external : externalFaults statuteIndex statuteIndexTree instr_127 = [("body:3", "Companies Act, 1913"), ("body:3", "Punjab Tenancy Act, 1887"), ("body:11", "Land Reforms Regulation, 1972"), ("body:57", "Co-operative Farming Ordinance, 1976")] := by decide +kernel
theorem instr_127_defrefs : defRefFaults instr_127 = [] := by decide +kernel
theorem instr_127_dup_secs : duplicateSectionKeys instr_127 = [] := by decide +kernel
theorem instr_127_dup_subs : duplicateSubPaths instr_127 = [("body:11", "1/a"), ("body:11", "1/b")] := by decide +kernel
theorem instr_127_body_gaps : bodySectionGaps instr_127 = [] := by decide +kernel

-- ORD-XXXIV-1960: Cooperative Societies (Repayment of Loans) Ordinance, 1960
def instr_128_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Cooperative Bank", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Cooperative Society", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:loan", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩]
def instr_128_defs : List String :=
  ["Cooperative Bank", "Cooperative Society", "loan", "Registrar"]
def instr_128_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "a", 2, 0, "body"⟩, ⟨"body:4", "3", "", 2, 3, "body"⟩, ⟨"body:4", "3", "", 2, 3, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "2", 3, 1, "body"⟩, ⟨"body:4", "4", "3", 3, 2, "body"⟩, ⟨"body:5", "6", "", 5, 0, "body"⟩]
def instr_128_externalRefs : List (String × String × Nat) :=
  [("body:2", "Cooperative Societies Act, 1912", 962), ("body:5", "ACT-V-1908", 165)]
def instr_128_defRefs : List (String × String × Nat) :=
  []
def instr_128 : Instr :=
  { code := "ORD-XXXIV-1960",
    title := "Cooperative Societies (Repayment of Loans) Ordinance, 1960",
    year := 1960,
    sections := instr_128_sections,
    defs := instr_128_defs,
    internalRefs := instr_128_internalRefs,
    externalRefs := instr_128_externalRefs,
    defRefs := instr_128_defRefs }
theorem instr_128_missing_sec : internalMissingSectionFaults instr_128 = [] := by decide +kernel
theorem instr_128_omitted_sec : internalOmittedSectionFaults instr_128 = [] := by decide +kernel
theorem instr_128_missing_sub : internalMissingSubFaults instr_128 = [] := by decide +kernel
theorem instr_128_omitted_sub : internalOmittedSubFaults instr_128 = [] := by decide +kernel
theorem instr_128_external : externalFaults statuteIndex statuteIndexTree instr_128 = [("body:2", "Cooperative Societies Act, 1912")] := by decide +kernel
theorem instr_128_defrefs : defRefFaults instr_128 = [] := by decide +kernel
theorem instr_128_dup_secs : duplicateSectionKeys instr_128 = [] := by decide +kernel
theorem instr_128_dup_subs : duplicateSubPaths instr_128 = [] := by decide +kernel
theorem instr_128_body_gaps : bodySectionGaps instr_128 = [] := by decide +kernel

-- ORD-XXXIV-1962: Copyright Ordinance, 1962
def instr_129_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:adaptation", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:architectural work of art", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:artistic work", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"ca", .inForce⟩, ⟨"def:audio-visual work", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:author", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩, ⟨"d/iv", .inForce⟩, ⟨"d/v", .inForce⟩, ⟨"d/vi", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:book", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:calendar year", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:cinematographic work", .inForce⟩, ⟨"ha", .inForce⟩, ⟨"def:copy", .inForce⟩, ⟨"hb", .inForce⟩, ⟨"def:counterfeit copy", .inForce⟩, ⟨"hb/i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:dramatic work", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:engravings", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:exclusive licence", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Government work", .inForce⟩, ⟨"m/i", .inForce⟩, ⟨"m/ii", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:infringing copy", .inForce⟩, ⟨"n/i", .inForce⟩, ⟨"n/ii", .inForce⟩, ⟨"n/iii", .inForce⟩, ⟨"n/iv", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:lecture", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:literary work", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:manuscript", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:musical work", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:newspapers", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Pakistani work", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:performance", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:performing rights society", .inForce⟩, ⟨"v/va", .inForce⟩, ⟨"def:periodical", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:photograph", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:plate", .inForce⟩, ⟨"y", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"z", .inForce⟩, ⟨"def:public libraries", .inForce⟩, ⟨"za", .inForce⟩, ⟨"def:radio diffusion", .inForce⟩, ⟨"zb", .inForce⟩, ⟨"def:record", .inForce⟩, ⟨"zc", .inForce⟩, ⟨"def:recording", .inForce⟩, ⟨"zcc", .inForce⟩, ⟨"def:rental", .inForce⟩, ⟨"zd", .inForce⟩, ⟨"ze", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"zf", .inForce⟩, ⟨"def:work", .inForce⟩, ⟨"zf/i", .inForce⟩, ⟨"zf/ii", .inForce⟩, ⟨"zf/iii", .inForce⟩, ⟨"zg", .inForce⟩, ⟨"def:work of joint authorship", .inForce⟩, ⟨"zh", .inForce⟩, ⟨"def:work of sculpture", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/a/v", .inForce⟩, ⟨"1/a/vi", .inForce⟩, ⟨"1/a/vii", .inForce⟩, ⟨"1/a/viii", .inForce⟩, ⟨"1/a/ix", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/c/iv", .inForce⟩, ⟨"1/c/v", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/d/iii", .inForce⟩, ⟨"1/d/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2A", .omitted⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"a", .inForce⟩, ⟨"def:broadcasting", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:fixation", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:phonogram", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:producer of phonogram", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:rebroadcasting", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩]
def instr_129_sections_1 : List Section :=
  [⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .omitted⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "43A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/d/iii", .inForce⟩, ⟨"1/d/iv", .inForce⟩, ⟨"1/d/v", .inForce⟩, ⟨"1/d/vi", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/i/ii", .inForce⟩, ⟨"1/i/ii", .inForce⟩, ⟨"1/i/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/j/i", .inForce⟩, ⟨"1/j/ii", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/k/i", .inForce⟩, ⟨"1/k/ii", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/q/i", .inForce⟩, ⟨"1/q/ii", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"1/t/i", .inForce⟩, ⟨"1/t/ii", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/w", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/x/i", .inForce⟩, ⟨"1/x/ii", .inForce⟩, ⟨"1/x/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "57A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"def:owner of copyright", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "60A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "65A", .inForce, []⟩,
   ⟨"body", "65B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "65C", .inForce, []⟩,
   ⟨"body", "66", .inForce, [⟨"a", .inForce⟩, ⟨"ab", .inForce⟩, ⟨"ac", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "66A", .inForce, []⟩,
   ⟨"body", "66B", .inForce, []⟩,
   ⟨"body", "66C", .inForce, []⟩,
   ⟨"body", "66D", .inForce, []⟩,
   ⟨"body", "66E", .inForce, []⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩]
def instr_129_sections_2 : List Section :=
  [⟨"body", "69", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "70A", .inForce, []⟩,
   ⟨"body", "70B", .inForce, []⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, []⟩,
   ⟨"body", "73", .inForce, []⟩,
   ⟨"body", "74", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "74A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, []⟩,
   ⟨"body", "76", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "79", .inForce, []⟩,
   ⟨"body", "80", .inForce, []⟩,
   ⟨"body", "81", .inForce, []⟩,
   ⟨"body", "82", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩,
   ⟨"body", "83", .omitted, []⟩,
   ⟨"body", "84", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def instr_129_sections : List Section :=
  instr_129_sections_0 ++ (instr_129_sections_1 ++ (instr_129_sections_2))
def instr_129_defs : List String :=
  ["adaptation", "architectural work of art", "artistic work", "audio-visual work", "author", "Board", "book", "calendar year", "cinematographic work", "copy", "counterfeit copy", "dramatic work", "engravings", "exclusive licence", "Government work", "infringing copy", "lecture", "literary work", "manuscript", "musical work", "newspapers", "Pakistani work", "performance", "performing rights society", "periodical", "photograph", "plate", "prescribed", "public libraries", "radio diffusion", "record", "recording", "rental", "Registrar", "work", "work of joint authorship", "work of sculpture", "broadcasting", "fixation", "phonogram", "producer of phonogram", "rebroadcasting", "owner of copyright"]
def instr_129_internalRefs : List InternalRef :=
  [⟨"body:2", "45", "", 46, 7, "body"⟩, ⟨"body:2", "24", "", 23, 5, "body"⟩, ⟨"body:2", "44", "", 45, 9, "body"⟩, ⟨"body:3", "3", "1/a/i", 2, 2, "body"⟩, ⟨"body:3", "3", "1/a/ii", 2, 3, "body"⟩, ⟨"body:3", "3", "1/a/iii", 2, 4, "body"⟩, ⟨"body:3", "3", "1/a/iv", 2, 5, "body"⟩, ⟨"body:3", "3", "1/a/v", 2, 6, "body"⟩, ⟨"body:3", "3", "1/a/vi", 2, 7, "body"⟩, ⟨"body:3", "3", "1/b/i", 2, 12, "body"⟩, ⟨"body:3", "3", "1/b/ii", 2, 13, "body"⟩, ⟨"body:3", "3", "1/b/iii", 2, 14, "body"⟩, ⟨"body:3", "3", "1/b/iv", 2, 15, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:10", "53", "", 54, 8, "body"⟩, ⟨"body:10", "54", "", 55, 12, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:13", "53", "", 54, 8, "body"⟩, ⟨"body:13", "13", "a", 12, 1, "body"⟩, ⟨"body:13", "13", "a", 12, 1, "body"⟩, ⟨"body:13", "13", "b", 12, 2, "body"⟩, ⟨"body:17", "17", "3", 16, 2, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:22", "53", "", 54, 8, "body"⟩, ⟨"body:24A", "24A", "1", 24, 0, "body"⟩, ⟨"body:24A", "24A", "2", 24, 1, "body"⟩, ⟨"body:25", "24", "", 23, 5, "body"⟩, ⟨"body:25", "24", "", 23, 5, "body"⟩, ⟨"body:30", "10", "2A", 9, 8, "body"⟩, ⟨"body:31", "31", "1", 31, 0, "body"⟩, ⟨"body:32", "31", "", 31, 2, "body"⟩, ⟨"body:33", "32", "", 32, 0, "body"⟩, ⟨"body:36", "36", "1", 36, 0, "body"⟩, ⟨"body:39", "39", "1", 39, 0, "body"⟩, ⟨"body:40", "40", "1", 40, 0, "body"⟩, ⟨"body:46", "78", "", 92, 7, "body"⟩, ⟨"body:47", "47", "1", 48, 0, "body"⟩, ⟨"body:49", "47", "", 48, 4, "body"⟩, ⟨"body:49", "48", "", 49, 0, "body"⟩, ⟨"body:53", "13", "", 12, 6, "body"⟩, ⟨"body:57", "57", "1", 58, 0, "body"⟩, ⟨"body:58", "58", "1", 60, 0, "body"⟩, ⟨"body:58", "58", "1", 60, 0, "body"⟩, ⟨"body:60A", "60A", "1", 63, 0, "body"⟩, ⟨"body:60A", "60A", "1", 63, 0, "body"⟩, ⟨"body:60A", "60A", "2", 63, 1, "body"⟩, ⟨"body:60A", "60A", "1", 63, 0, "body"⟩, ⟨"body:60A", "60A", "2", 63, 1, "body"⟩, ⟨"body:62", "62", "1", 65, 0, "body"⟩, ⟨"body:64", "63", "", 66, 3, "body"⟩, ⟨"body:65", "79", "", 93, 0, "body"⟩, ⟨"body:65", "65", "1", 68, 0, "body"⟩, ⟨"body:65", "65", "2", 68, 1, "body"⟩, ⟨"body:65", "65", "1", 68, 0, "body"⟩, ⟨"body:65B", "65B", "1", 70, 0, "body"⟩, ⟨"body:65C", "65B", "", 70, 3, "body"⟩, ⟨"body:70", "70", "2", 81, 1, "body"⟩, ⟨"body:70A", "57A", "", 59, 8, "body"⟩, ⟨"body:70B", "66", "", 72, 5, "body"⟩, ⟨"body:70B", "66A", "", 73, 0, "body"⟩, ⟨"body:70B", "66B", "", 74, 0, "body"⟩, ⟨"body:70B", "66C", "", 75, 0, "body"⟩, ⟨"body:70B", "66D", "", 76, 0, "body"⟩, ⟨"body:71", "71", "1", 84, 0, "body"⟩, ⟨"body:74", "74", "1", 87, 0, "body"⟩, ⟨"body:74A", "74A", "1", 88, 0, "body"⟩, ⟨"body:75", "73", "", 86, 0, "body"⟩, ⟨"body:75", "74", "2", 87, 2, "body"⟩, ⟨"body:75", "74A", "1", 88, 0, "body"⟩, ⟨"body:77", "76", "", 90, 1, "body"⟩, ⟨"body:77", "4", "2", 3, 6, "body"⟩, ⟨"body:77", "6", "2", 5, 1, "body"⟩, ⟨"body:77", "76", "", 90, 1, "body"⟩, ⟨"body:77", "77", "1", 91, 0, "body"⟩, ⟨"body:84", "83", "", 97, 0, "body"⟩, ⟨"body:84", "3", "", 2, 31, "body"⟩, ⟨"body:84", "83", "", 97, 0, "body"⟩]
def instr_129_externalRefs : List (String × String × Nat) :=
  [("body:2", "West Pakistan Press and Publications Ordinance, 1963", 962), ("body:2", "West Pakistan Press and Publications Ordinance, 1963", 962), ("body:2", "West Pakistan Press and Publications Ordinance, 1963", 962), ("body:2", "West Pakistan Press and Publications Ordinance, 1963", 962), ("body:12", "Patents and Designs Act, 1911", 962), ("body:12", "Patents and Designs Act, 1911", 962), ("body:46", "ACT-V-1898", 164), ("body:46", "ACT-V-1898", 164), ("body:46", "ACT-XLV-1860", 399), ("body:46", "ACT-XLV-1860", 399), ("body:48", "Registration of Printing Press and Publication Ordinance, 1989", 962), ("body:57A", "ORD-XLIII-1979", 819), ("body:58", "ACT-IV-1969", 87), ("body:65B", "ACT-IV-1969", 87), ("body:65B", "ACT-IV-1969", 87), ("body:65B", "ACT-IV-1969", 87), ("body:78", "ACT-V-1908", 165), ("body:81", "ACT-XLV-1860", 399)]
def instr_129_defRefs : List (String × String × Nat) :=
  []
def instr_129 : Instr :=
  { code := "ORD-XXXIV-1962",
    title := "Copyright Ordinance, 1962",
    year := 1962,
    sections := instr_129_sections,
    defs := instr_129_defs,
    internalRefs := instr_129_internalRefs,
    externalRefs := instr_129_externalRefs,
    defRefs := instr_129_defRefs }
theorem instr_129_missing_sec : internalMissingSectionFaults instr_129 = [] := by decide +kernel
theorem instr_129_omitted_sec : internalOmittedSectionFaults instr_129 = [("body:84", "83"), ("body:84", "83")] := by decide +kernel
theorem instr_129_missing_sub : internalMissingSubFaults instr_129 = [] := by decide +kernel
theorem instr_129_omitted_sub : internalOmittedSubFaults instr_129 = [("body:30", "10", "2A")] := by decide +kernel
theorem instr_129_external : externalFaults statuteIndex statuteIndexTree instr_129 = [("body:2", "West Pakistan Press and Publications Ordinance, 1963"), ("body:2", "West Pakistan Press and Publications Ordinance, 1963"), ("body:2", "West Pakistan Press and Publications Ordinance, 1963"), ("body:2", "West Pakistan Press and Publications Ordinance, 1963"), ("body:12", "Patents and Designs Act, 1911"), ("body:12", "Patents and Designs Act, 1911"), ("body:48", "Registration of Printing Press and Publication Ordinance, 1989")] := by decide +kernel
theorem instr_129_defrefs : defRefFaults instr_129 = [] := by decide +kernel
theorem instr_129_dup_secs : duplicateSectionKeys instr_129 = [] := by decide +kernel
def instr_129_dup_subs_expected_0 : List (String × String) := []
theorem instr_129_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_129_sections_0, [], [], [], []⟩ = instr_129_dup_subs_expected_0 := by decide +kernel
def instr_129_dup_subs_expected_1 : List (String × String) := [("body:57", "1/i/ii"), ("body:57", "1/x/ii")]
theorem instr_129_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_129_sections_1, [], [], [], []⟩ = instr_129_dup_subs_expected_1 := by decide +kernel
def instr_129_dup_subs_expected_2 : List (String × String) := []
theorem instr_129_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_129_sections_2, [], [], [], []⟩ = instr_129_dup_subs_expected_2 := by decide +kernel
theorem instr_129_dup_subs : duplicateSubPaths instr_129 = instr_129_dup_subs_expected_0 ++ (instr_129_dup_subs_expected_1 ++ (instr_129_dup_subs_expected_2)) := ((splitDupSub instr_129_sections_0 (instr_129_sections_1 ++ (instr_129_sections_2))).trans (appEq instr_129_dup_subs_0 ((splitDupSub instr_129_sections_1 (instr_129_sections_2)).trans (appEq instr_129_dup_subs_1 instr_129_dup_subs_2))))
theorem instr_129_body_gaps : bodySectionGaps instr_129 = [] := by decide +kernel

-- ORD-L-2000: Corporate Industrial Restructuring Corporation Ordinance, 2000
def instr_130_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Administration Committee", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:bonds", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:book value", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Chief Executive", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:collateral", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Corporation", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:director", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:financial asset", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Financial Institution", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Government entity", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:non-performing asset", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:obligor", .inForce⟩, ⟨"p", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:State Bank", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/bb", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/expl", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/k", .inForce⟩, ⟨"3/l", .inForce⟩, ⟨"3/m", .inForce⟩, ⟨"3/n", .inForce⟩, ⟨"3/o", .inForce⟩, ⟨"3/p", .inForce⟩, ⟨"3/q", .inForce⟩, ⟨"3/r", .inForce⟩, ⟨"3/s", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"15/expl", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩]
def instr_130_defs : List String :=
  ["Administration Committee", "Board", "bonds", "book value", "Chairman", "Chief Executive", "collateral", "Commission", "Corporation", "director", "financial asset", "Financial Institution", "Government entity", "non-performing asset", "obligor", "regulations", "rules", "Schedule", "State Bank"]
def instr_130_internalRefs : List InternalRef :=
  [⟨"body:2", "12", "", 11, 3, "body"⟩, ⟨"body:2", "6", "", 5, 15, "body"⟩, ⟨"body:2", "4", "", 3, 3, "body"⟩, ⟨"body:2", "2", "a", 1, 0, "body"⟩, ⟨"body:2", "2", "b", 1, 2, "body"⟩, ⟨"body:2", "2", "a", 1, 0, "body"⟩, ⟨"body:2", "2", "b", 1, 2, "body"⟩, ⟨"body:5", "18", "", 17, 13, "body"⟩, ⟨"body:6", "2", "", 1, 47, "body"⟩, ⟨"body:6", "6", "1/f", 5, 7, "body"⟩, ⟨"body:6", "6", "1/a", 5, 1, "body"⟩, ⟨"body:6", "6", "1/b", 5, 2, "body"⟩, ⟨"body:6", "6", "1/c", 5, 4, "body"⟩, ⟨"body:6", "6", "1/d", 5, 5, "body"⟩, ⟨"body:6", "6", "1/e", 5, 6, "body"⟩, ⟨"body:6", "6", "1/f", 5, 7, "body"⟩, ⟨"body:6", "6", "1/g", 5, 8, "body"⟩, ⟨"body:8", "18", "", 17, 13, "body"⟩, ⟨"body:8", "8", "3/a", 7, 3, "body"⟩, ⟨"body:8", "8", "3/b", 7, 4, "body"⟩, ⟨"body:8", "8", "3/c", 7, 5, "body"⟩, ⟨"body:8", "8", "3/d", 7, 6, "body"⟩, ⟨"body:8", "8", "3/e", 7, 7, "body"⟩, ⟨"body:8", "8", "3/f", 7, 8, "body"⟩, ⟨"body:8", "8", "3/g", 7, 9, "body"⟩, ⟨"body:8", "8", "3/h", 7, 10, "body"⟩, ⟨"body:8", "8", "3/i", 7, 11, "body"⟩, ⟨"body:8", "8", "3/j", 7, 12, "body"⟩, ⟨"body:8", "8", "3/k", 7, 13, "body"⟩, ⟨"body:8", "8", "3/l", 7, 14, "body"⟩, ⟨"body:8", "8", "3/m", 7, 15, "body"⟩, ⟨"body:8", "8", "3/n", 7, 16, "body"⟩, ⟨"body:8", "8", "3/o", 7, 17, "body"⟩, ⟨"body:8", "8", "3/p", 7, 18, "body"⟩, ⟨"body:8", "8", "3/q", 7, 19, "body"⟩, ⟨"body:8", "8", "3/r", 7, 20, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "2", 9, 2, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "2", 9, 2, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "2", 9, 2, "body"⟩, ⟨"body:10", "10", "3", 9, 3, "body"⟩, ⟨"body:10", "10", "7", 9, 7, "body"⟩, ⟨"body:10", "10", "9", 9, 10, "body"⟩, ⟨"body:10", "10", "10", 9, 11, "body"⟩, ⟨"body:10", "10", "11", 9, 12, "body"⟩, ⟨"body:10", "10", "9", 9, 10, "body"⟩, ⟨"body:10", "10", "11", 9, 12, "body"⟩, ⟨"body:11", "10", "1", 9, 0, "body"⟩, ⟨"body:14", "14", "3", 13, 2, "body"⟩, ⟨"body:18", "8", "3", 7, 2, "body"⟩, ⟨"body:19", "32", "", 31, 3, "body"⟩, ⟨"body:20", "2", "1", 1, 47, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:26", "26", "1", 25, 0, "body"⟩, ⟨"body:28", "28", "1", 27, 0, "body"⟩, ⟨"body:32", "32", "1", 31, 0, "body"⟩, ⟨"body:35", "21", "", 20, 0, "body"⟩, ⟨"body:35", "35", "1", 34, 0, "body"⟩, ⟨"body:38", "38", "1", 37, 0, "body"⟩]
def instr_130_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLII-1997", 389), ("body:10", "Companies Ordinance, 1984", 962), ("body:16", "ACT-XLV-1860", 399), ("body:18", "Companies Ordinance, 1984", 962), ("body:19", "ORD-LVII-1962", 726), ("body:19", "ACT-XXXIII-1956", 617), ("body:22", "ORD-LVII-1962", 726), ("body:23", "Companies Ordinance, 1984", 962), ("body:23", "Companies Ordinance, 1984", 962), ("body:23", "Companies Ordinance, 1984", 962), ("body:26", "ORD-X-1961", 775), ("body:32", "ACT-V-1908", 165), ("body:32", "ORD-LVII-1962", 726), ("body:32", "ORD-IX-1984", 704), ("body:32", "Banking Courts (Recovery of Loans, Advances, Credits and Finances) Act, 1997", 962), ("body:32", "Companies Ordinance, 1984", 962), ("body:37", "Land Revenue Act, 1967", 962)]
def instr_130_defRefs : List (String × String × Nat) :=
  []
def instr_130 : Instr :=
  { code := "ORD-L-2000",
    title := "Corporate Industrial Restructuring Corporation Ordinance, 2000",
    year := 2000,
    sections := instr_130_sections,
    defs := instr_130_defs,
    internalRefs := instr_130_internalRefs,
    externalRefs := instr_130_externalRefs,
    defRefs := instr_130_defRefs }
theorem instr_130_missing_sec : internalMissingSectionFaults instr_130 = [] := by decide +kernel
theorem instr_130_omitted_sec : internalOmittedSectionFaults instr_130 = [] := by decide +kernel
theorem instr_130_missing_sub : internalMissingSubFaults instr_130 = [("body:20", "2", "1")] := by decide +kernel
theorem instr_130_omitted_sub : internalOmittedSubFaults instr_130 = [] := by decide +kernel
theorem instr_130_external : externalFaults statuteIndex statuteIndexTree instr_130 = [("body:10", "Companies Ordinance, 1984"), ("body:18", "Companies Ordinance, 1984"), ("body:23", "Companies Ordinance, 1984"), ("body:23", "Companies Ordinance, 1984"), ("body:23", "Companies Ordinance, 1984"), ("body:32", "Banking Courts (Recovery of Loans, Advances, Credits and Finances) Act, 1997"), ("body:32", "Companies Ordinance, 1984"), ("body:37", "Land Revenue Act, 1967")] := by decide +kernel
theorem instr_130_defrefs : defRefFaults instr_130 = [] := by decide +kernel
theorem instr_130_dup_secs : duplicateSectionKeys instr_130 = [] := by decide +kernel
theorem instr_130_dup_subs : duplicateSubPaths instr_130 = [("body:2", "a"), ("body:2", "b"), ("body:2", "c"), ("body:2", "a"), ("body:2", "b")] := by decide +kernel
theorem instr_130_body_gaps : bodySectionGaps instr_130 = [] := by decide +kernel

-- ACT-IX-2018: Corporate Rehabilitation Act, 2018
def instr_131_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:administrator", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:administration committee", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:debt", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:creditor", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:debtor", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:insolvency expert", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:class of interests", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:mediator", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:Ordinance", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:order of mediation", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:plan of rehabilitation", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:property", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:qualifying creditors", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"def:security interest", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:statement of affairs", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/a/i", .inForce⟩, ⟨"3/a/ii", .inForce⟩, ⟨"3/a/iii", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/g/i", .inForce⟩, ⟨"1/g/ii", .inForce⟩, ⟨"1/g/iii", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_131_sections_1 : List Section :=
  [⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩]
def instr_131_sections : List Section :=
  instr_131_sections_0 ++ (instr_131_sections_1)
def instr_131_defs : List String :=
  ["administrator", "administration committee", "debt", "Commission", "Court", "creditor", "debtor", "insolvency expert", "class of interests", "mediator", "Ordinance", "order of mediation", "plan of rehabilitation", "prescribed", "property", "qualifying creditors", "regulations", "rules", "security interest", "statement of affairs"]
def instr_131_internalRefs : List InternalRef :=
  [⟨"body:2", "20", "", 19, 15, "body"⟩, ⟨"body:2", "26", "", 25, 3, "body"⟩, ⟨"body:2", "6", "", 5, 9, "body"⟩, ⟨"body:2", "5", "", 4, 3, "body"⟩, ⟨"body:2", "10", "", 9, 13, "body"⟩, ⟨"body:2", "10", "", 9, 13, "body"⟩, ⟨"body:2", "7", "", 6, 17, "body"⟩, ⟨"body:2", "9", "", 8, 10, "body"⟩, ⟨"body:6", "17", "", 16, 12, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:8", "8", "3", 7, 2, "body"⟩, ⟨"body:8", "8", "2", 7, 1, "body"⟩, ⟨"body:10", "8", "", 7, 11, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:12", "14", "", 13, 7, "body"⟩, ⟨"body:12", "17", "", 16, 12, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:12", "12", "2", 11, 3, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:17", "10", "", 9, 13, "body"⟩, ⟨"body:18", "22", "", 21, 4, "body"⟩, ⟨"body:19", "18", "", 17, 9, "body"⟩, ⟨"body:19", "19", "3", 18, 2, "body"⟩, ⟨"body:22", "22", "2", 21, 1, "body"⟩, ⟨"body:23", "23", "1/c", 22, 3, "body"⟩, ⟨"body:23", "23", "1", 22, 0, "body"⟩, ⟨"body:32", "20", "", 19, 15, "body"⟩, ⟨"body:34", "34", "2", 33, 6, "body"⟩]
def instr_131_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLII-1997", 389), ("body:2", "ORD-XLVI-2001", 832), ("body:2", "Companies Ordinance, 2016", 962), ("body:2", "ACT-XXXIII-1956", 617), ("body:3", "ACT-V-1908", 165), ("body:3", "ACT-V-1898", 164), ("body:6", "Insurance Ordinance, 2000", 962), ("body:19", "ORD-XLVI-2001", 832), ("body:38", "ACT-IX-1908", 106), ("body:38", "ACT-IX-1908", 106)]
def instr_131_defRefs : List (String × String × Nat) :=
  []
def instr_131 : Instr :=
  { code := "ACT-IX-2018",
    title := "Corporate Rehabilitation Act, 2018",
    year := 2018,
    sections := instr_131_sections,
    defs := instr_131_defs,
    internalRefs := instr_131_internalRefs,
    externalRefs := instr_131_externalRefs,
    defRefs := instr_131_defRefs }
theorem instr_131_missing_sec : internalMissingSectionFaults instr_131 = [] := by decide +kernel
theorem instr_131_omitted_sec : internalOmittedSectionFaults instr_131 = [] := by decide +kernel
theorem instr_131_missing_sub : internalMissingSubFaults instr_131 = [] := by decide +kernel
theorem instr_131_omitted_sub : internalOmittedSubFaults instr_131 = [] := by decide +kernel
theorem instr_131_external : externalFaults statuteIndex statuteIndexTree instr_131 = [("body:2", "Companies Ordinance, 2016"), ("body:6", "Insurance Ordinance, 2000")] := by decide +kernel
theorem instr_131_defrefs : defRefFaults instr_131 = [] := by decide +kernel
theorem instr_131_dup_secs : duplicateSectionKeys instr_131 = [] := by decide +kernel
def instr_131_dup_subs_expected_0 : List (String × String) := []
theorem instr_131_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_131_sections_0, [], [], [], []⟩ = instr_131_dup_subs_expected_0 := by decide +kernel
def instr_131_dup_subs_expected_1 : List (String × String) := []
theorem instr_131_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_131_sections_1, [], [], [], []⟩ = instr_131_dup_subs_expected_1 := by decide +kernel
theorem instr_131_dup_subs : duplicateSubPaths instr_131 = instr_131_dup_subs_expected_0 ++ (instr_131_dup_subs_expected_1) := ((splitDupSub instr_131_sections_0 (instr_131_sections_1)).trans (appEq instr_131_dup_subs_0 instr_131_dup_subs_1))
theorem instr_131_body_gaps : bodySectionGaps instr_131 = [] := by decide +kernel

-- ACT-XXXII-2016: Corporate Restructuring Companies Act, 2016
def instr_132_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:affiliate", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"def:collateral", .inForce⟩, ⟨"1/iia", .inForce⟩, ⟨"def:Companies Act", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"def:control", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"def:corporate restructuring company", .inForce⟩, ⟨"1/iv/a", .inForce⟩, ⟨"1/iv/b", .inForce⟩, ⟨"1/iv/v", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"def:financial asset", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"def:financial institution", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"def:Government Agency", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"def:obligor", .inForce⟩, ⟨"1/xiii", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"1/xiv", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/xv", .inForce⟩, ⟨"def:property", .inForce⟩, ⟨"1/xvi", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"1/xvii", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/xviii", .inForce⟩, ⟨"def:security interest", .inForce⟩, ⟨"1/xix", .inForce⟩, ⟨"def:SECP Act", .inForce⟩, ⟨"1/xx", .inForce⟩, ⟨"def:speculative transaction", .inForce⟩, ⟨"1/xx/a", .inForce⟩, ⟨"1/xx/b", .inForce⟩, ⟨"1/xx/c", .inForce⟩, ⟨"1/xx/d", .inForce⟩, ⟨"1/xxi", .inForce⟩, ⟨"def:transferor", .inForce⟩, ⟨"1/xxia", .inForce⟩, ⟨"def:trust", .inForce⟩, ⟨"1/xxii", .inForce⟩, ⟨"def:vesting date", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/e/i", .inForce⟩, ⟨"1/e/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6B", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7A", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7B", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"14/a", .inForce⟩, ⟨"14/b", .inForce⟩, ⟨"14/b/i", .inForce⟩, ⟨"14/b/ii", .inForce⟩, ⟨"14/b/iii", .inForce⟩, ⟨"14/b/iv", .inForce⟩, ⟨"14/b/v", .inForce⟩, ⟨"14/b/vi", .inForce⟩, ⟨"14/c", .inForce⟩, ⟨"14/c/i", .inForce⟩, ⟨"14/c/ii", .inForce⟩, ⟨"14/c/iii", .inForce⟩, ⟨"14/c/iv", .inForce⟩, ⟨"14/c/v", .inForce⟩, ⟨"14/c/vi", .inForce⟩, ⟨"14/c/vii", .inForce⟩, ⟨"14/c/viii", .inForce⟩, ⟨"14/d", .inForce⟩, ⟨"14/d/i", .inForce⟩, ⟨"14/d/ii", .inForce⟩, ⟨"14/d/iii", .inForce⟩]⟩,
   ⟨"body", "8B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩]
def instr_132_defs : List String :=
  ["affiliate", "collateral", "Companies Act", "control", "corporate restructuring company", "Commission", "financial asset", "financial institution", "Government Agency", "obligor", "person", "prescribed", "property", "regulations", "rules", "security interest", "SECP Act", "speculative transaction", "transferor", "trust", "vesting date"]
def instr_132_internalRefs : List InternalRef :=
  [⟨"body:2", "8A", "", 12, 43, "body"⟩, ⟨"body:2", "6", "", 5, 9, "body"⟩, ⟨"body:2", "6A", "", 6, 5, "body"⟩, ⟨"body:2", "6", "", 5, 9, "body"⟩, ⟨"body:5", "4", "", 3, 2, "body"⟩, ⟨"body:5", "6A", "", 6, 5, "body"⟩, ⟨"body:5", "6B", "", 7, 1, "body"⟩, ⟨"body:5", "8A", "", 12, 43, "body"⟩, ⟨"body:6", "6", "", 5, 9, "body"⟩, ⟨"body:6", "6", "1/e", 5, 5, "body"⟩, ⟨"body:6A", "6A", "", 6, 5, "body"⟩, ⟨"body:6A", "6A", "1", 6, 0, "body"⟩, ⟨"body:8A", "6", "1/e", 5, 5, "body"⟩, ⟨"body:8A", "8A", "1", 12, 0, "body"⟩, ⟨"body:8A", "8A", "2", 12, 1, "body"⟩, ⟨"body:8A", "8A", "1", 12, 0, "body"⟩, ⟨"body:8A", "8A", "1", 12, 0, "body"⟩, ⟨"body:8A", "8A", "9", 12, 16, "body"⟩, ⟨"body:8A", "8A", "6", 12, 10, "body"⟩, ⟨"body:8A", "8A", "14/a", 12, 22, "body"⟩, ⟨"body:8A", "8A", "14/b", 12, 23, "body"⟩, ⟨"body:8A", "8A", "14/c", 12, 30, "body"⟩, ⟨"body:8A", "8A", "14/d", 12, 39, "body"⟩, ⟨"body:8A", "8A", "14/e", 12, 43, "body"⟩, ⟨"body:8A", "8A", "14/f", 12, 43, "body"⟩, ⟨"body:8A", "8A", "14/g", 12, 43, "body"⟩, ⟨"body:8B", "8B", "1", 13, 0, "body"⟩]
def instr_132_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XIX-2017", 374), ("body:2", "ORD-XLVI-2001", 832), ("body:2", "ACT-XLII-1997", 389), ("body:5", "ORD-XLVI-2001", 832), ("body:6A", "ACT-II-1882", 23), ("body:7", "ORD-XLVI-2001", 832), ("body:7", "ORD-IX-1984", 704), ("body:7", "ACT-V-1908", 165), ("body:7", "ACT-V-1898", 164), ("body:7", "ORD-XLVI-2001", 832), ("body:7", "ORD-LVII-1962", 726), ("body:7B", "ACT-XI-2015", 294), ("body:14", "ACT-V-1908", 165), ("body:19", "Corporate Restructuring Companies (Amendment) Act, 2021", 962)]
def instr_132_defRefs : List (String × String × Nat) :=
  []
def instr_132 : Instr :=
  { code := "ACT-XXXII-2016",
    title := "Corporate Restructuring Companies Act, 2016",
    year := 2016,
    sections := instr_132_sections,
    defs := instr_132_defs,
    internalRefs := instr_132_internalRefs,
    externalRefs := instr_132_externalRefs,
    defRefs := instr_132_defRefs }
theorem instr_132_missing_sec : internalMissingSectionFaults instr_132 = [] := by decide +kernel
theorem instr_132_omitted_sec : internalOmittedSectionFaults instr_132 = [] := by decide +kernel
theorem instr_132_missing_sub : internalMissingSubFaults instr_132 = [("body:8A", "8A", "14/e"), ("body:8A", "8A", "14/f"), ("body:8A", "8A", "14/g")] := by decide +kernel
theorem instr_132_omitted_sub : internalOmittedSubFaults instr_132 = [] := by decide +kernel
theorem instr_132_external : externalFaults statuteIndex statuteIndexTree instr_132 = [("body:19", "Corporate Restructuring Companies (Amendment) Act, 2021")] := by decide +kernel
theorem instr_132_defrefs : defRefFaults instr_132 = [] := by decide +kernel
theorem instr_132_dup_secs : duplicateSectionKeys instr_132 = [] := by decide +kernel
theorem instr_132_dup_subs : duplicateSubPaths instr_132 = [] := by decide +kernel
theorem instr_132_body_gaps : bodySectionGaps instr_132 = [] := by decide +kernel

-- ORD-XIII-1978: Corporation Employees (Special Powers) Ordinance, 1978
def instr_133_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:person in Corporation service", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩]
def instr_133_defs : List String :=
  ["person in Corporation service"]
def instr_133_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "", 2, 0, "body"⟩]
def instr_133_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-LXX-1973", 150)]
def instr_133_defRefs : List (String × String × Nat) :=
  []
def instr_133 : Instr :=
  { code := "ORD-XIII-1978",
    title := "Corporation Employees (Special Powers) Ordinance, 1978",
    year := 1978,
    sections := instr_133_sections,
    defs := instr_133_defs,
    internalRefs := instr_133_internalRefs,
    externalRefs := instr_133_externalRefs,
    defRefs := instr_133_defRefs }
theorem instr_133_missing_sec : internalMissingSectionFaults instr_133 = [] := by decide +kernel
theorem instr_133_omitted_sec : internalOmittedSectionFaults instr_133 = [] := by decide +kernel
theorem instr_133_missing_sub : internalMissingSubFaults instr_133 = [] := by decide +kernel
theorem instr_133_omitted_sub : internalOmittedSubFaults instr_133 = [] := by decide +kernel
theorem instr_133_external : externalFaults statuteIndex statuteIndexTree instr_133 = [] := by decide +kernel
theorem instr_133_defrefs : defRefFaults instr_133 = [] := by decide +kernel
theorem instr_133_dup_secs : duplicateSectionKeys instr_133 = [] := by decide +kernel
theorem instr_133_dup_subs : duplicateSubPaths instr_133 = [] := by decide +kernel
theorem instr_133_body_gaps : bodySectionGaps instr_133 = [] := by decide +kernel

-- ACT-XIV-1966: Cost and Management Accountants Act, 1966
def instr_134_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:associate", .inForce⟩, ⟨"1/aa", .inForce⟩, ⟨"def:cost and management accountant", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:dissolved company", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:fellow", .inForce⟩, ⟨"1/e", .omitted⟩, ⟨"1/f", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:President", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:Register", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:Vice-President", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:year", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/y", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def instr_134_sections_1 : List Section :=
  [⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_134_sections : List Section :=
  instr_134_sections_0 ++ (instr_134_sections_1)
def instr_134_defs : List String :=
  ["associate", "cost and management accountant", "Council", "dissolved company", "fellow", "Institute", "prescribed", "President", "Register", "Vice-President", "year"]
def instr_134_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "1/a", 3, 1, "body"⟩, ⟨"body:4", "4", "1/b", 3, 2, "body"⟩, ⟨"body:4", "4", "1/c", 3, 3, "body"⟩, ⟨"body:4", "4", "1/d", 3, 4, "body"⟩, ⟨"body:5", "5", "3", 4, 2, "body"⟩, ⟨"body:8", "4", "", 3, 9, "body"⟩, ⟨"body:10", "9", "2/b", 8, 3, "body"⟩, ⟨"body:10", "9", "2/b", 8, 3, "body"⟩, ⟨"body:11", "9", "2/b", 8, 3, "body"⟩, ⟨"body:11", "11", "5", 10, 8, "body"⟩, ⟨"body:11", "11", "4", 10, 7, "body"⟩, ⟨"body:11", "11", "6", 10, 9, "body"⟩, ⟨"body:12", "20", "", 19, 7, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:20", "8", "", 7, 7, "body"⟩, ⟨"body:20", "20", "1/c", 19, 3, "body"⟩, ⟨"body:20", "20", "1/d", 19, 4, "body"⟩, ⟨"body:20", "20", "2", 19, 5, "body"⟩, ⟨"body:21", "34", "", 33, 30, "body"⟩, ⟨"body:22", "22", "1", 21, 0, "body"⟩, ⟨"body:23", "23", "1", 22, 0, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:25", "21", "", 20, 2, "body"⟩, ⟨"body:25", "24", "", 23, 2, "body"⟩, ⟨"body:25", "23", "", 22, 2, "body"⟩, ⟨"body:25", "25", "1", 24, 0, "body"⟩, ⟨"body:33", "33", "1", 32, 0, "body"⟩, ⟨"body:34", "5", "4", 4, 3, "body"⟩, ⟨"body:34", "29", "", 28, 2, "body"⟩]
def instr_134_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Act, 1913", 962), ("body:18", "ORD-X-1961", 775), ("body:18", "ACT-XXXIII-1956", 617), ("body:27", "Companies Act, 1913", 962)]
def instr_134_defRefs : List (String × String × Nat) :=
  []
def instr_134 : Instr :=
  { code := "ACT-XIV-1966",
    title := "Cost and Management Accountants Act, 1966",
    year := 1966,
    sections := instr_134_sections,
    defs := instr_134_defs,
    internalRefs := instr_134_internalRefs,
    externalRefs := instr_134_externalRefs,
    defRefs := instr_134_defRefs }
theorem instr_134_missing_sec : internalMissingSectionFaults instr_134 = [] := by decide +kernel
theorem instr_134_omitted_sec : internalOmittedSectionFaults instr_134 = [] := by decide +kernel
theorem instr_134_missing_sub : internalMissingSubFaults instr_134 = [] := by decide +kernel
theorem instr_134_omitted_sub : internalOmittedSubFaults instr_134 = [] := by decide +kernel
theorem instr_134_external : externalFaults statuteIndex statuteIndexTree instr_134 = [("body:2", "Companies Act, 1913"), ("body:27", "Companies Act, 1913")] := by decide +kernel
theorem instr_134_defrefs : defRefFaults instr_134 = [] := by decide +kernel
theorem instr_134_dup_secs : duplicateSectionKeys instr_134 = [] := by decide +kernel
def instr_134_dup_subs_expected_0 : List (String × String) := []
theorem instr_134_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_134_sections_0, [], [], [], []⟩ = instr_134_dup_subs_expected_0 := by decide +kernel
def instr_134_dup_subs_expected_1 : List (String × String) := []
theorem instr_134_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_134_sections_1, [], [], [], []⟩ = instr_134_dup_subs_expected_1 := by decide +kernel
theorem instr_134_dup_subs : duplicateSubPaths instr_134 = instr_134_dup_subs_expected_0 ++ (instr_134_dup_subs_expected_1) := ((splitDupSub instr_134_sections_0 (instr_134_sections_1)).trans (appEq instr_134_dup_subs_0 instr_134_dup_subs_1))
theorem instr_134_body_gaps : bodySectionGaps instr_134 = [] := by decide +kernel

-- ACT-XVII-2017: Costs of Litigation Act, 2017
def instr_135_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/i/b", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_135_defs : List String :=
  []
def instr_135_internalRefs : List InternalRef :=
  []
def instr_135_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1908", 165), ("body:3", "ACT-V-1898", 164)]
def instr_135_defRefs : List (String × String × Nat) :=
  []
def instr_135 : Instr :=
  { code := "ACT-XVII-2017",
    title := "Costs of Litigation Act, 2017",
    year := 2017,
    sections := instr_135_sections,
    defs := instr_135_defs,
    internalRefs := instr_135_internalRefs,
    externalRefs := instr_135_externalRefs,
    defRefs := instr_135_defRefs }
theorem instr_135_missing_sec : internalMissingSectionFaults instr_135 = [] := by decide +kernel
theorem instr_135_omitted_sec : internalOmittedSectionFaults instr_135 = [] := by decide +kernel
theorem instr_135_missing_sub : internalMissingSubFaults instr_135 = [] := by decide +kernel
theorem instr_135_omitted_sub : internalOmittedSubFaults instr_135 = [] := by decide +kernel
theorem instr_135_external : externalFaults statuteIndex statuteIndexTree instr_135 = [] := by decide +kernel
theorem instr_135_defrefs : defRefFaults instr_135 = [] := by decide +kernel
theorem instr_135_dup_secs : duplicateSectionKeys instr_135 = [] := by decide +kernel
theorem instr_135_dup_subs : duplicateSubPaths instr_135 = [("body:2", "1"), ("body:2", "1"), ("body:2", "2")] := by decide +kernel
theorem instr_135_body_gaps : bodySectionGaps instr_135 = [] := by decide +kernel

-- ACT-XXXVIII-1957: Cotton Act, 1957
def instr_136_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:contract", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:cotton", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:factory selection contract", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:notified order", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:pressing factory", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .omitted, []⟩]
def instr_136_defs : List String :=
  ["contract", "cotton", "factory selection contract", "notified order", "pressing factory"]
def instr_136_internalRefs : List InternalRef :=
  [⟨"body:1", "6", "", 5, 3, "body"⟩, ⟨"body:10", "10", "2", 9, 1, "body"⟩, ⟨"body:10", "10", "2", 9, 1, "body"⟩, ⟨"body:10", "10", "2", 9, 1, "body"⟩, ⟨"body:10", "10", "2", 9, 1, "body"⟩, ⟨"body:10", "10", "2", 9, 1, "body"⟩, ⟨"body:10", "10", "2", 9, 1, "body"⟩, ⟨"body:10", "10", "2", 9, 1, "body"⟩, ⟨"body:10", "10", "2", 9, 1, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:12", "12", "3", 11, 2, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩]
def instr_136_externalRefs : List (String × String × Nat) :=
  [("body:6", "ACT-X-1940", 265), ("body:6", "ACT-I-1894", 5), ("body:15", "ACT-XLV-1860", 399), ("body:16", "ACT-V-1898", 164), ("body:17", "Evidence Act, 1872", 962)]
def instr_136_defRefs : List (String × String × Nat) :=
  []
def instr_136 : Instr :=
  { code := "ACT-XXXVIII-1957",
    title := "Cotton Act, 1957",
    year := 1957,
    sections := instr_136_sections,
    defs := instr_136_defs,
    internalRefs := instr_136_internalRefs,
    externalRefs := instr_136_externalRefs,
    defRefs := instr_136_defRefs }
theorem instr_136_missing_sec : internalMissingSectionFaults instr_136 = [] := by decide +kernel
theorem instr_136_omitted_sec : internalOmittedSectionFaults instr_136 = [] := by decide +kernel
theorem instr_136_missing_sub : internalMissingSubFaults instr_136 = [] := by decide +kernel
theorem instr_136_omitted_sub : internalOmittedSubFaults instr_136 = [] := by decide +kernel
theorem instr_136_external : externalFaults statuteIndex statuteIndexTree instr_136 = [("body:17", "Evidence Act, 1872")] := by decide +kernel
theorem instr_136_defrefs : defRefFaults instr_136 = [] := by decide +kernel
theorem instr_136_dup_secs : duplicateSectionKeys instr_136 = [] := by decide +kernel
theorem instr_136_dup_subs : duplicateSubPaths instr_136 = [] := by decide +kernel
theorem instr_136_body_gaps : bodySectionGaps instr_136 = [] := by decide +kernel

-- ACT-XIV-1923: Cotton Cess Act, 1923
def instr_137_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Collector", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:the Committee", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:cotton", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Collector of Customs", .inForce⟩, ⟨"dd", .inForce⟩, ⟨"def:customs-port", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:mill", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .omitted, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12A", .omitted, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩]
def instr_137_defs : List String :=
  ["Collector", "the Committee", "cotton", "Collector of Customs", "customs-port", "mill", "prescribed"]
def instr_137_internalRefs : List InternalRef :=
  [⟨"body:7", "6", "", 5, 3, "body"⟩, ⟨"body:7", "6", "", 5, 3, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:9", "7", "", 6, 4, "body"⟩, ⟨"body:9", "8", "", 7, 2, "body"⟩, ⟨"body:9", "7", "", 6, 4, "body"⟩, ⟨"body:9", "7", "", 6, 4, "body"⟩, ⟨"body:10", "10", "2", 9, 1, "body"⟩, ⟨"body:15", "4", "", 3, 4, "body"⟩, ⟨"body:16", "15", "", 15, 21, "body"⟩, ⟨"body:17", "15", "", 15, 21, "body"⟩, ⟨"body:17", "16", "", 16, 8, "body"⟩]
def instr_137_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1969", 87), ("body:2", "ACT-IV-1969", 87), ("body:2", "ACT-XXV-1934", 550), ("body:4", "Industrial Relations Ordinance, 1969", 962), ("body:8", "ACT-IV-1969", 87), ("body:8", "Central Board of Revenue Act, 1924", 962)]
def instr_137_defRefs : List (String × String × Nat) :=
  []
def instr_137 : Instr :=
  { code := "ACT-XIV-1923",
    title := "Cotton Cess Act, 1923",
    year := 1923,
    sections := instr_137_sections,
    defs := instr_137_defs,
    internalRefs := instr_137_internalRefs,
    externalRefs := instr_137_externalRefs,
    defRefs := instr_137_defRefs }
theorem instr_137_missing_sec : internalMissingSectionFaults instr_137 = [] := by decide +kernel
theorem instr_137_omitted_sec : internalOmittedSectionFaults instr_137 = [] := by decide +kernel
theorem instr_137_missing_sub : internalMissingSubFaults instr_137 = [] := by decide +kernel
theorem instr_137_omitted_sub : internalOmittedSubFaults instr_137 = [] := by decide +kernel
theorem instr_137_external : externalFaults statuteIndex statuteIndexTree instr_137 = [("body:4", "Industrial Relations Ordinance, 1969"), ("body:8", "Central Board of Revenue Act, 1924")] := by decide +kernel
theorem instr_137_defrefs : defRefFaults instr_137 = [] := by decide +kernel
theorem instr_137_dup_secs : duplicateSectionKeys instr_137 = [] := by decide +kernel
theorem instr_137_dup_subs : duplicateSubPaths instr_137 = [] := by decide +kernel
theorem instr_137_body_gaps : bodySectionGaps instr_137 = [] := by decide +kernel

-- ACT-XXIII-1918: Cotton Cloth Act, 1918
def instr_138_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Controller", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:cotton cloth", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:standard cloth", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩]
def instr_138_defs : List String :=
  ["Controller", "cotton cloth", "standard cloth"]
def instr_138_internalRefs : List InternalRef :=
  [⟨"body:5", "3", "", 2, 0, "body"⟩, ⟨"body:6", "4", "", 3, 7, "body"⟩, ⟨"body:8", "4", "", 3, 7, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩]
def instr_138_externalRefs : List (String × String × Nat) :=
  []
def instr_138_defRefs : List (String × String × Nat) :=
  []
def instr_138 : Instr :=
  { code := "ACT-XXIII-1918",
    title := "Cotton Cloth Act, 1918",
    year := 1918,
    sections := instr_138_sections,
    defs := instr_138_defs,
    internalRefs := instr_138_internalRefs,
    externalRefs := instr_138_externalRefs,
    defRefs := instr_138_defRefs }
theorem instr_138_missing_sec : internalMissingSectionFaults instr_138 = [] := by decide +kernel
theorem instr_138_omitted_sec : internalOmittedSectionFaults instr_138 = [] := by decide +kernel
theorem instr_138_missing_sub : internalMissingSubFaults instr_138 = [] := by decide +kernel
theorem instr_138_omitted_sub : internalOmittedSubFaults instr_138 = [] := by decide +kernel
theorem instr_138_external : externalFaults statuteIndex statuteIndexTree instr_138 = [] := by decide +kernel
theorem instr_138_defrefs : defRefFaults instr_138 = [] := by decide +kernel
theorem instr_138_dup_secs : duplicateSectionKeys instr_138 = [] := by decide +kernel
theorem instr_138_dup_subs : duplicateSubPaths instr_138 = [] := by decide +kernel
theorem instr_138_body_gaps : bodySectionGaps instr_138 = [] := by decide +kernel

-- ORD-II-1944: Cotton Cloth and Yarn (Contracts) Ordinance, 1944
def instr_139_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_139_defs : List String :=
  []
def instr_139_internalRefs : List InternalRef :=
  []
def instr_139_externalRefs : List (String × String × Nat) :=
  [("body:2", "Cotton Cloth and Yarn (Control) Order, 1943", 962)]
def instr_139_defRefs : List (String × String × Nat) :=
  []
def instr_139 : Instr :=
  { code := "ORD-II-1944",
    title := "Cotton Cloth and Yarn (Contracts) Ordinance, 1944",
    year := 1944,
    sections := instr_139_sections,
    defs := instr_139_defs,
    internalRefs := instr_139_internalRefs,
    externalRefs := instr_139_externalRefs,
    defRefs := instr_139_defRefs }
theorem instr_139_missing_sec : internalMissingSectionFaults instr_139 = [] := by decide +kernel
theorem instr_139_omitted_sec : internalOmittedSectionFaults instr_139 = [] := by decide +kernel
theorem instr_139_missing_sub : internalMissingSubFaults instr_139 = [] := by decide +kernel
theorem instr_139_omitted_sub : internalOmittedSubFaults instr_139 = [] := by decide +kernel
theorem instr_139_external : externalFaults statuteIndex statuteIndexTree instr_139 = [("body:2", "Cotton Cloth and Yarn (Control) Order, 1943")] := by decide +kernel
theorem instr_139_defrefs : defRefFaults instr_139 = [] := by decide +kernel
theorem instr_139_dup_secs : duplicateSectionKeys instr_139 = [] := by decide +kernel
theorem instr_139_dup_subs : duplicateSubPaths instr_139 = [] := by decide +kernel
theorem instr_139_body_gaps : bodySectionGaps instr_139 = [] := by decide +kernel

-- ACT-XII-1925: Cotton Ginning and Pressing Factories Act, 1925
def instr_140_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:bale", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:cotton", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:cotton ginning factory", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:cotton pressing factory", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:cotton waste", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:occupier", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩]⟩,
   ⟨"body", "5A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1A/a", .inForce⟩, ⟨"1A/b", .inForce⟩, ⟨"1A/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .omitted⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩]
def instr_140_defs : List String :=
  ["bale", "cotton", "cotton ginning factory", "cotton pressing factory", "cotton waste", "occupier", "prescribed"]
def instr_140_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "4", 2, 3, "body"⟩, ⟨"body:3", "3", "3", 2, 2, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5A", "5", "4", 4, 4, "body"⟩, ⟨"body:5A", "5", "1", 4, 0, "body"⟩, ⟨"body:5A", "5", "", 4, 6, "body"⟩, ⟨"body:5A", "5A", "2", 5, 1, "body"⟩, ⟨"body:5A", "5A", "2", 5, 1, "body"⟩, ⟨"body:6", "6", "1", 6, 0, "body"⟩, ⟨"body:7", "3", "", 2, 9, "body"⟩, ⟨"body:7", "4", "", 3, 2, "body"⟩, ⟨"body:7", "5", "", 4, 6, "body"⟩, ⟨"body:7", "3", "", 2, 9, "body"⟩, ⟨"body:7", "3", "", 2, 9, "body"⟩, ⟨"body:8", "3", "", 2, 9, "body"⟩, ⟨"body:8", "3", "", 2, 9, "body"⟩, ⟨"body:8", "8", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "3", 9, 9, "body"⟩, ⟨"body:9", "9", "1", 9, 0, "body"⟩, ⟨"body:9", "9", "1A", 9, 4, "body"⟩, ⟨"body:9", "9", "2", 9, 8, "body"⟩, ⟨"body:13", "5", "", 4, 6, "body"⟩, ⟨"body:13", "5A", "", 5, 6, "body"⟩, ⟨"body:13", "7", "", 7, 3, "body"⟩, ⟨"body:13", "8", "", 8, 2, "body"⟩, ⟨"body:13", "9", "", 9, 13, "body"⟩, ⟨"body:13", "9", "", 9, 13, "body"⟩, ⟨"body:14", "4", "", 3, 2, "body"⟩, ⟨"body:14", "4", "", 3, 2, "body"⟩]
def instr_140_externalRefs : List (String × String × Nat) :=
  [("body:2", "Indian Factories Act, 1911", 962), ("body:2", "Cotton Cess (Amendment) Act, 1948", 962), ("body:14", "Evidence Act, 1872", 962)]
def instr_140_defRefs : List (String × String × Nat) :=
  []
def instr_140 : Instr :=
  { code := "ACT-XII-1925",
    title := "Cotton Ginning and Pressing Factories Act, 1925",
    year := 1925,
    sections := instr_140_sections,
    defs := instr_140_defs,
    internalRefs := instr_140_internalRefs,
    externalRefs := instr_140_externalRefs,
    defRefs := instr_140_defRefs }
theorem instr_140_missing_sec : internalMissingSectionFaults instr_140 = [] := by decide +kernel
theorem instr_140_omitted_sec : internalOmittedSectionFaults instr_140 = [] := by decide +kernel
theorem instr_140_missing_sub : internalMissingSubFaults instr_140 = [] := by decide +kernel
theorem instr_140_omitted_sub : internalOmittedSubFaults instr_140 = [] := by decide +kernel
theorem instr_140_external : externalFaults statuteIndex statuteIndexTree instr_140 = [("body:2", "Indian Factories Act, 1911"), ("body:2", "Cotton Cess (Amendment) Act, 1948"), ("body:14", "Evidence Act, 1872")] := by decide +kernel
theorem instr_140_defrefs : defRefFaults instr_140 = [] := by decide +kernel
theorem instr_140_dup_secs : duplicateSectionKeys instr_140 = [] := by decide +kernel
theorem instr_140_dup_subs : duplicateSubPaths instr_140 = [] := by decide +kernel
theorem instr_140_body_gaps : bodySectionGaps instr_140 = [] := by decide +kernel

-- ORD-XXXI-1977: Cotton Ginning Control and Development (Repeal) Ordinance, 1977
def instr_141_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Present Value", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:repealed Act", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩]
def instr_141_defs : List String :=
  ["Present Value", "repealed Act"]
def instr_141_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:5", "3", "", 2, 9, "body"⟩, ⟨"body:6", "7", "", 6, 2, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:8", "3", "", 2, 9, "body"⟩, ⟨"body:11", "5", "", 4, 1, "body"⟩]
def instr_141_externalRefs : List (String × String × Nat) :=
  [("body:2", "Cotton Ginning Control and Development Act, 1976", 962), ("body:3", "ACT-IX-1908", 106), ("body:7", "Industrial Development Bank of Pakistan Ordinance, 1961", 962), ("body:7", "Industrial Development Bank of Pakistan Ordinance, 1961", 962), ("body:7", "Industrial Development Bank of Pakistan Ordinance, 1961", 962), ("body:14", "Cotton Ginning Control and Development Act, 1976", 962)]
def instr_141_defRefs : List (String × String × Nat) :=
  []
def instr_141 : Instr :=
  { code := "ORD-XXXI-1977",
    title := "Cotton Ginning Control and Development (Repeal) Ordinance, 1977",
    year := 1977,
    sections := instr_141_sections,
    defs := instr_141_defs,
    internalRefs := instr_141_internalRefs,
    externalRefs := instr_141_externalRefs,
    defRefs := instr_141_defRefs }
theorem instr_141_missing_sec : internalMissingSectionFaults instr_141 = [] := by decide +kernel
theorem instr_141_omitted_sec : internalOmittedSectionFaults instr_141 = [] := by decide +kernel
theorem instr_141_missing_sub : internalMissingSubFaults instr_141 = [] := by decide +kernel
theorem instr_141_omitted_sub : internalOmittedSubFaults instr_141 = [] := by decide +kernel
theorem instr_141_external : externalFaults statuteIndex statuteIndexTree instr_141 = [("body:2", "Cotton Ginning Control and Development Act, 1976"), ("body:7", "Industrial Development Bank of Pakistan Ordinance, 1961"), ("body:7", "Industrial Development Bank of Pakistan Ordinance, 1961"), ("body:7", "Industrial Development Bank of Pakistan Ordinance, 1961"), ("body:14", "Cotton Ginning Control and Development Act, 1976")] := by decide +kernel
theorem instr_141_defrefs : defRefFaults instr_141 = [] := by decide +kernel
theorem instr_141_dup_secs : duplicateSectionKeys instr_141 = [] := by decide +kernel
theorem instr_141_dup_subs : duplicateSubPaths instr_141 = [] := by decide +kernel
theorem instr_141_body_gaps : bodySectionGaps instr_141 = [] := by decide +kernel

-- ACT-XX-1926: Cotton Industry (Statistics) Act, 1926
def instr_142_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:goods", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:yarn", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:mill", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩]
def instr_142_defs : List String :=
  ["goods", "yarn", "mill", "prescribed"]
def instr_142_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "", 2, 3, "body"⟩, ⟨"body:5", "3", "", 2, 3, "body"⟩, ⟨"body:7", "3", "", 2, 3, "body"⟩, ⟨"body:7", "3", "", 2, 3, "body"⟩]
def instr_142_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-XLV-1860", 399)]
def instr_142_defRefs : List (String × String × Nat) :=
  []
def instr_142 : Instr :=
  { code := "ACT-XX-1926",
    title := "Cotton Industry (Statistics) Act, 1926",
    year := 1926,
    sections := instr_142_sections,
    defs := instr_142_defs,
    internalRefs := instr_142_internalRefs,
    externalRefs := instr_142_externalRefs,
    defRefs := instr_142_defRefs }
theorem instr_142_missing_sec : internalMissingSectionFaults instr_142 = [] := by decide +kernel
theorem instr_142_omitted_sec : internalOmittedSectionFaults instr_142 = [] := by decide +kernel
theorem instr_142_missing_sub : internalMissingSubFaults instr_142 = [] := by decide +kernel
theorem instr_142_omitted_sub : internalOmittedSubFaults instr_142 = [] := by decide +kernel
theorem instr_142_external : externalFaults statuteIndex statuteIndexTree instr_142 = [] := by decide +kernel
theorem instr_142_defrefs : defRefFaults instr_142 = [] := by decide +kernel
theorem instr_142_dup_secs : duplicateSectionKeys instr_142 = [] := by decide +kernel
theorem instr_142_dup_subs : duplicateSubPaths instr_142 = [] := by decide +kernel
theorem instr_142_body_gaps : bodySectionGaps instr_142 = [] := by decide +kernel

-- ORD-LXIV-2002: Cotton Standardization Ordinance, 2002
def instr_143_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:arbitration", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:bale", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Classer", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:cotton", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:contamination", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:cotton standards", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:ginner", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:grade", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Inspector", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:private inspection company", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩]
def instr_143_defs : List String :=
  ["arbitration", "bale", "Board", "Chairman", "Classer", "cotton", "contamination", "cotton standards", "Fund", "ginner", "grade", "Inspector", "Institute", "member", "prescribed", "private inspection company"]
def instr_143_internalRefs : List InternalRef :=
  [⟨"body:2", "5", "", 4, 11, "body"⟩, ⟨"body:2", "16", "", 15, 8, "body"⟩, ⟨"body:2", "3", "", 2, 4, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:16", "15", "", 14, 3, "body"⟩]
def instr_143_externalRefs : List (String × String × Nat) :=
  [("body:2", "Provincial Cotton Control Ordinance, 1966", 962), ("body:10", "ACT-XLV-1860", 399), ("body:17", "ACT-IX-1914", 108)]
def instr_143_defRefs : List (String × String × Nat) :=
  []
def instr_143 : Instr :=
  { code := "ORD-LXIV-2002",
    title := "Cotton Standardization Ordinance, 2002",
    year := 2002,
    sections := instr_143_sections,
    defs := instr_143_defs,
    internalRefs := instr_143_internalRefs,
    externalRefs := instr_143_externalRefs,
    defRefs := instr_143_defRefs }
theorem instr_143_missing_sec : internalMissingSectionFaults instr_143 = [] := by decide +kernel
theorem instr_143_omitted_sec : internalOmittedSectionFaults instr_143 = [] := by decide +kernel
theorem instr_143_missing_sub : internalMissingSubFaults instr_143 = [] := by decide +kernel
theorem instr_143_omitted_sub : internalOmittedSubFaults instr_143 = [] := by decide +kernel
theorem instr_143_external : externalFaults statuteIndex statuteIndexTree instr_143 = [("body:2", "Provincial Cotton Control Ordinance, 1966")] := by decide +kernel
theorem instr_143_defrefs : defRefFaults instr_143 = [] := by decide +kernel
theorem instr_143_dup_secs : duplicateSectionKeys instr_143 = [] := by decide +kernel
theorem instr_143_dup_subs : duplicateSubPaths instr_143 = [] := by decide +kernel
theorem instr_143_body_gaps : bodySectionGaps instr_143 = [] := by decide +kernel

-- ACT-III-1923: Cotton Transport Act, 1923
def instr_144_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:cotton", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:cotton waste", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:licence", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:notified station", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:protected area", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:appropriate Government", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩]
def instr_144_defs : List String :=
  ["cotton", "cotton waste", "licence", "notified station", "prescribed", "protected area", "appropriate Government"]
def instr_144_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:5", "4", "3", 3, 2, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "5", "1", 4, 0, "body"⟩, ⟨"body:7", "3", "", 2, 3, "body"⟩, ⟨"body:8", "3", "", 2, 3, "body"⟩, ⟨"body:8", "7", "", 6, 5, "body"⟩]
def instr_144_externalRefs : List (String × String × Nat) :=
  [("body:2", "Evidence Act, 1872", 962), ("body:4", "ACT-IX-1890", 104), ("body:5", "ACT-IX-1890", 104)]
def instr_144_defRefs : List (String × String × Nat) :=
  []
def instr_144 : Instr :=
  { code := "ACT-III-1923",
    title := "Cotton Transport Act, 1923",
    year := 1923,
    sections := instr_144_sections,
    defs := instr_144_defs,
    internalRefs := instr_144_internalRefs,
    externalRefs := instr_144_externalRefs,
    defRefs := instr_144_defRefs }
theorem instr_144_missing_sec : internalMissingSectionFaults instr_144 = [] := by decide +kernel
theorem instr_144_omitted_sec : internalOmittedSectionFaults instr_144 = [] := by decide +kernel
theorem instr_144_missing_sub : internalMissingSubFaults instr_144 = [] := by decide +kernel
theorem instr_144_omitted_sub : internalOmittedSubFaults instr_144 = [("body:5", "4", "3")] := by decide +kernel
theorem instr_144_external : externalFaults statuteIndex statuteIndexTree instr_144 = [("body:2", "Evidence Act, 1872")] := by decide +kernel
theorem instr_144_defrefs : defRefFaults instr_144 = [] := by decide +kernel
theorem instr_144_dup_secs : duplicateSectionKeys instr_144 = [] := by decide +kernel
theorem instr_144_dup_subs : duplicateSubPaths instr_144 = [] := by decide +kernel
theorem instr_144_body_gaps : bodySectionGaps instr_144 = [] := by decide +kernel

-- ACT-XIII-2015: Countervailing Duties Act, 2015
def instr_145_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Agreement on Subsidies", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Appellate Tribunal", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Application", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:country", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:countervailing measures", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:definitive countervailing duty", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:domestic industry", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"i", .inForce⟩, ⟨"i/ii", .inForce⟩, ⟨"i/iii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"i/i", .inForce⟩, ⟨"i/ii", .inForce⟩, ⟨"i/i", .inForce⟩, ⟨"def:Exporting country", .inForce⟩, ⟨"i/i", .inForce⟩, ⟨"i/ii", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:government", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:injury", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:interested party", .inForce⟩, ⟨"l/i", .inForce⟩, ⟨"l/ii", .inForce⟩, ⟨"l/iii", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:investigated product", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:investigation", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:like product", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:provisional countervailing duty", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:public notice", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:subsidy", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:WTO", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"2/c/iii", .inForce⟩, ⟨"2/c/iv", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"8/d", .inForce⟩, ⟨"8/e", .inForce⟩, ⟨"8/expl", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/prov", .inForce⟩, ⟨"12", .inForce⟩, ⟨"12/prov", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"16/prov", .inForce⟩, ⟨"17", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/prov", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/expl", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"4", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_145_sections_1 : List Section :=
  [⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/prov", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"14/prov", .inForce⟩, ⟨"15", .inForce⟩, ⟨"15/prov", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩]⟩,
   ⟨"sch2", "1", .inForce, []⟩,
   ⟨"sch2", "2", .inForce, []⟩,
   ⟨"sch2", "3", .inForce, []⟩,
   ⟨"sch2", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch3", "1", .inForce, []⟩,
   ⟨"sch3", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch3", "3", .inForce, []⟩]
def instr_145_sections : List Section :=
  instr_145_sections_0 ++ (instr_145_sections_1)
def instr_145_defs : List String :=
  ["Agreement on Subsidies", "Appellate Tribunal", "Application", "Commission", "country", "countervailing measures", "definitive countervailing duty", "domestic industry", "Exporting country", "government", "injury", "interested party", "investigated product", "investigation", "like product", "prescribed", "provisional countervailing duty", "public notice", "Schedule", "subsidy", "WTO"]
def instr_145_internalRefs : List InternalRef :=
  [⟨"body:2", "11", "1", 10, 0, "body"⟩, ⟨"body:2", "14", "15", 13, 18, "body"⟩, ⟨"body:2", "17", "2", 16, 1, "body"⟩, ⟨"body:2", "13", "", 12, 9, "body"⟩, ⟨"body:2", "4", "", 3, 8, "body"⟩, ⟨"body:3", "4", "", 3, 8, "body"⟩, ⟨"body:3", "5", "", 4, 18, "body"⟩, ⟨"body:4", "4", "a/i", 3, 1, "body"⟩, ⟨"body:4", "4", "a/ii", 3, 2, "body"⟩, ⟨"body:4", "4", "a/iii", 3, 4, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩, ⟨"body:5", "5", "3", 4, 10, "body"⟩, ⟨"body:5", "5", "4", 4, 11, "body"⟩, ⟨"body:5", "5", "5", 4, 12, "body"⟩, ⟨"body:5", "5", "2/b", 4, 3, "body"⟩, ⟨"body:5", "5", "2/a", 4, 2, "body"⟩, ⟨"body:5", "5", "2/b", 4, 3, "body"⟩, ⟨"body:5", "5", "2/c", 4, 5, "body"⟩, ⟨"body:5", "5", "2/c", 4, 5, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩, ⟨"body:5", "5", "3", 4, 10, "body"⟩, ⟨"body:5", "5", "4", 4, 11, "body"⟩, ⟨"body:5", "5", "5", 4, 12, "body"⟩, ⟨"body:6", "5", "", 4, 18, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:8", "7", "2/b", 6, 3, "body"⟩, ⟨"body:8", "8", "2", 7, 3, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "2", 7, 3, "body"⟩, ⟨"body:8", "8", "2", 7, 3, "body"⟩, ⟨"body:9", "15", "3", 14, 4, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "3", 8, 7, "body"⟩, ⟨"body:9", "9", "8", 8, 13, "body"⟩, ⟨"body:10", "2", "i", 1, 17, "body"⟩, ⟨"body:10", "14", "", 13, 19, "body"⟩, ⟨"body:10", "14", "13", 13, 16, "body"⟩, ⟨"body:10", "14", "14", 13, 17, "body"⟩, ⟨"body:10", "9", "6", 8, 10, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "2", 9, 1, "body"⟩, ⟨"body:11", "9", "1", 8, 0, "body"⟩, ⟨"body:11", "9", "3", 8, 7, "body"⟩, ⟨"body:11", "5", "", 4, 18, "body"⟩, ⟨"body:11", "6", "", 5, 0, "body"⟩, ⟨"body:11", "4", "", 3, 8, "body"⟩, ⟨"body:11", "11", "", 10, 26, "body"⟩, ⟨"body:11", "15", "1", 14, 0, "body"⟩, ⟨"body:11", "12", "4", 11, 7, "body"⟩, ⟨"body:11", "29", "", 28, 18, "body"⟩, ⟨"body:11", "11", "11", 10, 16, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩, ⟨"body:11", "11", "10", 10, 15, "body"⟩, ⟨"body:11", "11", "14", 10, 21, "body"⟩, ⟨"body:12", "7", "", 6, 6, "body"⟩, ⟨"body:12", "11", "16", 10, 23, "body"⟩, ⟨"body:12", "11", "16", 10, 23, "body"⟩, ⟨"body:12", "42", "", 49, 0, "body"⟩, ⟨"body:12", "11", "16", 10, 23, "body"⟩, ⟨"body:12", "29", "", 28, 18, "body"⟩, ⟨"body:12", "28", "", 27, 7, "body"⟩, ⟨"body:12", "14", "", 13, 19, "body"⟩, ⟨"body:12", "16", "", 15, 7, "body"⟩, ⟨"body:13", "11", "", 10, 26, "body"⟩, ⟨"body:13", "11", "16", 10, 23, "body"⟩, ⟨"body:14", "30", "7", 29, 7, "body"⟩, ⟨"body:14", "19", "", 18, 5, "body"⟩, ⟨"body:14", "20", "", 19, 4, "body"⟩, ⟨"body:14", "21", "", 20, 2, "body"⟩, ⟨"body:14", "23", "", 22, 4, "body"⟩, ⟨"body:14", "14", "9", 13, 12, "body"⟩, ⟨"body:14", "14", "9", 13, 12, "body"⟩, ⟨"body:14", "14", "12", 13, 15, "body"⟩, ⟨"body:15", "11", "", 10, 26, "body"⟩, ⟨"body:15", "11", "12", 10, 18, "body"⟩, ⟨"body:15", "15", "3", 14, 4, "body"⟩, ⟨"body:15", "15", "4", 14, 3, "body"⟩, ⟨"body:15", "15", "5", 14, 6, "body"⟩, ⟨"body:15", "15", "6", 14, 7, "body"⟩, ⟨"body:16", "14", "", 13, 19, "body"⟩, ⟨"body:16", "27", "", 26, 8, "body"⟩, ⟨"body:16", "27", "", 26, 8, "body"⟩, ⟨"body:16", "28", "", 27, 7, "body"⟩, ⟨"body:16", "27", "", 26, 8, "body"⟩, ⟨"body:16", "16", "4", 15, 4, "body"⟩, ⟨"body:17", "13", "1", 12, 0, "body"⟩, ⟨"body:17", "16", "1", 15, 0, "body"⟩, ⟨"body:17", "17", "2", 16, 1, "body"⟩, ⟨"body:17", "17", "3", 16, 2, "body"⟩, ⟨"body:20", "9", "", 8, 20, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:22", "19", "", 18, 5, "body"⟩, ⟨"body:23", "11", "", 10, 26, "body"⟩, ⟨"body:23", "12", "", 11, 15, "body"⟩, ⟨"body:23", "19", "", 18, 5, "body"⟩, ⟨"body:23", "20", "", 19, 4, "body"⟩, ⟨"body:23", "21", "", 20, 2, "body"⟩, ⟨"body:23", "19", "", 18, 5, "body"⟩, ⟨"body:23", "20", "", 19, 4, "body"⟩, ⟨"body:23", "21", "", 20, 2, "body"⟩, ⟨"body:23", "20", "", 19, 4, "body"⟩, ⟨"body:23", "19", "", 18, 5, "body"⟩, ⟨"body:23", "19", "", 18, 5, "body"⟩, ⟨"body:23", "19", "", 18, 5, "body"⟩, ⟨"body:23", "22", "", 21, 6, "body"⟩, ⟨"body:23", "7", "", 6, 6, "body"⟩, ⟨"body:23", "8", "", 7, 8, "body"⟩, ⟨"body:23", "27", "", 26, 8, "body"⟩, ⟨"body:24", "16", "", 15, 7, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:24", "24", "3", 23, 2, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:24", "24", "2", 23, 1, "body"⟩, ⟨"body:25", "29", "", 28, 18, "body"⟩, ⟨"body:25", "25", "3", 24, 8, "body"⟩, ⟨"body:25", "25", "5", 24, 10, "body"⟩, ⟨"body:27", "28", "", 27, 7, "body"⟩, ⟨"body:28", "28", "1", 27, 0, "body"⟩, ⟨"body:29", "33", "", 32, 0, "body"⟩, ⟨"body:29", "29", "2", 28, 1, "body"⟩, ⟨"body:29", "29", "5", 28, 9, "body"⟩, ⟨"body:29", "29", "10", 28, 16, "body"⟩, ⟨"body:29", "29", "8", 28, 14, "body"⟩, ⟨"body:29", "29", "8", 28, 14, "body"⟩, ⟨"body:30", "29", "", 28, 18, "body"⟩, ⟨"body:30", "30", "1", 29, 0, "body"⟩, ⟨"body:32", "11", "", 10, 26, "body"⟩, ⟨"body:32", "13", "", 12, 9, "body"⟩, ⟨"body:32", "15", "", 14, 9, "body"⟩, ⟨"body:32", "22", "", 21, 6, "body"⟩, ⟨"body:32", "32", "2", 31, 1, "body"⟩, ⟨"body:32", "32", "2/a", 31, 2, "body"⟩, ⟨"body:32", "32", "2/a", 31, 2, "body"⟩, ⟨"body:32", "32", "2/b", 31, 3, "body"⟩, ⟨"body:32", "32", "2/c", 31, 4, "body"⟩, ⟨"body:32", "32", "2/d", 31, 5, "body"⟩, ⟨"body:32", "32", "2/e", 31, 6, "body"⟩, ⟨"body:32", "32", "2", 31, 1, "body"⟩, ⟨"body:32", "32", "14", 31, 19, "body"⟩, ⟨"body:35", "35", "1", 34, 0, "body"⟩, ⟨"body:36", "29", "", 28, 18, "body"⟩, ⟨"body:36", "32", "", 31, 26, "body"⟩, ⟨"body:36", "36", "1", 35, 0, "body"⟩, ⟨"body:37", "32", "", 31, 26, "body"⟩, ⟨"body:37", "37", "1", 36, 0, "body"⟩, ⟨"body:38", "38", "2", 37, 1, "body"⟩, ⟨"body:38", "38", "1", 37, 0, "body"⟩, ⟨"sch2:4", "26", "", 25, 9, "body"⟩, ⟨"sch3:2", "26", "", 25, 9, "body"⟩]
def instr_145_externalRefs : List (String × String × Nat) :=
  [("body:11", "ACT-IV-1969", 87), ("body:25", "ACT-IV-1969", 87), ("body:25", "ACT-IV-1969", 87)]
def instr_145_defRefs : List (String × String × Nat) :=
  []
def instr_145 : Instr :=
  { code := "ACT-XIII-2015",
    title := "Countervailing Duties Act, 2015",
    year := 2015,
    sections := instr_145_sections,
    defs := instr_145_defs,
    internalRefs := instr_145_internalRefs,
    externalRefs := instr_145_externalRefs,
    defRefs := instr_145_defRefs }
theorem instr_145_missing_sec : internalMissingSectionFaults instr_145 = [("body:12", "42")] := by decide +kernel
theorem instr_145_omitted_sec : internalOmittedSectionFaults instr_145 = [] := by decide +kernel
theorem instr_145_missing_sub : internalMissingSubFaults instr_145 = [] := by decide +kernel
theorem instr_145_omitted_sub : internalOmittedSubFaults instr_145 = [] := by decide +kernel
theorem instr_145_external : externalFaults statuteIndex statuteIndexTree instr_145 = [] := by decide +kernel
theorem instr_145_defrefs : defRefFaults instr_145 = [] := by decide +kernel
theorem instr_145_dup_secs : duplicateSectionKeys instr_145 = [] := by decide +kernel
def instr_145_dup_subs_expected_0 : List (String × String) := [("body:2", "i/ii"), ("body:2", "i/i"), ("body:2", "i/i"), ("body:2", "i/ii"), ("body:15", "4")]
theorem instr_145_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_145_sections_0, [], [], [], []⟩ = instr_145_dup_subs_expected_0 := by decide +kernel
def instr_145_dup_subs_expected_1 : List (String × String) := []
theorem instr_145_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_145_sections_1, [], [], [], []⟩ = instr_145_dup_subs_expected_1 := by decide +kernel
theorem instr_145_dup_subs : duplicateSubPaths instr_145 = instr_145_dup_subs_expected_0 ++ (instr_145_dup_subs_expected_1) := ((splitDupSub instr_145_sections_0 (instr_145_sections_1)).trans (appEq instr_145_dup_subs_0 instr_145_dup_subs_1))
theorem instr_145_body_gaps : bodySectionGaps instr_145 = [] := by decide +kernel

-- ACT-VII-1870: Court-Fees Act, 1870
def instr_146_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "1A", .inForce, [⟨"def:the Appropriate Government", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"e", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"cc", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .omitted, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "19A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "19B", .inForce, []⟩,
   ⟨"body", "19C", .inForce, []⟩,
   ⟨"body", "19D", .inForce, []⟩,
   ⟨"body", "19E", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "19F", .inForce, []⟩,
   ⟨"body", "19G", .inForce, []⟩,
   ⟨"body", "19H", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "19I", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19J", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19K", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .omitted, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .omitted, []⟩,
   ⟨"body", "32", .omitted, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "35A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .omitted, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "9", .inForce, []⟩,
   ⟨"sch1", "10", .inForce, []⟩,
   ⟨"sch1", "11", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "12A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "13", .inForce, []⟩,
   ⟨"sch1", "13A", .inForce, []⟩,
   ⟨"sch1", "14", .omitted, []⟩,
   ⟨"sch1", "15", .inForce, []⟩,
   ⟨"sch2", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch2", "1A", .inForce, []⟩,
   ⟨"sch2", "2", .inForce, []⟩,
   ⟨"sch2", "3", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"sch2", "4", .inForce, []⟩,
   ⟨"sch2", "5", .inForce, []⟩,
   ⟨"sch2", "6", .inForce, []⟩,
   ⟨"sch2", "7", .inForce, []⟩,
   ⟨"sch2", "8", .omitted, []⟩,
   ⟨"sch2", "9", .omitted, []⟩,
   ⟨"sch2", "10", .inForce, [⟨"a", .inForce⟩]⟩,
   ⟨"sch2", "10", .inForce, [⟨"c", .inForce⟩, ⟨"a", .inForce⟩]⟩,
   ⟨"sch2", "11", .inForce, [⟨"aa", .inForce⟩]⟩,
   ⟨"sch2", "12", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"sch2", "15", .omitted, []⟩,
   ⟨"sch2", "16", .omitted, []⟩,
   ⟨"sch2", "17", .inForce, []⟩,
   ⟨"sch2", "18", .inForce, []⟩,
   ⟨"sch2", "19", .inForce, []⟩,
   ⟨"sch2", "20", .inForce, []⟩,
   ⟨"sch2", "21", .inForce, []⟩,
   ⟨"sch3", "2", .inForce, []⟩,
   ⟨"sch3", "3", .inForce, []⟩]
def instr_146_defs : List String :=
  ["the Appropriate Government"]
def instr_146_internalRefs : List InternalRef :=
  [⟨"body:9", "7", "", 7, 24, "body"⟩, ⟨"body:11", "11", "1", 11, 0, "body"⟩, ⟨"body:12", "10", "", 10, 0, "body"⟩, ⟨"body:15", "15", "b", 15, 0, "body"⟩, ⟨"body:15", "15", "d", 15, 0, "body"⟩, ⟨"body:19H", "19E", "", 24, 1, "body"⟩, ⟨"body:19H", "19H", "5", 27, 5, "body"⟩, ⟨"body:19H", "19H", "3", 27, 2, "body"⟩, ⟨"body:19I", "19H", "4", 27, 3, "body"⟩, ⟨"body:19J", "19H", "6", 27, 6, "body"⟩, ⟨"body:19J", "19G", "", 26, 0, "body"⟩, ⟨"body:19J", "19E", "", 24, 1, "body"⟩, ⟨"body:19J", "19E", "", 24, 1, "body"⟩, ⟨"body:19K", "6", "", 6, 0, "body"⟩, ⟨"body:19K", "28", "", 39, 0, "body"⟩, ⟨"body:25", "3", "", 3, 0, "body"⟩, ⟨"body:27", "3", "", 3, 0, "body"⟩, ⟨"body:33", "4", "", 4, 0, "body"⟩, ⟨"body:33", "6", "", 6, 0, "body"⟩, ⟨"body:35A", "35A", "1", 47, 0, "body"⟩]
def instr_146_externalRefs : List (String × String × Nat) :=
  [("body:13", "ACT-V-1908", 165), ("body:17", "ACT-V-1908", 165), ("body:18", "ACT-V-1898", 164), ("body:19", "ACT-XLV-1860", 399), ("body:19", "ACT-XV-1872", 411), ("body:19", "ACT-XV-1872", 411), ("body:19H", "ACT-XXXIX-1925", 630), ("body:35A", "Court-fees (Amendment) Ordinance, 1962", 962), ("sch1:2", "Relief Act, 1877", 962), ("sch1:8", "ACT-II-1899", 26), ("sch1:11", "ACT-XXXIX-1925", 630), ("sch1:12", "ACT-XXXIX-1925", 630), ("sch1:12A", "ACT-XXXIX-1925", 630), ("sch1:13", "Punjab Tenancy Act, 1887", 962), ("sch2:1", "ACT-V-1898", 164), ("sch2:4", "Mukhtiarkars Courts Act, 1906", 962), ("sch2:6", "ACT-V-1898", 164), ("sch2:6", "ACT-V-1908", 165), ("sch2:11", "ACT-IV-1969", 87), ("sch2:11", "ACT-I-1944", 9), ("sch2:18", "ACT-V-1908", 165), ("sch2:19", "ACT-V-1908", 165), ("sch2:20", "ACT-IV-1869", 74), ("sch2:21", "Parsi Marriage and Divorce Act, 1865", 962)]
def instr_146_defRefs : List (String × String × Nat) :=
  []
def instr_146 : Instr :=
  { code := "ACT-VII-1870",
    title := "Court-Fees Act, 1870",
    year := 1870,
    sections := instr_146_sections,
    defs := instr_146_defs,
    internalRefs := instr_146_internalRefs,
    externalRefs := instr_146_externalRefs,
    defRefs := instr_146_defRefs }
theorem instr_146_missing_sec : internalMissingSectionFaults instr_146 = [] := by decide +kernel
theorem instr_146_omitted_sec : internalOmittedSectionFaults instr_146 = [] := by decide +kernel
theorem instr_146_missing_sub : internalMissingSubFaults instr_146 = [("body:15", "15", "b"), ("body:15", "15", "d")] := by decide +kernel
theorem instr_146_omitted_sub : internalOmittedSubFaults instr_146 = [] := by decide +kernel
theorem instr_146_external : externalFaults statuteIndex statuteIndexTree instr_146 = [("body:35A", "Court-fees (Amendment) Ordinance, 1962"), ("sch1:2", "Relief Act, 1877"), ("sch1:13", "Punjab Tenancy Act, 1887"), ("sch2:4", "Mukhtiarkars Courts Act, 1906"), ("sch2:21", "Parsi Marriage and Divorce Act, 1865")] := by decide +kernel
theorem instr_146_defrefs : defRefFaults instr_146 = [] := by decide +kernel
theorem instr_146_dup_secs : duplicateSectionKeys instr_146 = ["sch2:10"] := by decide +kernel
theorem instr_146_dup_subs : duplicateSubPaths instr_146 = [("body:7", "a"), ("body:7", "b"), ("body:7", "c"), ("body:7", "d"), ("body:7", "e"), ("body:7", "a"), ("body:7", "b"), ("body:7", "c"), ("body:7", "d"), ("body:7", "a"), ("body:7", "b"), ("body:7", "c"), ("body:7", "d"), ("body:7", "e"), ("body:7", "f")] := by decide +kernel
theorem instr_146_body_gaps : bodySectionGaps instr_146 = [] := by decide +kernel

-- ACT-XLVI-2021: COVID-19 (Prevention of Hoarding), 2021
def instr_147_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:dealer", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"def:hoarding", .inForce⟩, ⟨"def:maximum quantity", .inForce⟩, ⟨"def:officer", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"def:scheduled article", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩]
def instr_147_defs : List String :=
  ["dealer", "Government", "hoarding", "maximum quantity", "officer", "prescribed", "scheduled article"]
def instr_147_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "4", "", 3, 2, "body"⟩, ⟨"body:7", "3", "", 2, 2, "body"⟩, ⟨"body:7", "3", "", 2, 2, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:13", "13", "2", 12, 1, "body"⟩, ⟨"body:13", "13", "4", 12, 3, "body"⟩, ⟨"body:14", "11", "", 10, 2, "body"⟩]
def instr_147_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-V-1898", 164), ("body:6", "ACT-V-1898", 164), ("body:8", "ACT-V-1898", 164), ("body:10", "ACT-V-1898", 164), ("body:10", "ACT-V-1898", 164)]
def instr_147_defRefs : List (String × String × Nat) :=
  []
def instr_147 : Instr :=
  { code := "ACT-XLVI-2021",
    title := "COVID-19 (Prevention of Hoarding), 2021",
    year := 2021,
    sections := instr_147_sections,
    defs := instr_147_defs,
    internalRefs := instr_147_internalRefs,
    externalRefs := instr_147_externalRefs,
    defRefs := instr_147_defRefs }
theorem instr_147_missing_sec : internalMissingSectionFaults instr_147 = [] := by decide +kernel
theorem instr_147_omitted_sec : internalOmittedSectionFaults instr_147 = [] := by decide +kernel
theorem instr_147_missing_sub : internalMissingSubFaults instr_147 = [] := by decide +kernel
theorem instr_147_omitted_sub : internalOmittedSubFaults instr_147 = [] := by decide +kernel
theorem instr_147_external : externalFaults statuteIndex statuteIndexTree instr_147 = [] := by decide +kernel
theorem instr_147_defrefs : defRefFaults instr_147 = [] := by decide +kernel
theorem instr_147_dup_secs : duplicateSectionKeys instr_147 = [] := by decide +kernel
theorem instr_147_dup_subs : duplicateSubPaths instr_147 = [] := by decide +kernel
theorem instr_147_body_gaps : bodySectionGaps instr_147 = [] := by decide +kernel

-- ACT-XI-2015: Credit Bureaus Act, 2015
def instr_148_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:adverse action", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:banking", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:banking company", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:banking policy", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:companies Ordinance", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:company", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:court", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:credit bureau", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:credit information", .inForce⟩, ⟨"1/i/i", .inForce⟩, ⟨"1/i/ii", .inForce⟩, ⟨"1/i/iii", .inForce⟩, ⟨"1/i/iv", .inForce⟩, ⟨"1/i/v", .inForce⟩, ⟨"1/i/vi", .inForce⟩, ⟨"def:credit information furnisher", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:credit information report", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:credit institution", .inForce⟩, ⟨"1/l/i", .inForce⟩, ⟨"1/l/ii", .inForce⟩, ⟨"1/l/iii", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/iv", .inForce⟩, ⟨"1/c/v", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:credit scoring", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:debtor", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:default", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:licence", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:user", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩]
def instr_148_defs : List String :=
  ["adverse action", "banking", "banking company", "banking policy", "companies Ordinance", "company", "court", "credit bureau", "credit information", "credit information furnisher", "credit information report", "credit institution", "credit scoring", "debtor", "default", "licence", "person", "prescribed", "regulations", "rules", "Schedule", "user"]
def instr_148_internalRefs : List InternalRef :=
  [⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:16", "16", "2", 15, 2, "body"⟩, ⟨"body:16", "16", "5", 15, 8, "body"⟩, ⟨"body:16", "16", "3", 15, 4, "body"⟩, ⟨"body:17", "24", "3", 23, 4, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:23", "23", "1", 22, 0, "body"⟩, ⟨"body:24", "24", "2", 23, 3, "body"⟩, ⟨"body:25", "25", "1", 24, 0, "body"⟩]
def instr_148_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Ordinance, 1984", 962), ("body:2", "ORD-XLVI-2001", 832), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "ACT-XXXIII-1956", 617), ("body:2", "ORD-LVII-1962", 726), ("body:3", "Companies Ordinance, 1984", 962), ("body:3", "ORD-LVII-1962", 726), ("body:13", "ORD-X-1961", 775)]
def instr_148_defRefs : List (String × String × Nat) :=
  []
def instr_148 : Instr :=
  { code := "ACT-XI-2015",
    title := "Credit Bureaus Act, 2015",
    year := 2015,
    sections := instr_148_sections,
    defs := instr_148_defs,
    internalRefs := instr_148_internalRefs,
    externalRefs := instr_148_externalRefs,
    defRefs := instr_148_defRefs }
theorem instr_148_missing_sec : internalMissingSectionFaults instr_148 = [] := by decide +kernel
theorem instr_148_omitted_sec : internalOmittedSectionFaults instr_148 = [] := by decide +kernel
theorem instr_148_missing_sub : internalMissingSubFaults instr_148 = [] := by decide +kernel
theorem instr_148_omitted_sub : internalOmittedSubFaults instr_148 = [] := by decide +kernel
theorem instr_148_external : externalFaults statuteIndex statuteIndexTree instr_148 = [("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:3", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_148_defrefs : defRefFaults instr_148 = [] := by decide +kernel
theorem instr_148_dup_secs : duplicateSectionKeys instr_148 = [] := by decide +kernel
theorem instr_148_dup_subs : duplicateSubPaths instr_148 = [("body:2", "1/a"), ("body:2", "1/b"), ("body:2", "1/c")] := by decide +kernel
theorem instr_148_body_gaps : bodySectionGaps instr_148 = [] := by decide +kernel

-- ACT-XVII-1976: Criminal Law Amendment (Special Court) Act, 1976
def instr_149_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Special Court", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/cc", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .omitted, []⟩]
def instr_149_defs : List String :=
  ["Code", "Special Court"]
def instr_149_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 6, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "5", "", 4, 5, "body"⟩, ⟨"body:6", "6", "1/cc", 5, 5, "body"⟩, ⟨"body:6", "6", "1/d", 5, 6, "body"⟩, ⟨"body:12", "12", "3", 11, 2, "body"⟩]
def instr_149_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:3", "ACT-XLV-1860", 399), ("body:3", "ACT-XLV-1860", 399), ("body:3", "ACT-XLV-1860", 399), ("body:3", "ACT-XLV-1860", 399), ("body:3", "ACT-XLV-1860", 399), ("body:3", "ACT-LXVIII-1973", 148), ("body:10", "Suppression of Terrorist Activities (Special Court) Ordinance, 1974", 962), ("body:10", "Suppression of Terrorist Activities (Special Courts) Act, 1975", 962), ("body:10", "Political Parties Act, 1962", 962), ("body:10", "Evidence Act, 1872", 962), ("body:13", "Evidence Act, 1872", 962)]
def instr_149_defRefs : List (String × String × Nat) :=
  []
def instr_149 : Instr :=
  { code := "ACT-XVII-1976",
    title := "Criminal Law Amendment (Special Court) Act, 1976",
    year := 1976,
    sections := instr_149_sections,
    defs := instr_149_defs,
    internalRefs := instr_149_internalRefs,
    externalRefs := instr_149_externalRefs,
    defRefs := instr_149_defRefs }
theorem instr_149_missing_sec : internalMissingSectionFaults instr_149 = [] := by decide +kernel
theorem instr_149_omitted_sec : internalOmittedSectionFaults instr_149 = [] := by decide +kernel
theorem instr_149_missing_sub : internalMissingSubFaults instr_149 = [] := by decide +kernel
theorem instr_149_omitted_sub : internalOmittedSubFaults instr_149 = [] := by decide +kernel
theorem instr_149_external : externalFaults statuteIndex statuteIndexTree instr_149 = [("body:10", "Suppression of Terrorist Activities (Special Court) Ordinance, 1974"), ("body:10", "Suppression of Terrorist Activities (Special Courts) Act, 1975"), ("body:10", "Political Parties Act, 1962"), ("body:10", "Evidence Act, 1872"), ("body:13", "Evidence Act, 1872")] := by decide +kernel
theorem instr_149_defrefs : defRefFaults instr_149 = [] := by decide +kernel
theorem instr_149_dup_secs : duplicateSectionKeys instr_149 = [] := by decide +kernel
theorem instr_149_dup_subs : duplicateSubPaths instr_149 = [] := by decide +kernel
theorem instr_149_body_gaps : bodySectionGaps instr_149 = [] := by decide +kernel

-- ACT-XIV-1908: Criminal Law Amendment Act, 1908
def instr_150_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"def:association", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:unlawful association", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17A", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "17C", .inForce, []⟩,
   ⟨"body", "17D", .inForce, []⟩,
   ⟨"body", "17E", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "17F", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩]
def instr_150_defs : List String :=
  ["association", "unlawful association"]
def instr_150_internalRefs : List InternalRef :=
  [⟨"body:16", "16", "2", 2, 1, "body"⟩, ⟨"body:16", "16", "2", 2, 1, "body"⟩, ⟨"body:17", "17", "1", 3, 0, "body"⟩, ⟨"body:17A", "17A", "2", 4, 2, "body"⟩, ⟨"body:17A", "17A", "1", 4, 0, "body"⟩, ⟨"body:17B", "17B", "3", 5, 2, "body"⟩, ⟨"body:17B", "17B", "3", 5, 2, "body"⟩, ⟨"body:17B", "17B", "6", 5, 5, "body"⟩, ⟨"body:17D", "17A", "1", 4, 0, "body"⟩, ⟨"body:17E", "17E", "1", 8, 0, "body"⟩, ⟨"body:17E", "17E", "1", 8, 0, "body"⟩, ⟨"body:17E", "17E", "3", 8, 3, "body"⟩, ⟨"body:17E", "17E", "5", 8, 5, "body"⟩, ⟨"body:17E", "17E", "1", 8, 0, "body"⟩, ⟨"body:17E", "17E", "5", 8, 5, "body"⟩, ⟨"body:17E", "17E", "6", 8, 6, "body"⟩, ⟨"body:17F", "17B", "", 5, 8, "body"⟩, ⟨"body:17F", "17E", "", 8, 12, "body"⟩]
def instr_150_externalRefs : List (String × String × Nat) :=
  [("body:1", "Repealing Act, 1922", 962), ("body:17", "ACT-V-1898", 164), ("body:17B", "ACT-V-1898", 164), ("body:17B", "ACT-V-1908", 165), ("body:17E", "ACT-V-1908", 165), ("body:17E", "Code of Criminal Procedure, 1898", 962)]
def instr_150_defRefs : List (String × String × Nat) :=
  []
def instr_150 : Instr :=
  { code := "ACT-XIV-1908",
    title := "Criminal Law Amendment Act, 1908",
    year := 1908,
    sections := instr_150_sections,
    defs := instr_150_defs,
    internalRefs := instr_150_internalRefs,
    externalRefs := instr_150_externalRefs,
    defRefs := instr_150_defRefs }
theorem instr_150_missing_sec : internalMissingSectionFaults instr_150 = [] := by decide +kernel
theorem instr_150_omitted_sec : internalOmittedSectionFaults instr_150 = [] := by decide +kernel
theorem instr_150_missing_sub : internalMissingSubFaults instr_150 = [] := by decide +kernel
theorem instr_150_omitted_sub : internalOmittedSubFaults instr_150 = [] := by decide +kernel
theorem instr_150_external : externalFaults statuteIndex statuteIndexTree instr_150 = [("body:1", "Repealing Act, 1922"), ("body:17E", "Code of Criminal Procedure, 1898")] := by decide +kernel
theorem instr_150_defrefs : defRefFaults instr_150 = [] := by decide +kernel
theorem instr_150_dup_secs : duplicateSectionKeys instr_150 = [] := by decide +kernel
theorem instr_150_dup_subs : duplicateSubPaths instr_150 = [] := by decide +kernel
theorem instr_150_body_gaps : bodySectionGaps instr_150 = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := by decide +kernel

end PkLaw.Gen
