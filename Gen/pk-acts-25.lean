-- shard-weight: 77205 heavy=false
-- Generated shard pk-acts-25 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-LXXV-1976, ORD-CXXVI-2002, ACT-VII-1977, ORD-XIV-1959, ACT-XV-1920, ORD-I-1980, ACT-III-1973, ACT-III-2021, ACT-XLVIII-2023, ORD-XX-1981, ACT-VI-1996, ACT-XXVII-1976, ACT-XVII-1996, ACT-L-1950, ORD-I-1968, ACT-XXVI-1976, ACT-XIV-2012, ACT-III-1996, ACT-XXXI-1958, ACT-III-1936, ACT-IV-1893, ACT-IX-1932, ACT-XX-1974, ORD-LXI-2000, ACT-XXXI-1973, ACT-IV-1936, ACT-IV-2007-3, ACT-XIX-2024, ACT-XXIII-1871, ACT-XXX-1934, ORD-XXV-1961, ACT-XI-1967, ACT-XXV-2023, ACT-L-2016, ACT-XII-1919, ACT-XXII-1922, ACT-V-1861, ACT-III-1888, PO-22-2002, ORD-XIV-1981, ORD-IX-1962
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

-- ACT-LXXV-1976: Pakistan Plant Quarantine Act, 1976
def instr_654_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Convention", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:crop", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:import", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:infection", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:pest", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:plant", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "11", .omitted, []⟩]
def instr_654_defs : List String :=
  ["Convention", "crop", "import", "infection", "pest", "plant"]
def instr_654_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "", 2, 7, "body"⟩]
def instr_654_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-IV-1969", 87), ("body:6", "ACT-IV-1969", 87)]
def instr_654_defRefs : List (String × String × Nat) :=
  []
def instr_654 : Instr :=
  { code := "ACT-LXXV-1976",
    title := "Pakistan Plant Quarantine Act, 1976",
    year := 1976,
    sections := instr_654_sections,
    defs := instr_654_defs,
    internalRefs := instr_654_internalRefs,
    externalRefs := instr_654_externalRefs,
    defRefs := instr_654_defRefs }
theorem instr_654_missing_sec : internalMissingSectionFaults instr_654 = [] := by decide +kernel
theorem instr_654_omitted_sec : internalOmittedSectionFaults instr_654 = [] := by decide +kernel
theorem instr_654_missing_sub : internalMissingSubFaults instr_654 = [] := by decide +kernel
theorem instr_654_omitted_sub : internalOmittedSubFaults instr_654 = [] := by decide +kernel
theorem instr_654_external : externalFaults statuteIndex statuteIndexTree instr_654 = [] := by decide +kernel
theorem instr_654_defrefs : defRefFaults instr_654 = [] := by decide +kernel
theorem instr_654_dup_secs : duplicateSectionKeys instr_654 = [] := by decide +kernel
theorem instr_654_dup_subs : duplicateSubPaths instr_654 = [] := by decide +kernel
theorem instr_654_body_gaps : bodySectionGaps instr_654 = [] := by decide +kernel

-- ORD-CXXVI-2002: Pakistan Postal Services Management Board Ordinance, 2002
def instr_655_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Auditor General", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Director General", .inForce⟩, ⟨"1/e", .omitted⟩, ⟨"1/f", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:Pakistan Post Office Department", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:Secretary", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:SOE Act", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩]⟩,
   ⟨"body", "3A", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .omitted, []⟩,
   ⟨"body", "7", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "8", .omitted, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩]
def instr_655_defs : List String :=
  ["Auditor General", "Board", "Chairman", "Director General", "Fund", "member", "Pakistan Post Office Department", "Secretary", "SOE Act"]
def instr_655_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 10, "body"⟩, ⟨"body:11", "11", "1", 11, 0, "body"⟩, ⟨"body:20", "19", "", 20, 5, "body"⟩, ⟨"body:22", "22", "2", 23, 1, "body"⟩]
def instr_655_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-VI-1898", 194), ("body:2", "ACT-VII-2023", 236), ("body:11", "ACT-LXXI-1973", 151), ("body:11", "ACT-V-2019-2", 186), ("body:21", "ACT-VI-1898", 194), ("body:28", "ACT-VII-2023", 236), ("body:29", "ACT-VI-1898", 194), ("body:29", "ACT-V-1873", 162), ("body:29", "Post Office Cash Certificates Act, 1917", 962), ("body:29", "ORD-XLII-1944", 814), ("body:29", "ACT-XVII-1933", 448)]
def instr_655_defRefs : List (String × String × Nat) :=
  []
def instr_655 : Instr :=
  { code := "ORD-CXXVI-2002",
    title := "Pakistan Postal Services Management Board Ordinance, 2002",
    year := 2002,
    sections := instr_655_sections,
    defs := instr_655_defs,
    internalRefs := instr_655_internalRefs,
    externalRefs := instr_655_externalRefs,
    defRefs := instr_655_defRefs }
theorem instr_655_missing_sec : internalMissingSectionFaults instr_655 = [] := by decide +kernel
theorem instr_655_omitted_sec : internalOmittedSectionFaults instr_655 = [] := by decide +kernel
theorem instr_655_missing_sub : internalMissingSubFaults instr_655 = [] := by decide +kernel
theorem instr_655_omitted_sub : internalOmittedSubFaults instr_655 = [] := by decide +kernel
theorem instr_655_external : externalFaults statuteIndex statuteIndexTree instr_655 = [("body:29", "Post Office Cash Certificates Act, 1917")] := by decide +kernel
theorem instr_655_defrefs : defRefFaults instr_655 = [] := by decide +kernel
theorem instr_655_dup_secs : duplicateSectionKeys instr_655 = [] := by decide +kernel
theorem instr_655_dup_subs : duplicateSubPaths instr_655 = [("body:3", "1")] := by decide +kernel
theorem instr_655_body_gaps : bodySectionGaps instr_655 = [] := by decide +kernel

-- ACT-VII-1977: Pakistan Railways Police Act, 1977
def instr_656_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Chief Executive", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:competent authority", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Inspector-General", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:offence", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:officer", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Officer-in-Charge of Railway Police Station", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Provincial Police", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Railway", .inForce⟩, ⟨"j/i", .inForce⟩, ⟨"j/ii", .inForce⟩, ⟨"ja", .inForce⟩, ⟨"def:railway employee", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "20", .omitted, []⟩]
def instr_656_defs : List String :=
  ["Chief Executive", "Code", "competent authority", "Inspector-General", "member", "offence", "officer", "Officer-in-Charge of Railway Police Station", "Provincial Police", "Railway", "railway employee", "regulations", "rules"]
def instr_656_internalRefs : List InternalRef :=
  [⟨"body:5", "5", "1/a", 4, 1, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "4", 7, 3, "body"⟩, ⟨"body:9", "9", "5", 8, 8, "body"⟩, ⟨"body:11", "11", "3", 10, 2, "body"⟩, ⟨"body:11", "11", "3", 10, 2, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:15", "17", "", 16, 5, "body"⟩, ⟨"body:19", "5", "1/a", 4, 1, "body"⟩]
def instr_656_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:2", "ACT-V-1861", 161), ("body:2", "ACT-IX-1890", 104), ("body:2", "ORD-XCII-2002", 779), ("body:3", "ACT-V-1861", 161), ("body:6", "Industrial Relations Ordinance, 1969", 962), ("body:9", "ACT-V-1861", 161), ("body:9", "ACT-V-1861", 161), ("body:9", "ACT-IX-1890", 104), ("body:13", "ACT-XLV-1860", 399)]
def instr_656_defRefs : List (String × String × Nat) :=
  []
def instr_656 : Instr :=
  { code := "ACT-VII-1977",
    title := "Pakistan Railways Police Act, 1977",
    year := 1977,
    sections := instr_656_sections,
    defs := instr_656_defs,
    internalRefs := instr_656_internalRefs,
    externalRefs := instr_656_externalRefs,
    defRefs := instr_656_defRefs }
theorem instr_656_missing_sec : internalMissingSectionFaults instr_656 = [] := by decide +kernel
theorem instr_656_omitted_sec : internalOmittedSectionFaults instr_656 = [] := by decide +kernel
theorem instr_656_missing_sub : internalMissingSubFaults instr_656 = [] := by decide +kernel
theorem instr_656_omitted_sub : internalOmittedSubFaults instr_656 = [] := by decide +kernel
theorem instr_656_external : externalFaults statuteIndex statuteIndexTree instr_656 = [("body:6", "Industrial Relations Ordinance, 1969")] := by decide +kernel
theorem instr_656_defrefs : defRefFaults instr_656 = [] := by decide +kernel
theorem instr_656_dup_secs : duplicateSectionKeys instr_656 = [] := by decide +kernel
theorem instr_656_dup_subs : duplicateSubPaths instr_656 = [] := by decide +kernel
theorem instr_656_body_gaps : bodySectionGaps instr_656 = [] := by decide +kernel

-- ORD-XIV-1959: Pakistan Rangers Ordinance, 1959
def instr_657_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:active duty", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Commandant", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Deputy Director-General", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Director-General", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Force", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:member of the Force", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:operational control", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"g/ii", .inForce⟩, ⟨"g/iii", .inForce⟩, ⟨"g/iv", .inForce⟩, ⟨"g/v", .inForce⟩, ⟨"g/vi", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"n/i", .inForce⟩, ⟨"n/ii", .inForce⟩, ⟨"n/iii", .inForce⟩, ⟨"n/iv", .inForce⟩, ⟨"n/v", .inForce⟩, ⟨"n/vi", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"1B/prov", .inForce⟩, ⟨"1C", .inForce⟩, ⟨"1C/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "20A", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩]
def instr_657_defs : List String :=
  ["active duty", "Commandant", "Deputy Director-General", "Director-General", "Force", "member of the Force", "operational control", "prescribed"]
def instr_657_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "3", 4, 2, "body"⟩, ⟨"body:2", "4", "2", 4, 1, "body"⟩, ⟨"body:2", "4", "1", 4, 0, "body"⟩, ⟨"body:5", "4", "1", 4, 0, "body"⟩, ⟨"body:5", "4", "2", 4, 1, "body"⟩, ⟨"body:13", "13", "a", 13, 0, "body"⟩, ⟨"body:13", "13", "b", 13, 1, "body"⟩, ⟨"body:13", "13", "c", 13, 2, "body"⟩, ⟨"body:13", "13", "d", 13, 3, "body"⟩, ⟨"body:13", "13", "e", 13, 4, "body"⟩, ⟨"body:13", "13", "f", 13, 5, "body"⟩, ⟨"body:13", "13", "g", 13, 6, "body"⟩, ⟨"body:15", "5", "", 5, 2, "body"⟩, ⟨"body:15", "15", "1/c", 15, 3, "body"⟩, ⟨"body:15", "15", "1/d", 15, 4, "body"⟩, ⟨"body:15", "15", "1", 15, 0, "body"⟩, ⟨"body:15", "15", "1", 15, 0, "body"⟩, ⟨"body:15B", "4", "", 4, 4, "body"⟩, ⟨"body:15B", "5", "", 5, 2, "body"⟩, ⟨"body:18", "20", "", 22, 6, "body"⟩, ⟨"body:19", "13", "", 13, 13, "body"⟩, ⟨"body:19", "14", "", 14, 20, "body"⟩, ⟨"body:19", "20", "", 22, 6, "body"⟩]
def instr_657_externalRefs : List (String × String × Nat) :=
  [("body:2", "West Pakistan Rangers (Reconstitution) Order, 1971", 962), ("body:2", "West Pakistan Rangers Ordinance, 1959", 962), ("body:2", "ACT-LXXI-1973", 151), ("body:2", "West Pakistan Border Police Force Act, 1958", 962), ("body:2", "ACT-XLV-1860", 399), ("body:11", "ACT-V-1861", 161), ("body:11", "Evidence Act, 1872", 962), ("body:20", "ACT-V-1898", 164), ("body:22", "West Pakistan Border Police Act, 1959", 962), ("body:22", "Sind Rangers Force Act, 1943", 962)]
def instr_657_defRefs : List (String × String × Nat) :=
  []
def instr_657 : Instr :=
  { code := "ORD-XIV-1959",
    title := "Pakistan Rangers Ordinance, 1959",
    year := 1959,
    sections := instr_657_sections,
    defs := instr_657_defs,
    internalRefs := instr_657_internalRefs,
    externalRefs := instr_657_externalRefs,
    defRefs := instr_657_defRefs }
theorem instr_657_missing_sec : internalMissingSectionFaults instr_657 = [] := by decide +kernel
theorem instr_657_omitted_sec : internalOmittedSectionFaults instr_657 = [] := by decide +kernel
theorem instr_657_missing_sub : internalMissingSubFaults instr_657 = [] := by decide +kernel
theorem instr_657_omitted_sub : internalOmittedSubFaults instr_657 = [("body:2", "4", "2"), ("body:5", "4", "2")] := by decide +kernel
theorem instr_657_external : externalFaults statuteIndex statuteIndexTree instr_657 = [("body:2", "West Pakistan Rangers (Reconstitution) Order, 1971"), ("body:2", "West Pakistan Rangers Ordinance, 1959"), ("body:2", "West Pakistan Border Police Force Act, 1958"), ("body:11", "Evidence Act, 1872"), ("body:22", "West Pakistan Border Police Act, 1959"), ("body:22", "Sind Rangers Force Act, 1943")] := by decide +kernel
theorem instr_657_defrefs : defRefFaults instr_657 = [] := by decide +kernel
theorem instr_657_dup_secs : duplicateSectionKeys instr_657 = ["body:2"] := by decide +kernel
theorem instr_657_dup_subs : duplicateSubPaths instr_657 = [] := by decide +kernel
theorem instr_657_body_gaps : bodySectionGaps instr_657 = [] := by decide +kernel

-- ACT-XV-1920: Pakistan Red Crescent Society Act
def instr_658_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"1C", .inForce⟩, ⟨"1D", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch2", "1", .inForce, []⟩,
   ⟨"sch2", "2", .inForce, []⟩,
   ⟨"sch2", "3", .inForce, []⟩]
def instr_658_defs : List String :=
  []
def instr_658_internalRefs : List InternalRef :=
  [⟨"body:3", "5", "", 4, 6, "body"⟩, ⟨"body:7", "6", "a", 5, 0, "body"⟩, ⟨"body:7", "8", "", 7, 9, "body"⟩, ⟨"body:8", "12", "", 11, 1, "body"⟩, ⟨"body:8", "7", "b", 6, 1, "body"⟩, ⟨"body:8", "8", "1D", 7, 4, "body"⟩, ⟨"body:8", "8", "1B", 7, 2, "body"⟩, ⟨"body:8", "8", "5", 7, 6, "body"⟩, ⟨"body:8", "8", "5", 7, 6, "body"⟩, ⟨"body:9", "7", "", 6, 2, "body"⟩, ⟨"body:10", "7", "b", 6, 1, "body"⟩, ⟨"body:11", "6", "b", 5, 1, "body"⟩, ⟨"body:11", "7", "", 6, 2, "body"⟩, ⟨"body:11", "5", "", 4, 6, "body"⟩, ⟨"body:11", "9", "", 8, 0, "body"⟩, ⟨"body:12", "5", "", 4, 6, "body"⟩]
def instr_658_externalRefs : List (String × String × Nat) :=
  [("body:8", "Pakistan Red Cross Society Order, 1947", 962), ("body:8", "Pakistan Red Cross Society (Amendment) Act, 1972", 962), ("body:8", "Pakistan Red Cross Society (Amendment) Act, 1972", 962), ("body:8", "Pakistan Red Cross Society (Amendment) Act, 1972", 962)]
def instr_658_defRefs : List (String × String × Nat) :=
  []
def instr_658 : Instr :=
  { code := "ACT-XV-1920",
    title := "Pakistan Red Crescent Society Act",
    year := 1920,
    sections := instr_658_sections,
    defs := instr_658_defs,
    internalRefs := instr_658_internalRefs,
    externalRefs := instr_658_externalRefs,
    defRefs := instr_658_defRefs }
theorem instr_658_missing_sec : internalMissingSectionFaults instr_658 = [] := by decide +kernel
theorem instr_658_omitted_sec : internalOmittedSectionFaults instr_658 = [] := by decide +kernel
theorem instr_658_missing_sub : internalMissingSubFaults instr_658 = [] := by decide +kernel
theorem instr_658_omitted_sub : internalOmittedSubFaults instr_658 = [] := by decide +kernel
theorem instr_658_external : externalFaults statuteIndex statuteIndexTree instr_658 = [("body:8", "Pakistan Red Cross Society Order, 1947"), ("body:8", "Pakistan Red Cross Society (Amendment) Act, 1972"), ("body:8", "Pakistan Red Cross Society (Amendment) Act, 1972"), ("body:8", "Pakistan Red Cross Society (Amendment) Act, 1972")] := by decide +kernel
theorem instr_658_defrefs : defRefFaults instr_658 = [] := by decide +kernel
theorem instr_658_dup_secs : duplicateSectionKeys instr_658 = [] := by decide +kernel
theorem instr_658_dup_subs : duplicateSubPaths instr_658 = [] := by decide +kernel
theorem instr_658_body_gaps : bodySectionGaps instr_658 = [] := by decide +kernel

-- ORD-I-1980: Pakistan Refugees Rehabilitation Finance Corporation (Dissolution) Ordinance, 1980
def instr_659_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Corporation", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:undertakings and properties", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩]
def instr_659_defs : List String :=
  ["Corporation", "undertakings and properties"]
def instr_659_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "", 2, 2, "body"⟩, ⟨"body:4", "3", "", 2, 2, "body"⟩]
def instr_659_externalRefs : List (String × String × Nat) :=
  [("body:2", "Pakistan Refugees Rehabilitation Finance Corporation Ordinance, 1959", 962), ("body:3", "Pakistan Refugees Rehabilitation Finance Corporation Ordinance, 1959", 962), ("body:4", "Pakistan Refugees Rehabilitation Finance Corporation Ordinance, 1959", 962)]
def instr_659_defRefs : List (String × String × Nat) :=
  []
def instr_659 : Instr :=
  { code := "ORD-I-1980",
    title := "Pakistan Refugees Rehabilitation Finance Corporation (Dissolution) Ordinance, 1980",
    year := 1980,
    sections := instr_659_sections,
    defs := instr_659_defs,
    internalRefs := instr_659_internalRefs,
    externalRefs := instr_659_externalRefs,
    defRefs := instr_659_defRefs }
theorem instr_659_missing_sec : internalMissingSectionFaults instr_659 = [] := by decide +kernel
theorem instr_659_omitted_sec : internalOmittedSectionFaults instr_659 = [] := by decide +kernel
theorem instr_659_missing_sub : internalMissingSubFaults instr_659 = [] := by decide +kernel
theorem instr_659_omitted_sub : internalOmittedSubFaults instr_659 = [] := by decide +kernel
theorem instr_659_external : externalFaults statuteIndex statuteIndexTree instr_659 = [("body:2", "Pakistan Refugees Rehabilitation Finance Corporation Ordinance, 1959"), ("body:3", "Pakistan Refugees Rehabilitation Finance Corporation Ordinance, 1959"), ("body:4", "Pakistan Refugees Rehabilitation Finance Corporation Ordinance, 1959")] := by decide +kernel
theorem instr_659_defrefs : defRefFaults instr_659 = [] := by decide +kernel
theorem instr_659_dup_secs : duplicateSectionKeys instr_659 = [] := by decide +kernel
theorem instr_659_dup_subs : duplicateSubPaths instr_659 = [] := by decide +kernel
theorem instr_659_body_gaps : bodySectionGaps instr_659 = [] := by decide +kernel

-- ACT-III-1973: Pakistan Science Foundation Act, 1973
def instr_660_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Foundation", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .omitted, []⟩]
def instr_660_defs : List String :=
  ["Board", "Chairman", "Foundation"]
def instr_660_internalRefs : List InternalRef :=
  [⟨"body:6", "6", "3", 5, 2, "body"⟩, ⟨"body:7", "7", "3", 6, 2, "body"⟩]
def instr_660_externalRefs : List (String × String × Nat) :=
  [("body:15", "ORD-X-1961", 775)]
def instr_660_defRefs : List (String × String × Nat) :=
  []
def instr_660 : Instr :=
  { code := "ACT-III-1973",
    title := "Pakistan Science Foundation Act, 1973",
    year := 1973,
    sections := instr_660_sections,
    defs := instr_660_defs,
    internalRefs := instr_660_internalRefs,
    externalRefs := instr_660_externalRefs,
    defRefs := instr_660_defRefs }
theorem instr_660_missing_sec : internalMissingSectionFaults instr_660 = [] := by decide +kernel
theorem instr_660_omitted_sec : internalOmittedSectionFaults instr_660 = [] := by decide +kernel
theorem instr_660_missing_sub : internalMissingSubFaults instr_660 = [] := by decide +kernel
theorem instr_660_omitted_sub : internalOmittedSubFaults instr_660 = [] := by decide +kernel
theorem instr_660_external : externalFaults statuteIndex statuteIndexTree instr_660 = [] := by decide +kernel
theorem instr_660_defrefs : defRefFaults instr_660 = [] := by decide +kernel
theorem instr_660_dup_secs : duplicateSectionKeys instr_660 = [] := by decide +kernel
theorem instr_660_dup_subs : duplicateSubPaths instr_660 = [] := by decide +kernel
theorem instr_660_body_gaps : bodySectionGaps instr_660 = [] := by decide +kernel

-- ACT-III-2021: Pakistan Single Window Act, 2021.
def instr_661_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Agreement on Trade Facilitation", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Board of Directors", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:electronic", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:electronic document", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:electronic signature", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:Governing Council", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:information", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:lead agency", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:memorandum of understanding", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:operating entity", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:Pakistan single window", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:registration", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:risk management system", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:secretariat", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"def:secretary to the Governing Council", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"def:selectivity criteria", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:system", .inForce⟩, ⟨"1/w", .inForce⟩, ⟨"def:trade bodies", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"def:trade controls", .inForce⟩, ⟨"1/y", .inForce⟩, ⟨"def:un-authorised access", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/a", .inForce⟩, ⟨"10/b", .inForce⟩, ⟨"10/c", .inForce⟩, ⟨"10/d", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "9", .inForce, []⟩,
   ⟨"sch1", "10", .inForce, []⟩,
   ⟨"sch1", "11", .inForce, []⟩,
   ⟨"sch1", "12", .inForce, []⟩,
   ⟨"sch1", "13", .inForce, []⟩,
   ⟨"sch1", "14", .inForce, []⟩,
   ⟨"sch1", "15", .inForce, []⟩,
   ⟨"sch1", "16", .inForce, []⟩,
   ⟨"sch1", "17", .inForce, []⟩,
   ⟨"sch1", "18", .inForce, []⟩,
   ⟨"sch1", "19", .inForce, []⟩,
   ⟨"sch1", "20", .inForce, []⟩,
   ⟨"sch1", "21", .inForce, []⟩,
   ⟨"sch1", "22", .inForce, []⟩,
   ⟨"sch1", "23", .inForce, []⟩,
   ⟨"sch1", "24", .inForce, []⟩,
   ⟨"sch1", "25", .inForce, []⟩,
   ⟨"sch1", "26", .inForce, []⟩,
   ⟨"sch1", "27", .inForce, []⟩,
   ⟨"sch1", "28", .inForce, []⟩,
   ⟨"sch1", "29", .inForce, []⟩,
   ⟨"sch1", "30", .inForce, []⟩,
   ⟨"sch1", "31", .inForce, []⟩,
   ⟨"sch1", "32", .inForce, []⟩,
   ⟨"sch1", "33", .inForce, []⟩,
   ⟨"sch1", "34", .inForce, []⟩,
   ⟨"sch1", "35", .inForce, []⟩,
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
   ⟨"sch1", "56", .inForce, []⟩,
   ⟨"sch1", "57", .inForce, []⟩,
   ⟨"sch1", "58", .inForce, []⟩,
   ⟨"sch1", "59", .inForce, []⟩,
   ⟨"sch1", "60", .inForce, []⟩,
   ⟨"sch1", "61", .inForce, []⟩,
   ⟨"sch1", "62", .inForce, []⟩,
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
   ⟨"sch1", "74", .inForce, []⟩]
def instr_661_defs : List String :=
  ["Agreement on Trade Facilitation", "Board of Directors", "Chairperson", "electronic", "electronic document", "electronic signature", "Governing Council", "information", "lead agency", "member", "memorandum of understanding", "operating entity", "Pakistan single window", "prescribed", "registration", "risk management system", "rules", "secretariat", "secretary to the Governing Council", "selectivity criteria", "system", "trade bodies", "trade controls", "un-authorised access"]
def instr_661_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 16, "body"⟩, ⟨"body:2", "5", "", 4, 5, "body"⟩, ⟨"body:2", "6", "", 5, 6, "body"⟩, ⟨"body:2", "4", "", 3, 16, "body"⟩, ⟨"body:8", "8", "2", 7, 6, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "6", 9, 6, "body"⟩, ⟨"body:14", "13", "2", 12, 1, "body"⟩, ⟨"body:17", "13", "", 12, 7, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:23", "21", "3", 20, 2, "body"⟩, ⟨"body:23", "23", "1", 22, 0, "body"⟩]
def instr_661_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XIX-2017", 374), ("body:6", "ACT-XIX-2017", 374), ("body:6", "ACT-XIX-2017", 374), ("body:7", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:14", "ACT-IV-1969", 87), ("body:14", "ORD-LI-2002", 712), ("body:14", "ACT-XL-2016", 382)]
def instr_661_defRefs : List (String × String × Nat) :=
  []
def instr_661 : Instr :=
  { code := "ACT-III-2021",
    title := "Pakistan Single Window Act, 2021.",
    year := 2021,
    sections := instr_661_sections,
    defs := instr_661_defs,
    internalRefs := instr_661_internalRefs,
    externalRefs := instr_661_externalRefs,
    defRefs := instr_661_defRefs }
theorem instr_661_missing_sec : internalMissingSectionFaults instr_661 = [] := by decide +kernel
theorem instr_661_omitted_sec : internalOmittedSectionFaults instr_661 = [] := by decide +kernel
theorem instr_661_missing_sub : internalMissingSubFaults instr_661 = [] := by decide +kernel
theorem instr_661_omitted_sub : internalOmittedSubFaults instr_661 = [] := by decide +kernel
theorem instr_661_external : externalFaults statuteIndex statuteIndexTree instr_661 = [("body:7", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_661_defrefs : defRefFaults instr_661 = [] := by decide +kernel
theorem instr_661_dup_secs : duplicateSectionKeys instr_661 = [] := by decide +kernel
theorem instr_661_dup_subs : duplicateSubPaths instr_661 = [("body:13", "1"), ("body:13", "1"), ("body:13", "2"), ("body:13", "3")] := by decide +kernel
theorem instr_661_body_gaps : bodySectionGaps instr_661 = [] := by decide +kernel

-- ACT-XLVIII-2023: Pakistan Sovereign Wealth Fund Act, 2023
def instr_662_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:asset", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:foreign assets", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:investment manager", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:investment mandate", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"g/ii", .inForce⟩, ⟨"g/iii", .inForce⟩, ⟨"g/iv", .inForce⟩, ⟨"g/v", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:sub-fund", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Supervisory Council", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:transfer assets", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩, ⟨"4/iv", .inForce⟩, ⟨"4/v", .inForce⟩, ⟨"4/vi", .inForce⟩, ⟨"4/vii", .inForce⟩, ⟨"4/viii", .inForce⟩, ⟨"4/ix", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"o/i", .inForce⟩, ⟨"o/ii", .inForce⟩, ⟨"o/iii", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_662_sections_1 : List Section :=
  [⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch2", "1", .inForce, []⟩,
   ⟨"sch2", "2", .inForce, []⟩,
   ⟨"sch2", "3", .inForce, []⟩,
   ⟨"sch2", "4", .inForce, []⟩]
def instr_662_sections : List Section :=
  instr_662_sections_0 ++ (instr_662_sections_1)
def instr_662_defs : List String :=
  ["asset", "Board", "foreign assets", "Fund", "investment manager", "investment mandate", "person", "regulations", "sub-fund", "Supervisory Council", "Schedule", "transfer assets"]
def instr_662_internalRefs : List InternalRef :=
  [⟨"body:6", "28", "", 27, 6, "body"⟩, ⟨"body:17", "25", "", 24, 6, "body"⟩, ⟨"body:19", "18", "", 17, 7, "body"⟩, ⟨"body:23", "23", "o", 22, 14, "body"⟩, ⟨"body:28", "6", "", 5, 8, "body"⟩, ⟨"body:29", "29", "1", 28, 0, "body"⟩, ⟨"body:30", "29", "", 28, 3, "body"⟩, ⟨"body:31", "31", "1", 30, 0, "body"⟩, ⟨"body:34", "26", "", 25, 4, "body"⟩, ⟨"body:35", "35", "1", 34, 0, "body"⟩, ⟨"body:36", "36", "1", 35, 0, "body"⟩, ⟨"body:37", "36", "3", 35, 2, "body"⟩, ⟨"body:39", "39", "1", 38, 0, "body"⟩, ⟨"body:42", "42", "1", 41, 0, "body"⟩]
def instr_662_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-VIII-2017", 254), ("body:2", "ACT-VIII-2017", 254), ("body:32", "ACT-VIII-2017", 254), ("body:35", "ORD-X-1961", 775), ("body:48", "ORD-LII-2000", 714), ("body:49", "Public Procurement Regulatory Authority Ordinance, 2002", 962), ("body:50", "ACT-VII-2023", 236)]
def instr_662_defRefs : List (String × String × Nat) :=
  []
def instr_662 : Instr :=
  { code := "ACT-XLVIII-2023",
    title := "Pakistan Sovereign Wealth Fund Act, 2023",
    year := 2023,
    sections := instr_662_sections,
    defs := instr_662_defs,
    internalRefs := instr_662_internalRefs,
    externalRefs := instr_662_externalRefs,
    defRefs := instr_662_defRefs }
theorem instr_662_missing_sec : internalMissingSectionFaults instr_662 = [] := by decide +kernel
theorem instr_662_omitted_sec : internalOmittedSectionFaults instr_662 = [] := by decide +kernel
theorem instr_662_missing_sub : internalMissingSubFaults instr_662 = [] := by decide +kernel
theorem instr_662_omitted_sub : internalOmittedSubFaults instr_662 = [] := by decide +kernel
theorem instr_662_external : externalFaults statuteIndex statuteIndexTree instr_662 = [("body:49", "Public Procurement Regulatory Authority Ordinance, 2002")] := by decide +kernel
theorem instr_662_defrefs : defRefFaults instr_662 = [] := by decide +kernel
theorem instr_662_dup_secs : duplicateSectionKeys instr_662 = [] := by decide +kernel
def instr_662_dup_subs_expected_0 : List (String × String) := []
theorem instr_662_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_662_sections_0, [], [], [], []⟩ = instr_662_dup_subs_expected_0 := by decide +kernel
def instr_662_dup_subs_expected_1 : List (String × String) := []
theorem instr_662_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_662_sections_1, [], [], [], []⟩ = instr_662_dup_subs_expected_1 := by decide +kernel
theorem instr_662_dup_subs : duplicateSubPaths instr_662 = instr_662_dup_subs_expected_0 ++ (instr_662_dup_subs_expected_1) := ((splitDupSub instr_662_sections_0 (instr_662_sections_1)).trans (appEq instr_662_dup_subs_0 instr_662_dup_subs_1))
theorem instr_662_body_gaps : bodySectionGaps instr_662 = [] := by decide +kernel

-- ORD-XX-1981: Pakistan Space and Upper Atmosphere Research Commission Ordinance, 1981
def instr_663_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:CJCSC", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:DCC", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:NCA", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Secretary", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:SPD", .inForce⟩]⟩,
   ⟨"body", "3", .omitted, []⟩,
   ⟨"body", "4", .omitted, []⟩,
   ⟨"body", "5", .omitted, []⟩,
   ⟨"body", "6", .omitted, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .omitted, []⟩,
   ⟨"body", "22", .omitted, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩]
def instr_663_defs : List String :=
  ["Chairman", "CJCSC", "Commission", "DCC", "NCA", "prescribed", "Secretary", "SPD"]
def instr_663_internalRefs : List InternalRef :=
  []
def instr_663_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-LIII-1952", 129), ("body:19", "Industrial Relations Ordinance, 1969", 962)]
def instr_663_defRefs : List (String × String × Nat) :=
  []
def instr_663 : Instr :=
  { code := "ORD-XX-1981",
    title := "Pakistan Space and Upper Atmosphere Research Commission Ordinance, 1981",
    year := 1981,
    sections := instr_663_sections,
    defs := instr_663_defs,
    internalRefs := instr_663_internalRefs,
    externalRefs := instr_663_externalRefs,
    defRefs := instr_663_defRefs }
theorem instr_663_missing_sec : internalMissingSectionFaults instr_663 = [] := by decide +kernel
theorem instr_663_omitted_sec : internalOmittedSectionFaults instr_663 = [] := by decide +kernel
theorem instr_663_missing_sub : internalMissingSubFaults instr_663 = [] := by decide +kernel
theorem instr_663_omitted_sub : internalOmittedSubFaults instr_663 = [] := by decide +kernel
theorem instr_663_external : externalFaults statuteIndex statuteIndexTree instr_663 = [("body:19", "Industrial Relations Ordinance, 1969")] := by decide +kernel
theorem instr_663_defrefs : defRefFaults instr_663 = [] := by decide +kernel
theorem instr_663_dup_secs : duplicateSectionKeys instr_663 = [] := by decide +kernel
theorem instr_663_dup_subs : duplicateSubPaths instr_663 = [] := by decide +kernel
theorem instr_663_body_gaps : bodySectionGaps instr_663 = [] := by decide +kernel

-- ACT-VI-1996: Pakistan Standards and Quality Control Authority Act, 1996
def instr_664_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Advisory Council", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:article", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:certificate", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Director-General", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Inspector", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:license", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:metrology", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Pakistan standard", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Pakistan Standards Institution", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:process", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:product", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:quality", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:quality assurance", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:quality control", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:standard", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:testing", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:training", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/xiv", .inForce⟩, ⟨"2/xv", .inForce⟩, ⟨"2/xvi", .inForce⟩, ⟨"2/xvii", .inForce⟩, ⟨"2/xviii", .inForce⟩, ⟨"2/xix", .inForce⟩, ⟨"2/xx", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩]
def instr_664_defs : List String :=
  ["Authority", "Advisory Council", "article", "Board", "certificate", "Director-General", "Inspector", "license", "metrology", "Pakistan standard", "Pakistan Standards Institution", "prescribed", "process", "product", "quality", "quality assurance", "quality control", "rules", "standard", "testing", "training"]
def instr_664_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:2", "6", "", 5, 22, "body"⟩, ⟨"body:2", "5", "", 4, 17, "body"⟩, ⟨"body:2", "15", "", 14, 12, "body"⟩, ⟨"body:12", "10", "", 9, 0, "body"⟩, ⟨"body:12", "11", "", 10, 2, "body"⟩, ⟨"body:12", "10", "", 9, 0, "body"⟩, ⟨"body:12", "11", "", 10, 2, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:15", "22", "", 21, 0, "body"⟩, ⟨"body:15", "22", "", 21, 0, "body"⟩, ⟨"body:15", "22", "", 21, 0, "body"⟩, ⟨"body:18", "8", "xiii", 7, 12, "body"⟩, ⟨"body:20", "10", "", 9, 0, "body"⟩, ⟨"body:20", "11", "", 10, 2, "body"⟩, ⟨"body:20", "12", "", 11, 2, "body"⟩, ⟨"body:21", "13", "", 12, 2, "body"⟩, ⟨"body:22", "14", "", 13, 2, "body"⟩, ⟨"body:29", "28", "", 27, 3, "body"⟩, ⟨"body:38", "37", "", 36, 4, "body"⟩]
def instr_664_externalRefs : List (String × String × Nat) :=
  [("body:2", "Agricultural Produce (Grading and Marking) Act, 1937", 962), ("body:2", "ACT-XXI-1860", 494), ("body:13", "ACT-IV-1969", 87), ("body:18", "ACT-V-1898", 164), ("body:21", "ACT-IV-1969", 87), ("body:30", "ACT-XLV-1860", 399), ("body:39", "Pakistan Standards Institution (Certification Marks) Ordinance, 1961", 962)]
def instr_664_defRefs : List (String × String × Nat) :=
  []
def instr_664 : Instr :=
  { code := "ACT-VI-1996",
    title := "Pakistan Standards and Quality Control Authority Act, 1996",
    year := 1996,
    sections := instr_664_sections,
    defs := instr_664_defs,
    internalRefs := instr_664_internalRefs,
    externalRefs := instr_664_externalRefs,
    defRefs := instr_664_defRefs }
theorem instr_664_missing_sec : internalMissingSectionFaults instr_664 = [] := by decide +kernel
theorem instr_664_omitted_sec : internalOmittedSectionFaults instr_664 = [] := by decide +kernel
theorem instr_664_missing_sub : internalMissingSubFaults instr_664 = [] := by decide +kernel
theorem instr_664_omitted_sub : internalOmittedSubFaults instr_664 = [] := by decide +kernel
theorem instr_664_external : externalFaults statuteIndex statuteIndexTree instr_664 = [("body:2", "Agricultural Produce (Grading and Marking) Act, 1937"), ("body:39", "Pakistan Standards Institution (Certification Marks) Ordinance, 1961")] := by decide +kernel
theorem instr_664_defrefs : defRefFaults instr_664 = [] := by decide +kernel
theorem instr_664_dup_secs : duplicateSectionKeys instr_664 = [] := by decide +kernel
theorem instr_664_dup_subs : duplicateSubPaths instr_664 = [("body:8", "xvii")] := by decide +kernel
theorem instr_664_body_gaps : bodySectionGaps instr_664 = [] := by decide +kernel

-- ACT-XXVII-1976: Pakistan Study Centres Act, 1976
def instr_665_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Centre", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10A", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩]
def instr_665_defs : List String :=
  ["Board", "Centre", "Commission", "Director", "Institute", "regulations", "rules"]
def instr_665_internalRefs : List InternalRef :=
  [⟨"body:2", "6", "1", 5, 0, "body"⟩, ⟨"body:2", "3", "", 2, 0, "body"⟩, ⟨"body:2", "4", "", 3, 5, "body"⟩, ⟨"body:2", "12", "", 12, 0, "body"⟩, ⟨"body:2", "11", "", 11, 0, "body"⟩, ⟨"body:6", "6", "1/g", 5, 7, "body"⟩]
def instr_665_externalRefs : List (String × String × Nat) :=
  []
def instr_665_defRefs : List (String × String × Nat) :=
  []
def instr_665 : Instr :=
  { code := "ACT-XXVII-1976",
    title := "Pakistan Study Centres Act, 1976",
    year := 1976,
    sections := instr_665_sections,
    defs := instr_665_defs,
    internalRefs := instr_665_internalRefs,
    externalRefs := instr_665_externalRefs,
    defRefs := instr_665_defRefs }
theorem instr_665_missing_sec : internalMissingSectionFaults instr_665 = [] := by decide +kernel
theorem instr_665_omitted_sec : internalOmittedSectionFaults instr_665 = [] := by decide +kernel
theorem instr_665_missing_sub : internalMissingSubFaults instr_665 = [] := by decide +kernel
theorem instr_665_omitted_sub : internalOmittedSubFaults instr_665 = [] := by decide +kernel
theorem instr_665_external : externalFaults statuteIndex statuteIndexTree instr_665 = [] := by decide +kernel
theorem instr_665_defrefs : defRefFaults instr_665 = [] := by decide +kernel
theorem instr_665_dup_secs : duplicateSectionKeys instr_665 = [] := by decide +kernel
theorem instr_665_dup_subs : duplicateSubPaths instr_665 = [] := by decide +kernel
theorem instr_665_body_gaps : bodySectionGaps instr_665 = [] := by decide +kernel

-- ACT-XVII-1996: Pakistan Telecommunication (Re-organization) Act, 1996
def instr_666_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"ab", .inForce⟩, ⟨"def:appropriate Government", .inForce⟩, ⟨"ab/i", .inForce⟩, ⟨"ab/ii", .inForce⟩, ⟨"ac", .inForce⟩, ⟨"def:Approved Crypto Apparatus", .inForce⟩, ⟨"ad", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:basic telephone service", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Company", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Corporation", .inForce⟩, ⟨"f", .inForce⟩, ⟨"fa", .inForce⟩, ⟨"def:Federal Government", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:intelligence", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:licence", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:international telephony service", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:licencee", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:network termination point", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:National Telecommunication Corporation", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"ma", .inForce⟩, ⟨"def:Private Right of way", .inForce⟩, ⟨"mb", .inForce⟩, ⟨"mc", .inForce⟩, ⟨"def:Public Right of way", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:public switched network", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:public fixed switched network", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:public mobile switched network", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"qa", .inForce⟩, ⟨"def:R&D Fund", .inForce⟩, ⟨"qb", .inForce⟩, ⟨"def:Right of Way", .inForce⟩, ⟨"qc", .inForce⟩, ⟨"def:scarce resources", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:telecommunication equipment", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:terminal equipment", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:telecommunication employees", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:telecommunication system", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:telecommunication service", .inForce⟩, ⟨"v/va", .inForce⟩, ⟨"def:Tribunal", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:Trust", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:trustees", .inForce⟩, ⟨"x/xa", .inForce⟩, ⟨"def:USF", .inForce⟩, ⟨"y", .inForce⟩, ⟨"def:video", .inForce⟩, ⟨"z", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"7/e", .inForce⟩, ⟨"7/f", .inForce⟩, ⟨"7/g", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"16/prov", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩]⟩,
   ⟨"body", "7B", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/aa", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "19", .omitted, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩]
def instr_666_sections_1 : List Section :=
  [⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/j", .inForce⟩, ⟨"4/k", .inForce⟩, ⟨"4/l", .inForce⟩, ⟨"4/m", .inForce⟩, ⟨"4/n", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/c/i", .inForce⟩, ⟨"3/c/ii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/expl", .inForce⟩]⟩,
   ⟨"body", "23A", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "33A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩]⟩,
   ⟨"body", "33B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩]⟩,
   ⟨"body", "33D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33E", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "37A", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/i", .inForce⟩, ⟨"11/ii", .inForce⟩, ⟨"11/iii", .inForce⟩, ⟨"11/iv", .inForce⟩, ⟨"11/v", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩]
def instr_666_sections_2 : List Section :=
  [⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "51", .omitted, []⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .omitted, []⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/ab", .inForce⟩, ⟨"2/ac", .inForce⟩, ⟨"2/ad", .inForce⟩, ⟨"2/ae", .inForce⟩, ⟨"2/af", .inForce⟩, ⟨"2/ag", .inForce⟩, ⟨"2/ah", .inForce⟩, ⟨"2/b", .omitted⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_666_sections : List Section :=
  instr_666_sections_0 ++ (instr_666_sections_1 ++ (instr_666_sections_2))
def instr_666_defs : List String :=
  ["appropriate Government", "Approved Crypto Apparatus", "Authority", "basic telephone service", "Board", "Company", "Corporation", "Federal Government", "intelligence", "licence", "international telephony service", "licencee", "network termination point", "National Telecommunication Corporation", "prescribed", "Private Right of way", "Public Right of way", "public switched network", "public fixed switched network", "public mobile switched network", "regulations", "R&D Fund", "Right of Way", "scarce resources", "telecommunication equipment", "terminal equipment", "telecommunication employees", "telecommunication system", "telecommunication service", "Tribunal", "Trust", "trustees", "USF", "video"]
def instr_666_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 12, "body"⟩, ⟨"body:2", "42", "", 51, 3, "body"⟩, ⟨"body:2", "34", "", 42, 7, "body"⟩, ⟨"body:2", "35", "", 43, 17, "body"⟩, ⟨"body:2", "41", "", 50, 28, "body"⟩, ⟨"body:2", "33C", "1", 39, 0, "body"⟩, ⟨"body:2", "36", "3", 44, 3, "body"⟩, ⟨"body:2", "7A", "", 7, 35, "body"⟩, ⟨"body:2", "44", "", 53, 13, "body"⟩, ⟨"body:2", "33A", "1", 37, 0, "body"⟩, ⟨"body:2", "2", "b/i", 1, 11, "body"⟩, ⟨"body:2", "2", "b/ii", 1, 12, "body"⟩, ⟨"body:2", "2", "b/iii", 1, 13, "body"⟩, ⟨"body:3", "10", "", 11, 6, "body"⟩, ⟨"body:3", "10", "3", 11, 5, "body"⟩, ⟨"body:3", "3", "2", 2, 1, "body"⟩, ⟨"body:3", "3", "2", 2, 1, "body"⟩, ⟨"body:3", "3", "8", 2, 9, "body"⟩, ⟨"body:3", "3", "8", 2, 9, "body"⟩, ⟨"body:5", "21", "", 22, 27, "body"⟩, ⟨"body:5", "22", "", 23, 4, "body"⟩, ⟨"body:5", "25", "", 27, 3, "body"⟩, ⟨"body:5", "26", "", 28, 5, "body"⟩, ⟨"body:5", "29", "", 32, 5, "body"⟩, ⟨"body:5", "23", "", 24, 12, "body"⟩, ⟨"body:5", "5", "2/a", 4, 2, "body"⟩, ⟨"body:7A", "7A", "13", 7, 28, "body"⟩, ⟨"body:8", "8", "2", 9, 1, "body"⟩, ⟨"body:8", "8", "2", 9, 1, "body"⟩, ⟨"body:9", "5", "2/a", 4, 2, "body"⟩, ⟨"body:9", "5", "2/d", 4, 5, "body"⟩, ⟨"body:9", "5", "2/e", 4, 6, "body"⟩, ⟨"body:9", "5", "2/f", 4, 7, "body"⟩, ⟨"body:9", "5", "2/h", 4, 9, "body"⟩, ⟨"body:9", "5", "2/n", 4, 15, "body"⟩, ⟨"body:9", "5", "2/o", 4, 16, "body"⟩, ⟨"body:15", "15", "1", 16, 0, "body"⟩, ⟨"body:18", "15", "", 16, 4, "body"⟩, ⟨"body:18", "18", "1", 19, 0, "body"⟩, ⟨"body:18", "18", "2", 19, 1, "body"⟩, ⟨"body:21", "20", "", 21, 10, "body"⟩, ⟨"body:21", "8", "", 9, 8, "body"⟩, ⟨"body:21", "54", "", 63, 4, "body"⟩, ⟨"body:21", "39", "", 48, 3, "body"⟩, ⟨"body:21", "21", "7", 22, 23, "body"⟩, ⟨"body:21", "21", "5", 22, 21, "body"⟩, ⟨"body:21", "21", "6", 22, 22, "body"⟩, ⟨"body:21", "21", "5", 22, 21, "body"⟩, ⟨"body:21", "21", "9", 22, 25, "body"⟩, ⟨"body:22", "22", "2", 23, 1, "body"⟩, ⟨"body:23", "23", "1", 24, 0, "body"⟩, ⟨"body:23", "23", "1", 24, 0, "body"⟩, ⟨"body:23", "23", "1", 24, 0, "body"⟩, ⟨"body:23", "23", "3", 24, 2, "body"⟩, ⟨"body:24", "23", "3", 24, 2, "body"⟩, ⟨"body:24", "23", "4", 24, 8, "body"⟩, ⟨"body:25", "26", "", 28, 5, "body"⟩, ⟨"body:25", "5", "", 4, 20, "body"⟩, ⟨"body:27A", "8", "", 9, 8, "body"⟩, ⟨"body:28", "28", "1", 31, 0, "body"⟩, ⟨"body:31", "29", "4", 32, 3, "body"⟩, ⟨"body:31", "31", "1", 34, 0, "body"⟩, ⟨"body:31", "31", "2", 34, 15, "body"⟩, ⟨"body:31", "31", "2", 34, 15, "body"⟩, ⟨"body:31", "31", "1", 34, 0, "body"⟩, ⟨"body:32", "32", "1", 35, 0, "body"⟩, ⟨"body:33C", "33C", "4", 39, 3, "body"⟩, ⟨"body:35", "41", "", 50, 28, "body"⟩, ⟨"body:35", "35", "1", 43, 0, "body"⟩, ⟨"body:35", "35", "1", 43, 0, "body"⟩, ⟨"body:35", "35", "1", 43, 0, "body"⟩, ⟨"body:35", "35", "1", 43, 0, "body"⟩, ⟨"body:36", "35", "2", 43, 6, "body"⟩, ⟨"body:36", "45", "1", 54, 0, "body"⟩, ⟨"body:36", "36", "3", 44, 3, "body"⟩, ⟨"body:36", "36", "3", 44, 3, "body"⟩, ⟨"body:38", "35", "", 43, 17, "body"⟩, ⟨"body:39", "35", "", 43, 17, "body"⟩, ⟨"body:39", "39", "2", 48, 1, "body"⟩, ⟨"body:40", "39", "", 48, 3, "body"⟩, ⟨"body:41", "39", "", 48, 3, "body"⟩, ⟨"body:41", "41", "8", 50, 12, "body"⟩, ⟨"body:43", "43", "1", 52, 0, "body"⟩, ⟨"body:43", "43", "5", 52, 9, "body"⟩, ⟨"body:44", "44", "3", 53, 2, "body"⟩, ⟨"body:44", "44", "3", 53, 2, "body"⟩, ⟨"body:45", "35", "", 43, 17, "body"⟩, ⟨"body:45", "45", "1", 54, 0, "body"⟩, ⟨"body:45", "45", "2", 54, 2, "body"⟩, ⟨"body:57", "20", "", 21, 10, "body"⟩]
def instr_666_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LI-2002", 712), ("body:2", "Pakistan Telecommunication Corporation Act, 1991", 962), ("body:2", "ACT-XVII-1933", 448), ("body:7A", "ACT-XL-2016", 382), ("body:7A", "ACT-LXXI-1973", 151), ("body:7A", "ACT-XL-2016", 382), ("body:7A", "ACT-V-1908", 165), ("body:7A", "Pervention of Electronic Crime Act, 2016", 962), ("body:7A", "Establishment of Telecommunication Appellate Tribunal Ordinance, 2023", 962), ("body:7A", "ACT-XLV-1860", 399), ("body:11", "ACT-XLV-1860", 399), ("body:16", "ACT-IX-1914", 108), ("body:22", "ACT-V-1908", 165), ("body:27", "ACT-V-1882", 163), ("body:27", "ACT-XIII-1885", 320), ("body:27", "Pakistan Telecommunication Corporation Act, 1991", 962), ("body:27", "ACT-I-1894", 5), ("body:27A", "Pakistan Telecommunication (Re- organization) (Amendment) Act, 2006", 962), ("body:31", "ACT-XVII-1933", 448), ("body:31", "Companies Ordinance, 1984", 962), ("body:31", "ACT-V-1898", 164), ("body:33A", "Pakistan Telecommunication (Amendment) Act, 2006", 962), ("body:33E", "ORD-X-1961", 775), ("body:34", "Companies Ordinance, 1984", 962), ("body:34", "Companies Ordinance, 1984", 962), ("body:34", "Pakistan Telecommunication Act, 1991", 962), ("body:35", "Companies Ordinance, 1984", 962), ("body:37", "Companies Ordinance, 1984", 962), ("body:37A", "Companies Ordinance, 1984", 962), ("body:38", "Pakistan (Audit and Accounts) Order, 1973", 962), ("body:38", "Companies Ordinance, 1984", 962), ("body:41", "ACT-XLV-1860", 399), ("body:41", "Income Tax Ordinance 1979", 962), ("body:41", "ACT-VII-1990", 228), ("body:52", "VII of the Trusts Act, 1882", 962), ("body:52", "ACT-II-1882", 23), ("body:58", "ACT-XIII-1885", 320), ("body:58", "ACT-XVII-1933", 448), ("body:59", "Pakistan Telecommunication Corporation Act, 1991", 962), ("body:59", "Pakistan Telecommunication (Re-Organization) Ordinance, 1996", 962), ("body:59", "Pakistan Telecommunication (Re-Organization) Ordinance, 1995", 962), ("body:59", "Pakistan Telecommunication (Re-Organization) Ordinance, 1996", 962), ("body:59", "Pakistan Telecommunication (Re-Organization) Ordinance, 1996", 962)]
def instr_666_defRefs : List (String × String × Nat) :=
  []
def instr_666 : Instr :=
  { code := "ACT-XVII-1996",
    title := "Pakistan Telecommunication (Re-organization) Act, 1996",
    year := 1996,
    sections := instr_666_sections,
    defs := instr_666_defs,
    internalRefs := instr_666_internalRefs,
    externalRefs := instr_666_externalRefs,
    defRefs := instr_666_defRefs }
theorem instr_666_missing_sec : internalMissingSectionFaults instr_666 = [] := by decide +kernel
theorem instr_666_omitted_sec : internalOmittedSectionFaults instr_666 = [] := by decide +kernel
theorem instr_666_missing_sub : internalMissingSubFaults instr_666 = [] := by decide +kernel
theorem instr_666_omitted_sub : internalOmittedSubFaults instr_666 = [] := by decide +kernel
theorem instr_666_external : externalFaults statuteIndex statuteIndexTree instr_666 = [("body:2", "Pakistan Telecommunication Corporation Act, 1991"), ("body:7A", "Pervention of Electronic Crime Act, 2016"), ("body:7A", "Establishment of Telecommunication Appellate Tribunal Ordinance, 2023"), ("body:27", "Pakistan Telecommunication Corporation Act, 1991"), ("body:27A", "Pakistan Telecommunication (Re- organization) (Amendment) Act, 2006"), ("body:31", "Companies Ordinance, 1984"), ("body:33A", "Pakistan Telecommunication (Amendment) Act, 2006"), ("body:34", "Companies Ordinance, 1984"), ("body:34", "Companies Ordinance, 1984"), ("body:34", "Pakistan Telecommunication Act, 1991"), ("body:35", "Companies Ordinance, 1984"), ("body:37", "Companies Ordinance, 1984"), ("body:37A", "Companies Ordinance, 1984"), ("body:38", "Pakistan (Audit and Accounts) Order, 1973"), ("body:38", "Companies Ordinance, 1984"), ("body:41", "Income Tax Ordinance 1979"), ("body:52", "VII of the Trusts Act, 1882"), ("body:59", "Pakistan Telecommunication Corporation Act, 1991"), ("body:59", "Pakistan Telecommunication (Re-Organization) Ordinance, 1996"), ("body:59", "Pakistan Telecommunication (Re-Organization) Ordinance, 1995"), ("body:59", "Pakistan Telecommunication (Re-Organization) Ordinance, 1996"), ("body:59", "Pakistan Telecommunication (Re-Organization) Ordinance, 1996")] := by decide +kernel
theorem instr_666_defrefs : defRefFaults instr_666 = [] := by decide +kernel
theorem instr_666_dup_secs : duplicateSectionKeys instr_666 = [] := by decide +kernel
def instr_666_dup_subs_expected_0 : List (String × String) := []
theorem instr_666_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_666_sections_0, [], [], [], []⟩ = instr_666_dup_subs_expected_0 := by decide +kernel
def instr_666_dup_subs_expected_1 : List (String × String) := []
theorem instr_666_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_666_sections_1, [], [], [], []⟩ = instr_666_dup_subs_expected_1 := by decide +kernel
def instr_666_dup_subs_expected_2 : List (String × String) := []
theorem instr_666_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_666_sections_2, [], [], [], []⟩ = instr_666_dup_subs_expected_2 := by decide +kernel
theorem instr_666_dup_subs : duplicateSubPaths instr_666 = instr_666_dup_subs_expected_0 ++ (instr_666_dup_subs_expected_1 ++ (instr_666_dup_subs_expected_2)) := ((splitDupSub instr_666_sections_0 (instr_666_sections_1 ++ (instr_666_sections_2))).trans (appEq instr_666_dup_subs_0 ((splitDupSub instr_666_sections_1 (instr_666_sections_2)).trans (appEq instr_666_dup_subs_1 instr_666_dup_subs_2))))
theorem instr_666_body_gaps : bodySectionGaps instr_666 = [] := by decide +kernel

-- ACT-L-1950: Pakistan Territorial Force Act, 1950
def instr_667_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:enrolled", .inForce⟩, ⟨"def:non-commissioned officer", .inForce⟩, ⟨"def:officer", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .repealed, []⟩]
def instr_667_defs : List String :=
  ["enrolled", "non-commissioned officer", "officer", "prescribed"]
def instr_667_internalRefs : List InternalRef :=
  [⟨"body:7", "4", "", 3, 2, "body"⟩, ⟨"body:8", "7", "", 6, 2, "body"⟩, ⟨"body:9", "8", "", 7, 2, "body"⟩, ⟨"body:12", "11", "", 10, 5, "body"⟩, ⟨"body:13", "11", "", 10, 5, "body"⟩, ⟨"body:16", "6", "", 5, 2, "body"⟩, ⟨"body:16", "7", "", 6, 2, "body"⟩, ⟨"body:16", "8", "", 7, 2, "body"⟩, ⟨"body:16", "9", "", 8, 2, "body"⟩, ⟨"body:16", "10", "", 9, 1, "body"⟩, ⟨"body:16", "6", "", 5, 2, "body"⟩, ⟨"body:19", "16", "", 15, 11, "body"⟩]
def instr_667_externalRefs : List (String × String × Nat) :=
  [("body:13", "ACT-XXXIX-1952", 632), ("body:13", "ACT-XXXIX-1952", 632), ("body:13", "ACT-XXXIX-1952", 632), ("body:14", "ACT-XXXIX-1952", 632)]
def instr_667_defRefs : List (String × String × Nat) :=
  []
def instr_667 : Instr :=
  { code := "ACT-L-1950",
    title := "Pakistan Territorial Force Act, 1950",
    year := 1950,
    sections := instr_667_sections,
    defs := instr_667_defs,
    internalRefs := instr_667_internalRefs,
    externalRefs := instr_667_externalRefs,
    defRefs := instr_667_defRefs }
theorem instr_667_missing_sec : internalMissingSectionFaults instr_667 = [] := by decide +kernel
theorem instr_667_omitted_sec : internalOmittedSectionFaults instr_667 = [] := by decide +kernel
theorem instr_667_missing_sub : internalMissingSubFaults instr_667 = [] := by decide +kernel
theorem instr_667_omitted_sub : internalOmittedSubFaults instr_667 = [] := by decide +kernel
theorem instr_667_external : externalFaults statuteIndex statuteIndexTree instr_667 = [] := by decide +kernel
theorem instr_667_defrefs : defRefFaults instr_667 = [] := by decide +kernel
theorem instr_667_dup_secs : duplicateSectionKeys instr_667 = [] := by decide +kernel
theorem instr_667_dup_subs : duplicateSubPaths instr_667 = [] := by decide +kernel
theorem instr_667_body_gaps : bodySectionGaps instr_667 = [] := by decide +kernel

-- ORD-I-1968: Pakistan Tobacco Board Ordinance, 1968
def instr_668_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:export", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:owner", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:tobacco", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:tobacco seed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "20A", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_668_defs : List String :=
  ["Board", "Committee", "export", "owner", "prescribed", "tobacco", "tobacco seed"]
def instr_668_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 12, "body"⟩, ⟨"body:2", "12", "", 11, 7, "body"⟩, ⟨"body:3", "3", "1/f", 2, 6, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "3", "1/a", 2, 1, "body"⟩, ⟨"body:4", "3", "1/b", 2, 2, "body"⟩, ⟨"body:4", "3", "1/c", 2, 3, "body"⟩, ⟨"body:4", "4", "2", 3, 1, "body"⟩, ⟨"body:4", "4", "2A", 3, 2, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:10", "9", "", 8, 4, "body"⟩, ⟨"body:12", "3", "1/a", 2, 1, "body"⟩, ⟨"body:12", "3", "1/b", 2, 2, "body"⟩, ⟨"body:12", "3", "1/d", 2, 4, "body"⟩, ⟨"body:24", "18", "", 17, 2, "body"⟩]
def instr_668_externalRefs : List (String × String × Nat) :=
  [("body:24", "ACT-IV-1969", 87)]
def instr_668_defRefs : List (String × String × Nat) :=
  []
def instr_668 : Instr :=
  { code := "ORD-I-1968",
    title := "Pakistan Tobacco Board Ordinance, 1968",
    year := 1968,
    sections := instr_668_sections,
    defs := instr_668_defs,
    internalRefs := instr_668_internalRefs,
    externalRefs := instr_668_externalRefs,
    defRefs := instr_668_defRefs }
theorem instr_668_missing_sec : internalMissingSectionFaults instr_668 = [] := by decide +kernel
theorem instr_668_omitted_sec : internalOmittedSectionFaults instr_668 = [] := by decide +kernel
theorem instr_668_missing_sub : internalMissingSubFaults instr_668 = [] := by decide +kernel
theorem instr_668_omitted_sub : internalOmittedSubFaults instr_668 = [] := by decide +kernel
theorem instr_668_external : externalFaults statuteIndex statuteIndexTree instr_668 = [] := by decide +kernel
theorem instr_668_defrefs : defRefFaults instr_668 = [] := by decide +kernel
theorem instr_668_dup_secs : duplicateSectionKeys instr_668 = [] := by decide +kernel
theorem instr_668_dup_subs : duplicateSubPaths instr_668 = [("body:1", "1")] := by decide +kernel
theorem instr_668_body_gaps : bodySectionGaps instr_668 = [] := by decide +kernel

-- ACT-XXVI-1976: Pakistan Tourist Guides Act, 1976
def instr_669_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:licence", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:tourist guide", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩]
def instr_669_defs : List String :=
  ["Committee", "licence", "prescribed", "rules", "tourist guide"]
def instr_669_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 6, "body"⟩, ⟨"body:2", "4", "", 3, 4, "body"⟩, ⟨"body:2", "4", "", 3, 4, "body"⟩, ⟨"body:4", "6", "", 5, 7, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:9", "8", "1", 7, 0, "body"⟩]
def instr_669_externalRefs : List (String × String × Nat) :=
  [("body:9", "ACT-V-1898", 164)]
def instr_669_defRefs : List (String × String × Nat) :=
  []
def instr_669 : Instr :=
  { code := "ACT-XXVI-1976",
    title := "Pakistan Tourist Guides Act, 1976",
    year := 1976,
    sections := instr_669_sections,
    defs := instr_669_defs,
    internalRefs := instr_669_internalRefs,
    externalRefs := instr_669_externalRefs,
    defRefs := instr_669_defRefs }
theorem instr_669_missing_sec : internalMissingSectionFaults instr_669 = [] := by decide +kernel
theorem instr_669_omitted_sec : internalOmittedSectionFaults instr_669 = [] := by decide +kernel
theorem instr_669_missing_sub : internalMissingSubFaults instr_669 = [] := by decide +kernel
theorem instr_669_omitted_sub : internalOmittedSubFaults instr_669 = [] := by decide +kernel
theorem instr_669_external : externalFaults statuteIndex statuteIndexTree instr_669 = [] := by decide +kernel
theorem instr_669_defrefs : defRefFaults instr_669 = [] := by decide +kernel
theorem instr_669_dup_secs : duplicateSectionKeys instr_669 = [] := by decide +kernel
theorem instr_669_dup_subs : duplicateSubPaths instr_669 = [] := by decide +kernel
theorem instr_669_body_gaps : bodySectionGaps instr_669 = [] := by decide +kernel

-- ACT-XIV-2012: Pakistan Trade Control of Wiled Fauna and Flora Act, 2012
def instr_670_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Convention", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:designated authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:exotic", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:export", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:indigenous", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Management Authority", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Scientific Authority", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩]
def instr_670_defs : List String :=
  ["Convention", "designated authority", "exotic", "export", "indigenous", "Management Authority", "person", "Scientific Authority"]
def instr_670_internalRefs : List InternalRef :=
  [⟨"body:2", "15", "", 14, 0, "body"⟩, ⟨"body:2", "16", "", 15, 0, "body"⟩, ⟨"body:3", "5", "", 4, 4, "body"⟩, ⟨"body:3", "6", "", 5, 7, "body"⟩, ⟨"body:3", "7", "", 6, 4, "body"⟩, ⟨"body:3", "9", "", 8, 0, "body"⟩, ⟨"body:3", "3", "2", 2, 1, "body"⟩, ⟨"body:3", "3", "5", 2, 4, "body"⟩, ⟨"body:11", "3", "", 2, 7, "body"⟩, ⟨"body:11", "9", "", 8, 0, "body"⟩, ⟨"body:12", "3", "", 2, 7, "body"⟩, ⟨"body:12", "9", "", 8, 0, "body"⟩, ⟨"body:13", "3", "", 2, 7, "body"⟩, ⟨"body:13", "9", "", 8, 0, "body"⟩, ⟨"body:14", "3", "", 2, 7, "body"⟩, ⟨"body:14", "9", "", 8, 0, "body"⟩, ⟨"body:14", "11", "", 10, 5, "body"⟩, ⟨"body:14", "12", "", 11, 2, "body"⟩, ⟨"body:14", "13", "", 12, 0, "body"⟩, ⟨"body:19", "3", "", 2, 7, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩]
def instr_670_externalRefs : List (String × String × Nat) :=
  [("body:23", "ACT-XLV-1860", 399)]
def instr_670_defRefs : List (String × String × Nat) :=
  []
def instr_670 : Instr :=
  { code := "ACT-XIV-2012",
    title := "Pakistan Trade Control of Wiled Fauna and Flora Act, 2012",
    year := 2012,
    sections := instr_670_sections,
    defs := instr_670_defs,
    internalRefs := instr_670_internalRefs,
    externalRefs := instr_670_externalRefs,
    defRefs := instr_670_defRefs }
theorem instr_670_missing_sec : internalMissingSectionFaults instr_670 = [] := by decide +kernel
theorem instr_670_omitted_sec : internalOmittedSectionFaults instr_670 = [] := by decide +kernel
theorem instr_670_missing_sub : internalMissingSubFaults instr_670 = [] := by decide +kernel
theorem instr_670_omitted_sub : internalOmittedSubFaults instr_670 = [] := by decide +kernel
theorem instr_670_external : externalFaults statuteIndex statuteIndexTree instr_670 = [] := by decide +kernel
theorem instr_670_defrefs : defRefFaults instr_670 = [] := by decide +kernel
theorem instr_670_dup_secs : duplicateSectionKeys instr_670 = [] := by decide +kernel
theorem instr_670_dup_subs : duplicateSubPaths instr_670 = [] := by decide +kernel
theorem instr_670_body_gaps : bodySectionGaps instr_670 = [] := by decide +kernel

-- ACT-III-1996: Pakistan Veterinary Medical Council Act, 1996
def instr_671_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Register", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Regulation", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Veterinary Medicine", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Veterinary", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch2", "1", .inForce, []⟩,
   ⟨"sch2", "2", .inForce, []⟩,
   ⟨"sch2", "3", .inForce, []⟩,
   ⟨"sch2", "4", .inForce, []⟩,
   ⟨"sch2", "5", .inForce, []⟩]
def instr_671_defs : List String :=
  ["Council", "Member", "Register", "Regulation", "Prescribed", "Veterinary Medicine", "Veterinary"]
def instr_671_internalRefs : List InternalRef :=
  [⟨"body:2", "16", "", 15, 4, "body"⟩, ⟨"body:2", "23", "", 22, 16, "body"⟩, ⟨"body:9", "9", "2", 8, 1, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:16", "16", "3", 15, 2, "body"⟩, ⟨"body:17", "16", "", 15, 4, "body"⟩, ⟨"body:22", "22", "1", 21, 0, "body"⟩, ⟨"body:22", "22", "1", 21, 0, "body"⟩]
def instr_671_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XXI-1860", 494), ("body:7", "ACT-XLV-1860", 399), ("body:25", "ACT-V-1908", 165)]
def instr_671_defRefs : List (String × String × Nat) :=
  []
def instr_671 : Instr :=
  { code := "ACT-III-1996",
    title := "Pakistan Veterinary Medical Council Act, 1996",
    year := 1996,
    sections := instr_671_sections,
    defs := instr_671_defs,
    internalRefs := instr_671_internalRefs,
    externalRefs := instr_671_externalRefs,
    defRefs := instr_671_defRefs }
theorem instr_671_missing_sec : internalMissingSectionFaults instr_671 = [] := by decide +kernel
theorem instr_671_omitted_sec : internalOmittedSectionFaults instr_671 = [] := by decide +kernel
theorem instr_671_missing_sub : internalMissingSubFaults instr_671 = [] := by decide +kernel
theorem instr_671_omitted_sub : internalOmittedSubFaults instr_671 = [] := by decide +kernel
theorem instr_671_external : externalFaults statuteIndex statuteIndexTree instr_671 = [] := by decide +kernel
theorem instr_671_defrefs : defRefFaults instr_671 = [] := by decide +kernel
theorem instr_671_dup_secs : duplicateSectionKeys instr_671 = [] := by decide +kernel
theorem instr_671_dup_subs : duplicateSubPaths instr_671 = [] := by decide +kernel
theorem instr_671_body_gaps : bodySectionGaps instr_671 = [] := by decide +kernel

-- ACT-XXXI-1958: Pakistan Water and Power Development Authority Act, 1958
def instr_672_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:controlled station", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:land", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:local body", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:power", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:Regulations", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/d/i", .inForce⟩, ⟨"5/d/ii", .inForce⟩, ⟨"5/d/iii", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/expl", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9A", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "10A", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/i/a", .inForce⟩, ⟨"1/i/b", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/ii/b", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/d/i", .inForce⟩, ⟨"2/d/ii", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1A/expl", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"1C", .inForce⟩, ⟨"1D", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .omitted⟩]⟩,
   ⟨"body", "17A", .omitted, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/dd", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩]
def instr_672_defs : List String :=
  ["Authority", "Chairman", "controlled station", "Government", "land", "local body", "Member", "power", "Regulations"]
def instr_672_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 2, "body"⟩, ⟨"body:2", "11", "1/iv", 12, 8, "body"⟩, ⟨"body:8", "8", "2", 7, 1, "body"⟩, ⟨"body:8", "8", "4", 7, 13, "body"⟩, ⟨"body:8", "8", "5/b", 7, 16, "body"⟩, ⟨"body:8", "8", "5/b", 7, 16, "body"⟩, ⟨"body:8", "8", "5/b", 7, 16, "body"⟩, ⟨"body:9", "8", "2", 7, 1, "body"⟩, ⟨"body:9", "8", "4", 7, 13, "body"⟩, ⟨"body:9", "8", "2", 7, 1, "body"⟩, ⟨"body:11", "11", "1/i", 12, 1, "body"⟩, ⟨"body:13", "13", "1", 14, 0, "body"⟩, ⟨"body:14", "14", "1", 15, 0, "body"⟩, ⟨"body:17", "17", "1", 18, 0, "body"⟩, ⟨"body:17", "17", "1", 18, 0, "body"⟩, ⟨"body:17", "17", "1", 18, 0, "body"⟩, ⟨"body:21", "28", "", 30, 0, "body"⟩, ⟨"body:21", "21", "1", 23, 0, "body"⟩, ⟨"body:21", "21", "2", 23, 1, "body"⟩, ⟨"body:22", "8", "5/b", 7, 16, "body"⟩]
def instr_672_externalRefs : List (String × String × Nat) :=
  [("body:12", "ACT-IX-1910", 107), ("body:13", "ACT-I-1894", 5), ("body:17", "Province of West Pakistan (Dissolution) Order, 1970", 962), ("body:17", "ACT-LXX-1973", 150), ("body:17", "West Pakistan Water and Power Development Authority (Amendment) Ordinance, 1979", 962), ("body:17", "Industrial Relations Ordinance, 1969", 962), ("body:19", "ACT-XLV-1860", 399), ("body:23", "ACT-IX-1914", 108), ("body:30", "West Pakistan Water and Power Development Authority Ordinance, 1958", 962)]
def instr_672_defRefs : List (String × String × Nat) :=
  []
def instr_672 : Instr :=
  { code := "ACT-XXXI-1958",
    title := "Pakistan Water and Power Development Authority Act, 1958",
    year := 1958,
    sections := instr_672_sections,
    defs := instr_672_defs,
    internalRefs := instr_672_internalRefs,
    externalRefs := instr_672_externalRefs,
    defRefs := instr_672_defRefs }
theorem instr_672_missing_sec : internalMissingSectionFaults instr_672 = [] := by decide +kernel
theorem instr_672_omitted_sec : internalOmittedSectionFaults instr_672 = [] := by decide +kernel
theorem instr_672_missing_sub : internalMissingSubFaults instr_672 = [("body:2", "11", "1/iv")] := by decide +kernel
theorem instr_672_omitted_sub : internalOmittedSubFaults instr_672 = [] := by decide +kernel
theorem instr_672_external : externalFaults statuteIndex statuteIndexTree instr_672 = [("body:17", "Province of West Pakistan (Dissolution) Order, 1970"), ("body:17", "West Pakistan Water and Power Development Authority (Amendment) Ordinance, 1979"), ("body:17", "Industrial Relations Ordinance, 1969"), ("body:30", "West Pakistan Water and Power Development Authority Ordinance, 1958")] := by decide +kernel
theorem instr_672_defrefs : defRefFaults instr_672 = [] := by decide +kernel
theorem instr_672_dup_secs : duplicateSectionKeys instr_672 = [] := by decide +kernel
theorem instr_672_dup_subs : duplicateSubPaths instr_672 = [] := by decide +kernel
theorem instr_672_body_gaps : bodySectionGaps instr_672 = [] := by decide +kernel

-- ACT-III-1936: Parsi Marriage and Divorce Act, 1936
def instr_673_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:Chief Justice", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:grievous hurt", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:husband", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:marriage", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:Parsi", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:priest", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:wife", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .omitted, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .omitted, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "53", .repealed, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "9", .inForce, []⟩,
   ⟨"sch1", "10", .inForce, []⟩,
   ⟨"sch1", "11", .inForce, []⟩,
   ⟨"sch1", "12", .inForce, []⟩,
   ⟨"sch1", "13", .inForce, []⟩,
   ⟨"sch1", "14", .inForce, []⟩,
   ⟨"sch1", "15", .inForce, []⟩,
   ⟨"sch1", "16", .inForce, []⟩,
   ⟨"sch1", "17", .inForce, []⟩,
   ⟨"sch1", "18", .inForce, []⟩,
   ⟨"sch1", "19", .inForce, []⟩,
   ⟨"sch1", "20", .inForce, []⟩,
   ⟨"sch1", "21", .inForce, []⟩,
   ⟨"sch1", "22", .inForce, []⟩,
   ⟨"sch1", "23", .inForce, []⟩,
   ⟨"sch1", "24", .inForce, []⟩,
   ⟨"sch1", "25", .inForce, []⟩,
   ⟨"sch1", "26", .inForce, []⟩,
   ⟨"sch1", "27", .inForce, []⟩,
   ⟨"sch1", "28", .inForce, []⟩,
   ⟨"sch1", "29", .inForce, []⟩,
   ⟨"sch1", "30", .inForce, []⟩,
   ⟨"sch1", "31", .inForce, []⟩,
   ⟨"sch1", "32", .inForce, []⟩,
   ⟨"sch1", "33", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "9", .inForce, []⟩,
   ⟨"sch1", "10", .inForce, []⟩,
   ⟨"sch1", "11", .inForce, []⟩,
   ⟨"sch1", "12", .inForce, []⟩,
   ⟨"sch1", "13", .inForce, []⟩,
   ⟨"sch1", "14", .inForce, []⟩,
   ⟨"sch1", "15", .inForce, []⟩,
   ⟨"sch1", "16", .inForce, []⟩,
   ⟨"sch1", "17", .inForce, []⟩,
   ⟨"sch1", "18", .inForce, []⟩,
   ⟨"sch1", "19", .inForce, []⟩,
   ⟨"sch1", "20", .inForce, []⟩,
   ⟨"sch1", "21", .inForce, []⟩,
   ⟨"sch1", "22", .inForce, []⟩,
   ⟨"sch1", "23", .inForce, []⟩,
   ⟨"sch1", "24", .inForce, []⟩,
   ⟨"sch1", "25", .inForce, []⟩,
   ⟨"sch1", "26", .inForce, []⟩,
   ⟨"sch1", "27", .inForce, []⟩,
   ⟨"sch1", "28", .inForce, []⟩,
   ⟨"sch1", "29", .inForce, []⟩,
   ⟨"sch1", "30", .inForce, []⟩,
   ⟨"sch1", "31", .inForce, []⟩,
   ⟨"sch1", "32", .inForce, []⟩,
   ⟨"sch1", "33", .inForce, []⟩]
def instr_673_defs : List String :=
  ["Chief Justice", "Court", "grievous hurt", "husband", "marriage", "Parsi", "priest", "wife"]
def instr_673_internalRefs : List InternalRef :=
  [⟨"body:8", "6", "", 5, 0, "body"⟩, ⟨"body:10", "7", "", 6, 0, "body"⟩, ⟨"body:11", "4", "", 3, 2, "body"⟩, ⟨"body:12", "6", "", 5, 0, "body"⟩, ⟨"body:13", "6", "", 5, 0, "body"⟩, ⟨"body:15", "6", "", 5, 0, "body"⟩, ⟨"body:17", "6", "", 5, 0, "body"⟩, ⟨"body:27", "20", "", 19, 0, "body"⟩, ⟨"body:27", "24", "", 23, 2, "body"⟩, ⟨"body:35", "30", "", 29, 0, "body"⟩, ⟨"body:35", "31", "", 30, 0, "body"⟩, ⟨"body:35", "32", "", 31, 12, "body"⟩, ⟨"body:35", "34", "", 33, 0, "body"⟩, ⟨"body:44", "19", "", 18, 0, "body"⟩, ⟨"body:44", "20", "", 19, 0, "body"⟩, ⟨"body:47", "29", "3", 28, 2, "body"⟩]
def instr_673_externalRefs : List (String × String × Nat) :=
  [("body:4", "Parsi Marriage and Divorce Act, 1865", 962), ("body:5", "ACT-XLV-1860", 399), ("body:5", "ACT-XLV-1860", 399), ("body:14", "ACT-XLV-1860", 399), ("body:16", "ACT-XLV-1860", 399), ("body:25", "ACT-XLV-1860", 399), ("body:26", "ACT-XLV-1860", 399), ("body:32", "ACT-XLV-1860", 399), ("body:40", "ACT-V-1908", 165), ("body:40", "Parsi Marriage and Divorce Act, 1865", 962), ("body:45", "ACT-V-1908", 165), ("body:51", "the Constitution", 962), ("body:52", "Parsi Marriage and Divorce Act, 1865", 962)]
def instr_673_defRefs : List (String × String × Nat) :=
  []
def instr_673 : Instr :=
  { code := "ACT-III-1936",
    title := "Parsi Marriage and Divorce Act, 1936",
    year := 1936,
    sections := instr_673_sections,
    defs := instr_673_defs,
    internalRefs := instr_673_internalRefs,
    externalRefs := instr_673_externalRefs,
    defRefs := instr_673_defRefs }
theorem instr_673_missing_sec : internalMissingSectionFaults instr_673 = [] := by decide +kernel
theorem instr_673_omitted_sec : internalOmittedSectionFaults instr_673 = [("body:44", "19")] := by decide +kernel
theorem instr_673_missing_sub : internalMissingSubFaults instr_673 = [] := by decide +kernel
theorem instr_673_omitted_sub : internalOmittedSubFaults instr_673 = [] := by decide +kernel
theorem instr_673_external : externalFaults statuteIndex statuteIndexTree instr_673 = [("body:4", "Parsi Marriage and Divorce Act, 1865"), ("body:40", "Parsi Marriage and Divorce Act, 1865"), ("body:51", "the Constitution"), ("body:52", "Parsi Marriage and Divorce Act, 1865")] := by decide +kernel
theorem instr_673_defrefs : defRefFaults instr_673 = [] := by decide +kernel
theorem instr_673_dup_secs : duplicateSectionKeys instr_673 = ["sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:5", "sch1:6", "sch1:7", "sch1:8", "sch1:9", "sch1:10", "sch1:11", "sch1:12", "sch1:13", "sch1:14", "sch1:15", "sch1:16", "sch1:17", "sch1:18", "sch1:19", "sch1:20", "sch1:21", "sch1:22", "sch1:23", "sch1:24", "sch1:25", "sch1:26", "sch1:27", "sch1:28", "sch1:29", "sch1:30", "sch1:31", "sch1:32", "sch1:33"] := by decide +kernel
theorem instr_673_dup_subs : duplicateSubPaths instr_673 = [] := by decide +kernel
theorem instr_673_body_gaps : bodySectionGaps instr_673 = [] := by decide +kernel

-- ACT-IV-1893: Partition Act, 1893
def instr_674_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩]
def instr_674_defs : List String :=
  []
def instr_674_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:6", "2", "", 1, 0, "body"⟩, ⟨"body:8", "2", "", 1, 0, "body"⟩, ⟨"body:8", "3", "", 2, 3, "body"⟩, ⟨"body:8", "4", "", 3, 2, "body"⟩]
def instr_674_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-V-1908", 165), ("body:8", "ACT-V-1908", 165)]
def instr_674_defRefs : List (String × String × Nat) :=
  []
def instr_674 : Instr :=
  { code := "ACT-IV-1893",
    title := "Partition Act, 1893",
    year := 1893,
    sections := instr_674_sections,
    defs := instr_674_defs,
    internalRefs := instr_674_internalRefs,
    externalRefs := instr_674_externalRefs,
    defRefs := instr_674_defRefs }
theorem instr_674_missing_sec : internalMissingSectionFaults instr_674 = [] := by decide +kernel
theorem instr_674_omitted_sec : internalOmittedSectionFaults instr_674 = [] := by decide +kernel
theorem instr_674_missing_sub : internalMissingSubFaults instr_674 = [] := by decide +kernel
theorem instr_674_omitted_sub : internalOmittedSubFaults instr_674 = [] := by decide +kernel
theorem instr_674_external : externalFaults statuteIndex statuteIndexTree instr_674 = [] := by decide +kernel
theorem instr_674_defrefs : defRefFaults instr_674 = [] := by decide +kernel
theorem instr_674_dup_secs : duplicateSectionKeys instr_674 = [] := by decide +kernel
theorem instr_674_dup_subs : duplicateSubPaths instr_674 = [] := by decide +kernel
theorem instr_674_body_gaps : bodySectionGaps instr_674 = [] := by decide +kernel

-- ACT-IX-1932: Partnership Act, 1932
def instr_675_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:act of a firm", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:business", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "6A", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"3B", .inForce⟩, ⟨"3C", .inForce⟩, ⟨"3C/prov", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, []⟩,
   ⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, []⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "73", .repealed, []⟩]
def instr_675_sections_1 : List Section :=
  [⟨"body", "74", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩]
def instr_675_sections : List Section :=
  instr_675_sections_0 ++ (instr_675_sections_1)
def instr_675_defs : List String :=
  ["act of a firm", "business", "prescribed"]
def instr_675_internalRefs : List InternalRef :=
  [⟨"body:1", "69", "", 69, 8, "body"⟩, ⟨"body:19", "22", "", 22, 0, "body"⟩, ⟨"body:30", "48", "", 48, 6, "body"⟩, ⟨"body:30", "28", "", 28, 2, "body"⟩, ⟨"body:30", "30", "4", 30, 3, "body"⟩, ⟨"body:30", "30", "7", 30, 8, "body"⟩, ⟨"body:30", "30", "8", 30, 11, "body"⟩, ⟨"body:31", "30", "", 30, 16, "body"⟩, ⟨"body:31", "30", "", 30, 16, "body"⟩, ⟨"body:32", "32", "3", 32, 5, "body"⟩, ⟨"body:33", "32", "2", 32, 4, "body"⟩, ⟨"body:33", "32", "3", 32, 5, "body"⟩, ⟨"body:33", "32", "4", 32, 7, "body"⟩, ⟨"body:45", "45", "1", 45, 0, "body"⟩, ⟨"body:50", "16", "a", 16, 0, "body"⟩, ⟨"body:59", "58", "", 58, 13, "body"⟩, ⟨"body:60", "58", "", 58, 13, "body"⟩, ⟨"body:60", "59", "", 59, 0, "body"⟩, ⟨"body:60", "60", "1", 60, 0, "body"⟩, ⟨"body:61", "59", "", 59, 0, "body"⟩, ⟨"body:62", "61", "", 61, 0, "body"⟩, ⟨"body:63", "59", "", 59, 0, "body"⟩, ⟨"body:63", "63", "1", 63, 0, "body"⟩, ⟨"body:69", "56", "", 56, 0, "body"⟩, ⟨"body:69", "69", "1", 69, 0, "body"⟩, ⟨"body:69", "69", "2", 69, 1, "body"⟩, ⟨"body:71", "60", "", 60, 2, "body"⟩, ⟨"body:71", "61", "", 61, 0, "body"⟩, ⟨"body:71", "62", "", 62, 0, "body"⟩, ⟨"body:71", "63", "", 63, 2, "body"⟩, ⟨"body:72", "63", "", 63, 2, "body"⟩]
def instr_675_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IX-1872", 102), ("body:3", "ACT-IX-1872", 102), ("body:6A", "Tribunals Ordinance, 1984", 962), ("body:11", "ACT-IX-1872", 102), ("body:36", "ACT-IX-1872", 102), ("body:44", "ACT-V-1908", 165), ("body:54", "ACT-IX-1872", 102), ("body:55", "ACT-IX-1872", 102), ("body:57", "ACT-XLV-1860", 399), ("body:69", "ACT-V-1920", 169), ("body:69", "Provincial Small Cause Courts Act, 1887", 962)]
def instr_675_defRefs : List (String × String × Nat) :=
  []
def instr_675 : Instr :=
  { code := "ACT-IX-1932",
    title := "Partnership Act, 1932",
    year := 1932,
    sections := instr_675_sections,
    defs := instr_675_defs,
    internalRefs := instr_675_internalRefs,
    externalRefs := instr_675_externalRefs,
    defRefs := instr_675_defRefs }
theorem instr_675_missing_sec : internalMissingSectionFaults instr_675 = [] := by decide +kernel
theorem instr_675_omitted_sec : internalOmittedSectionFaults instr_675 = [] := by decide +kernel
theorem instr_675_missing_sub : internalMissingSubFaults instr_675 = [] := by decide +kernel
theorem instr_675_omitted_sub : internalOmittedSubFaults instr_675 = [] := by decide +kernel
theorem instr_675_external : externalFaults statuteIndex statuteIndexTree instr_675 = [("body:6A", "Tribunals Ordinance, 1984"), ("body:69", "Provincial Small Cause Courts Act, 1887")] := by decide +kernel
theorem instr_675_defrefs : defRefFaults instr_675 = [] := by decide +kernel
theorem instr_675_dup_secs : duplicateSectionKeys instr_675 = [] := by decide +kernel
def instr_675_dup_subs_expected_0 : List (String × String) := []
theorem instr_675_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_675_sections_0, [], [], [], []⟩ = instr_675_dup_subs_expected_0 := by decide +kernel
def instr_675_dup_subs_expected_1 : List (String × String) := []
theorem instr_675_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_675_sections_1, [], [], [], []⟩ = instr_675_dup_subs_expected_1 := by decide +kernel
theorem instr_675_dup_subs : duplicateSubPaths instr_675 = instr_675_dup_subs_expected_0 ++ (instr_675_dup_subs_expected_1) := ((splitDupSub instr_675_sections_0 (instr_675_sections_1)).trans (appEq instr_675_dup_subs_0 instr_675_dup_subs_1))
theorem instr_675_body_gaps : bodySectionGaps instr_675 = [] := by decide +kernel

-- ACT-XX-1974: Passports Act, 1974
def instr_676_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:passport", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .omitted, []⟩]
def instr_676_defs : List String :=
  ["passport", "Prescribed"]
def instr_676_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "", 2, 2, "body"⟩, ⟨"body:4", "3", "", 2, 2, "body"⟩, ⟨"body:4", "4", "1/b", 3, 2, "body"⟩, ⟨"body:5", "3", "", 2, 2, "body"⟩, ⟨"body:5", "3", "", 2, 2, "body"⟩, ⟨"body:6", "6", "1/h", 5, 8, "body"⟩, ⟨"body:7", "3", "", 2, 2, "body"⟩, ⟨"body:7", "5", "2", 4, 1, "body"⟩, ⟨"body:7", "3", "", 2, 2, "body"⟩, ⟨"body:7", "7", "2", 6, 1, "body"⟩, ⟨"body:8", "8", "3", 7, 3, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "2", 7, 1, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "3", 7, 3, "body"⟩, ⟨"body:9", "3", "", 2, 2, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩]
def instr_676_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-V-1898", 164), ("body:6", "ACT-V-1898", 164), ("body:7", "ACT-V-1898", 164), ("body:14", "ORD-XVIII-1979", 846), ("body:14", "ACT-VII-1947", 222), ("body:14", "Pakistan (Control of Entry) Act, 1952", 962)]
def instr_676_defRefs : List (String × String × Nat) :=
  []
def instr_676 : Instr :=
  { code := "ACT-XX-1974",
    title := "Passports Act, 1974",
    year := 1974,
    sections := instr_676_sections,
    defs := instr_676_defs,
    internalRefs := instr_676_internalRefs,
    externalRefs := instr_676_externalRefs,
    defRefs := instr_676_defRefs }
theorem instr_676_missing_sec : internalMissingSectionFaults instr_676 = [] := by decide +kernel
theorem instr_676_omitted_sec : internalOmittedSectionFaults instr_676 = [] := by decide +kernel
theorem instr_676_missing_sub : internalMissingSubFaults instr_676 = [] := by decide +kernel
theorem instr_676_omitted_sub : internalOmittedSubFaults instr_676 = [] := by decide +kernel
theorem instr_676_external : externalFaults statuteIndex statuteIndexTree instr_676 = [("body:14", "Pakistan (Control of Entry) Act, 1952")] := by decide +kernel
theorem instr_676_defrefs : defRefFaults instr_676 = [] := by decide +kernel
theorem instr_676_dup_secs : duplicateSectionKeys instr_676 = [] := by decide +kernel
theorem instr_676_dup_subs : duplicateSubPaths instr_676 = [] := by decide +kernel
theorem instr_676_body_gaps : bodySectionGaps instr_676 = [] := by decide +kernel

-- ORD-LXI-2000: Patents Ordinance, 2000
def instr_677_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:assignee", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Controller", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Convention application", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Convention country", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"f/i", .inForce⟩, ⟨"f/ii", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:exclusive licence", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:invention", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:inventor", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:legal representative", .inForce⟩, ⟨"ka", .inForce⟩, ⟨"def:mail box", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:patent agent", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:patent of addition", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Patent Office", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:person interested", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:process", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:product", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:published", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Register", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2B", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "19", .omitted, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_677_sections_1 : List Section :=
  [⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"l", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"6/ii", .inForce⟩, ⟨"6/iii", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, []⟩,
   ⟨"body", "72", .inForce, []⟩,
   ⟨"body", "73", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, []⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, []⟩,
   ⟨"body", "77", .inForce, []⟩,
   ⟨"body", "78", .inForce, []⟩,
   ⟨"body", "79", .inForce, []⟩,
   ⟨"body", "80", .inForce, []⟩,
   ⟨"body", "81", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "82", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_677_sections_2 : List Section :=
  [⟨"body", "85", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "86", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "87", .inForce, []⟩,
   ⟨"body", "88", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "89", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "90", .inForce, []⟩,
   ⟨"body", "91", .inForce, []⟩,
   ⟨"body", "92", .inForce, []⟩,
   ⟨"body", "93", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "94", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "95", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "96", .inForce, []⟩,
   ⟨"body", "97", .inForce, []⟩,
   ⟨"body", "98", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "99", .inForce, []⟩,
   ⟨"body", "100", .inForce, []⟩,
   ⟨"body", "101", .inForce, []⟩,
   ⟨"body", "103", .inForce, []⟩,
   ⟨"body", "104", .inForce, []⟩,
   ⟨"body", "105", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/xiv", .inForce⟩, ⟨"2/xv", .inForce⟩, ⟨"2/xvi", .inForce⟩, ⟨"2/xvii", .inForce⟩, ⟨"2/xviii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "106", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "107", .inForce, []⟩,
   ⟨"body", "108", .inForce, []⟩]
def instr_677_sections : List Section :=
  instr_677_sections_0 ++ (instr_677_sections_1 ++ (instr_677_sections_2))
def instr_677_defs : List String :=
  ["assignee", "Controller", "Convention application", "Convention country", "exclusive licence", "invention", "inventor", "legal representative", "mail box", "patent agent", "patent of addition", "Patent Office", "person", "person interested", "prescribed", "process", "product", "published", "Register", "rules"]
def instr_677_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 2, "body"⟩, ⟨"body:2", "86", "", 85, 2, "body"⟩, ⟨"body:2", "13", "9", 12, 9, "body"⟩, ⟨"body:2", "39", "", 38, 4, "body"⟩, ⟨"body:2", "4", "", 3, 5, "body"⟩, ⟨"body:2", "54", "", 53, 4, "body"⟩, ⟨"body:7", "7", "3", 6, 7, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "2", 6, 1, "body"⟩, ⟨"body:8", "8", "2", 7, 1, "body"⟩, ⟨"body:9", "8", "", 7, 7, "body"⟩, ⟨"body:13", "15", "", 14, 14, "body"⟩, ⟨"body:14", "14", "4", 13, 3, "body"⟩, ⟨"body:15", "11", "", 10, 3, "body"⟩, ⟨"body:16", "1", "3", 0, 2, "body"⟩, ⟨"body:17", "16", "", 15, 6, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:23", "23", "2", 22, 6, "body"⟩, ⟨"body:24", "21", "", 20, 0, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:25", "58", "", 57, 23, "body"⟩, ⟨"body:25", "25", "4/a", 24, 4, "body"⟩, ⟨"body:25", "25", "2", 24, 1, "body"⟩, ⟨"body:25", "25", "4/e", 24, 8, "body"⟩, ⟨"body:25", "25", "4/a", 24, 4, "body"⟩, ⟨"body:25", "25", "4/d", 24, 7, "body"⟩, ⟨"body:25", "25", "4/d", 24, 7, "body"⟩, ⟨"body:26", "25", "", 24, 13, "body"⟩, ⟨"body:26", "26", "1", 25, 0, "body"⟩, ⟨"body:27", "27", "2", 26, 1, "body"⟩, ⟨"body:30", "59", "", 58, 13, "body"⟩, ⟨"body:30", "13", "9", 12, 9, "body"⟩, ⟨"body:30", "30", "4", 29, 5, "body"⟩, ⟨"body:30", "30", "2", 29, 3, "body"⟩, ⟨"body:30", "30", "4", 29, 5, "body"⟩, ⟨"body:30", "30", "5/d", 29, 12, "body"⟩, ⟨"body:32", "31", "", 30, 0, "body"⟩, ⟨"body:33", "23", "1/a", 22, 1, "body"⟩, ⟨"body:33", "46", "", 45, 3, "body"⟩, ⟨"body:33", "47", "", 46, 5, "body"⟩, ⟨"body:33", "23", "1/a", 22, 1, "body"⟩, ⟨"body:34", "35", "", 34, 6, "body"⟩, ⟨"body:34", "35", "", 34, 6, "body"⟩, ⟨"body:34", "34", "1", 33, 0, "body"⟩, ⟨"body:34", "34", "2", 33, 1, "body"⟩, ⟨"body:35", "39", "", 38, 4, "body"⟩, ⟨"body:35", "35", "1", 34, 0, "body"⟩, ⟨"body:35", "35", "2", 34, 1, "body"⟩, ⟨"body:36", "36", "1", 35, 0, "body"⟩, ⟨"body:37", "37", "1", 36, 0, "body"⟩, ⟨"body:40", "40", "1", 39, 0, "body"⟩, ⟨"body:45", "45", "5", 44, 6, "body"⟩, ⟨"body:46", "46", "1", 45, 0, "body"⟩, ⟨"body:47", "47", "1", 46, 0, "body"⟩, ⟨"body:48", "48", "c", 47, 2, "body"⟩, ⟨"body:49", "49", "1", 48, 0, "body"⟩, ⟨"body:51", "51", "1", 50, 0, "body"⟩, ⟨"body:51", "51", "2", 50, 1, "body"⟩, ⟨"body:51", "51", "4", 50, 3, "body"⟩, ⟨"body:55", "55", "1", 54, 0, "body"⟩, ⟨"body:57", "55", "", 54, 7, "body"⟩, ⟨"body:57", "54", "3", 53, 2, "body"⟩, ⟨"body:58", "30", "", 29, 15, "body"⟩, ⟨"body:58", "59", "", 58, 13, "body"⟩, ⟨"body:58", "58", "2", 57, 5, "body"⟩, ⟨"body:58", "58", "2", 57, 5, "body"⟩, ⟨"body:58", "58", "1", 57, 0, "body"⟩, ⟨"body:58", "58", "1/ii", 57, 2, "body"⟩, ⟨"body:58", "58", "1/i", 57, 1, "body"⟩, ⟨"body:58", "58", "10", 57, 20, "body"⟩, ⟨"body:58", "58", "1", 57, 0, "body"⟩, ⟨"body:58", "58", "2", 57, 5, "body"⟩, ⟨"body:58", "58", "3", 57, 6, "body"⟩, ⟨"body:58", "58", "4", 57, 7, "body"⟩, ⟨"body:58", "58", "5", 57, 12, "body"⟩, ⟨"body:58", "58", "6", 57, 13, "body"⟩, ⟨"body:58", "58", "7", 57, 17, "body"⟩, ⟨"body:58", "58", "8", 57, 18, "body"⟩, ⟨"body:58", "58", "9", 57, 19, "body"⟩, ⟨"body:59", "58", "2", 57, 5, "body"⟩, ⟨"body:59", "58", "3", 57, 6, "body"⟩, ⟨"body:59", "58", "4", 57, 7, "body"⟩, ⟨"body:59", "58", "5", 57, 12, "body"⟩, ⟨"body:59", "58", "6", 57, 13, "body"⟩, ⟨"body:59", "58", "7", 57, 17, "body"⟩, ⟨"body:59", "58", "8", 57, 18, "body"⟩, ⟨"body:59", "58", "9", 57, 19, "body"⟩, ⟨"body:59", "58", "10", 57, 20, "body"⟩, ⟨"body:59", "59", "1", 58, 0, "body"⟩, ⟨"body:59", "59", "5", 58, 7, "body"⟩, ⟨"body:59", "59", "5", 58, 7, "body"⟩, ⟨"body:59", "59", "3", 58, 2, "body"⟩, ⟨"body:59", "59", "5", 58, 7, "body"⟩, ⟨"body:59", "59", "6", 58, 8, "body"⟩, ⟨"body:61", "61", "2/d", 60, 10, "body"⟩, ⟨"body:61", "61", "2/a", 60, 5, "body"⟩, ⟨"body:61", "61", "2/b", 60, 8, "body"⟩, ⟨"body:63", "63", "2", 62, 2, "body"⟩, ⟨"body:66", "66", "2", 65, 1, "body"⟩, ⟨"body:66", "66", "1", 65, 0, "body"⟩, ⟨"body:66", "66", "1", 65, 0, "body"⟩, ⟨"body:68", "68", "1", 67, 0, "body"⟩, ⟨"body:69", "69", "1", 68, 0, "body"⟩, ⟨"body:71", "25", "", 24, 13, "body"⟩, ⟨"body:71", "26", "", 25, 4, "body"⟩, ⟨"body:75", "75", "1", 74, 0, "body"⟩, ⟨"body:76", "20", "", 19, 6, "body"⟩, ⟨"body:77", "82", "", 81, 6, "body"⟩, ⟨"body:81", "81", "2", 80, 1, "body"⟩, ⟨"body:84", "77", "", 76, 0, "body"⟩, ⟨"body:86", "86", "1", 85, 0, "body"⟩, ⟨"body:87", "88", "", 87, 3, "body"⟩, ⟨"body:88", "88", "1", 87, 0, "body"⟩, ⟨"body:93", "93", "1", 92, 0, "body"⟩, ⟨"body:93", "93", "1", 92, 0, "body"⟩, ⟨"body:93", "93", "2", 92, 1, "body"⟩, ⟨"body:98", "60", "", 59, 3, "body"⟩, ⟨"body:98", "98", "1", 97, 0, "body"⟩, ⟨"body:98", "98", "2", 97, 1, "body"⟩, ⟨"body:105", "68", "", 67, 2, "body"⟩, ⟨"body:105", "7", "4", 6, 8, "body"⟩]
def instr_677_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1908", 165), ("body:4", "Patents and Designs Act, 1911", 962), ("body:50", "ACT-V-1908", 165), ("body:54", "Patents and Designs Act, 1911", 962), ("body:106", "Patents and Designs Act, 1911", 962), ("body:106", "Patents and Designs Act, 1911", 962), ("body:106", "Patents and Designs Act, 1911", 962)]
def instr_677_defRefs : List (String × String × Nat) :=
  [("body:74", "Patent Office", 11), ("body:74", "Patent Office", 11)]
def instr_677 : Instr :=
  { code := "ORD-LXI-2000",
    title := "Patents Ordinance, 2000",
    year := 2000,
    sections := instr_677_sections,
    defs := instr_677_defs,
    internalRefs := instr_677_internalRefs,
    externalRefs := instr_677_externalRefs,
    defRefs := instr_677_defRefs }
theorem instr_677_missing_sec : internalMissingSectionFaults instr_677 = [] := by decide +kernel
theorem instr_677_omitted_sec : internalOmittedSectionFaults instr_677 = [] := by decide +kernel
theorem instr_677_missing_sub : internalMissingSubFaults instr_677 = [] := by decide +kernel
theorem instr_677_omitted_sub : internalOmittedSubFaults instr_677 = [] := by decide +kernel
theorem instr_677_external : externalFaults statuteIndex statuteIndexTree instr_677 = [("body:4", "Patents and Designs Act, 1911"), ("body:54", "Patents and Designs Act, 1911"), ("body:106", "Patents and Designs Act, 1911"), ("body:106", "Patents and Designs Act, 1911"), ("body:106", "Patents and Designs Act, 1911")] := by decide +kernel
theorem instr_677_defrefs : defRefFaults instr_677 = [] := by decide +kernel
theorem instr_677_dup_secs : duplicateSectionKeys instr_677 = [] := by decide +kernel
def instr_677_dup_subs_expected_0 : List (String × String) := []
theorem instr_677_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_677_sections_0, [], [], [], []⟩ = instr_677_dup_subs_expected_0 := by decide +kernel
def instr_677_dup_subs_expected_1 : List (String × String) := []
theorem instr_677_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_677_sections_1, [], [], [], []⟩ = instr_677_dup_subs_expected_1 := by decide +kernel
def instr_677_dup_subs_expected_2 : List (String × String) := []
theorem instr_677_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_677_sections_2, [], [], [], []⟩ = instr_677_dup_subs_expected_2 := by decide +kernel
theorem instr_677_dup_subs : duplicateSubPaths instr_677 = instr_677_dup_subs_expected_0 ++ (instr_677_dup_subs_expected_1 ++ (instr_677_dup_subs_expected_2)) := ((splitDupSub instr_677_sections_0 (instr_677_sections_1 ++ (instr_677_sections_2))).trans (appEq instr_677_dup_subs_0 ((splitDupSub instr_677_sections_1 (instr_677_sections_2)).trans (appEq instr_677_dup_subs_1 instr_677_dup_subs_2))))
theorem instr_677_body_gaps : bodySectionGaps instr_677 = [102] := by decide +kernel

-- ACT-XXXI-1973: Pay-As-You-Earn Scheme Act, 1973
def instr_678_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Scheme", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .omitted, []⟩]
def instr_678_defs : List String :=
  ["Prescribed", "Scheme"]
def instr_678_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 2, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "2/b", 3, 3, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩]
def instr_678_externalRefs : List (String × String × Nat) :=
  []
def instr_678_defRefs : List (String × String × Nat) :=
  []
def instr_678 : Instr :=
  { code := "ACT-XXXI-1973",
    title := "Pay-As-You-Earn Scheme Act, 1973",
    year := 1973,
    sections := instr_678_sections,
    defs := instr_678_defs,
    internalRefs := instr_678_internalRefs,
    externalRefs := instr_678_externalRefs,
    defRefs := instr_678_defRefs }
theorem instr_678_missing_sec : internalMissingSectionFaults instr_678 = [] := by decide +kernel
theorem instr_678_omitted_sec : internalOmittedSectionFaults instr_678 = [] := by decide +kernel
theorem instr_678_missing_sub : internalMissingSubFaults instr_678 = [] := by decide +kernel
theorem instr_678_omitted_sub : internalOmittedSubFaults instr_678 = [] := by decide +kernel
theorem instr_678_external : externalFaults statuteIndex statuteIndexTree instr_678 = [] := by decide +kernel
theorem instr_678_defrefs : defRefFaults instr_678 = [] := by decide +kernel
theorem instr_678_dup_secs : duplicateSectionKeys instr_678 = [] := by decide +kernel
theorem instr_678_dup_subs : duplicateSubPaths instr_678 = [] := by decide +kernel
theorem instr_678_body_gaps : bodySectionGaps instr_678 = [] := by decide +kernel

-- ACT-IV-1936: Payment of Wages Act, 1936
def instr_679_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:commercial establishment", .inForce⟩, ⟨"ia", .inForce⟩, ⟨"def:factory", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:industrial establishment", .inForce⟩, ⟨"ii/a", .inForce⟩, ⟨"ii/b", .inForce⟩, ⟨"ii/c", .inForce⟩, ⟨"ii/d", .inForce⟩, ⟨"ii/e", .inForce⟩, ⟨"ii/f", .inForce⟩, ⟨"ii/g", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:plantation", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:wages", .inForce⟩, ⟨"vi/a", .inForce⟩, ⟨"vi/b", .inForce⟩, ⟨"vi/c", .inForce⟩, ⟨"vi/d", .inForce⟩, ⟨"vi/e", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/expl", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .omitted, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/k", .inForce⟩, ⟨"3/l", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def instr_679_defs : List String :=
  ["commercial establishment", "factory", "industrial establishment", "plantation", "prescribed", "wages"]
def instr_679_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "", 2, 4, "body"⟩, ⟨"body:8", "3", "", 2, 4, "body"⟩, ⟨"body:8", "8", "2", 7, 1, "body"⟩, ⟨"body:9", "7", "2/b", 6, 4, "body"⟩, ⟨"body:10", "7", "2/c", 6, 5, "body"⟩, ⟨"body:10", "3", "", 2, 4, "body"⟩, ⟨"body:11", "7", "2/d", 6, 6, "body"⟩, ⟨"body:11", "7", "2/e", 6, 7, "body"⟩, ⟨"body:12", "7", "2/f", 6, 9, "body"⟩, ⟨"body:13", "7", "2/j", 6, 13, "body"⟩, ⟨"body:13", "7", "2/k", 6, 14, "body"⟩, ⟨"body:15", "3", "", 2, 4, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:15", "15", "3", 14, 3, "body"⟩, ⟨"body:15", "15", "2", 14, 1, "body"⟩, ⟨"body:16", "5", "", 4, 6, "body"⟩, ⟨"body:16", "15", "", 14, 12, "body"⟩, ⟨"body:16", "15", "3", 14, 3, "body"⟩, ⟨"body:16", "15", "", 14, 12, "body"⟩, ⟨"body:16", "16", "2", 15, 1, "body"⟩, ⟨"body:17", "15", "3", 14, 3, "body"⟩, ⟨"body:17", "15", "4", 14, 8, "body"⟩, ⟨"body:17", "15", "4", 14, 8, "body"⟩, ⟨"body:18", "15", "1", 14, 0, "body"⟩, ⟨"body:19", "15", "", 14, 12, "body"⟩, ⟨"body:19", "17", "", 16, 7, "body"⟩, ⟨"body:19", "3", "", 2, 4, "body"⟩, ⟨"body:19", "15", "", 14, 12, "body"⟩, ⟨"body:19", "17", "", 16, 7, "body"⟩, ⟨"body:20", "5", "", 4, 6, "body"⟩, ⟨"body:20", "7", "", 6, 15, "body"⟩, ⟨"body:20", "13", "", 12, 0, "body"⟩, ⟨"body:20", "4", "", 3, 2, "body"⟩, ⟨"body:20", "6", "", 5, 0, "body"⟩, ⟨"body:20", "25", "", 24, 0, "body"⟩, ⟨"body:21", "20", "1", 19, 0, "body"⟩, ⟨"body:21", "15", "", 14, 12, "body"⟩, ⟨"body:21", "20", "1", 19, 0, "body"⟩, ⟨"body:21", "15", "", 14, 12, "body"⟩, ⟨"body:21", "4", "", 3, 2, "body"⟩, ⟨"body:21", "6", "", 5, 0, "body"⟩, ⟨"body:21", "26", "", 25, 17, "body"⟩, ⟨"body:21", "20", "1", 19, 0, "body"⟩, ⟨"body:21", "15", "", 14, 12, "body"⟩, ⟨"body:22", "15", "", 14, 12, "body"⟩, ⟨"body:22", "17", "", 16, 7, "body"⟩, ⟨"body:22", "15", "", 14, 12, "body"⟩, ⟨"body:22", "15", "", 14, 12, "body"⟩, ⟨"body:22", "15", "", 14, 12, "body"⟩, ⟨"body:26", "15", "", 14, 12, "body"⟩, ⟨"body:26", "17", "", 16, 7, "body"⟩, ⟨"body:26", "8", "1", 7, 0, "body"⟩, ⟨"body:26", "8", "", 7, 9, "body"⟩, ⟨"body:26", "10", "", 9, 2, "body"⟩, ⟨"body:26", "9", "2", 8, 1, "body"⟩, ⟨"body:26", "12", "b", 11, 1, "body"⟩, ⟨"body:26", "25", "", 24, 0, "body"⟩, ⟨"body:26", "26", "2", 25, 1, "body"⟩]
def instr_679_externalRefs : List (String × String × Nat) :=
  [("body:2", "West Pakistan Industrial and Commercial (Standing Orders) Ordinance, 1968", 962), ("body:2", "ACT-XXV-1934", 550), ("body:2", "ACT-IX-1890", 104), ("body:3", "ACT-XXV-1934", 550), ("body:7", "ACT-IX-1890", 104), ("body:7", "ACT-XIX-1925", 359), ("body:7", "Income Tax Ordinance, 1979", 962), ("body:14", "ACT-XXV-1934", 550), ("body:14", "ACT-XLV-1860", 399), ("body:17", "Industrial Relations Ordinance, 1969", 962), ("body:17", "Labour Laws (Amendment) Act, 1975", 962), ("body:18", "ACT-V-1908", 165), ("body:18", "ACT-V-1898", 164), ("body:26", "ACT-X-1897", 260)]
def instr_679_defRefs : List (String × String × Nat) :=
  []
def instr_679 : Instr :=
  { code := "ACT-IV-1936",
    title := "Payment of Wages Act, 1936",
    year := 1936,
    sections := instr_679_sections,
    defs := instr_679_defs,
    internalRefs := instr_679_internalRefs,
    externalRefs := instr_679_externalRefs,
    defRefs := instr_679_defRefs }
theorem instr_679_missing_sec : internalMissingSectionFaults instr_679 = [] := by decide +kernel
theorem instr_679_omitted_sec : internalOmittedSectionFaults instr_679 = [] := by decide +kernel
theorem instr_679_missing_sub : internalMissingSubFaults instr_679 = [] := by decide +kernel
theorem instr_679_omitted_sub : internalOmittedSubFaults instr_679 = [] := by decide +kernel
theorem instr_679_external : externalFaults statuteIndex statuteIndexTree instr_679 = [("body:2", "West Pakistan Industrial and Commercial (Standing Orders) Ordinance, 1968"), ("body:7", "Income Tax Ordinance, 1979"), ("body:17", "Industrial Relations Ordinance, 1969"), ("body:17", "Labour Laws (Amendment) Act, 1975")] := by decide +kernel
theorem instr_679_defrefs : defRefFaults instr_679 = [] := by decide +kernel
theorem instr_679_dup_secs : duplicateSectionKeys instr_679 = [] := by decide +kernel
theorem instr_679_dup_subs : duplicateSubPaths instr_679 = [] := by decide +kernel
theorem instr_679_body_gaps : bodySectionGaps instr_679 = [] := by decide +kernel

-- ACT-IV-2007-3: Payment Systems and Electronic Fund Transfers Act, 2007
def instr_680_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Accepted Card", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Access Code", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Account", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Authorized", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Authorized Party", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Bank", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Book Entry Government Securities", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Business Day", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Card", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Cheque in the Electronic Form", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Clearing House", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Consumer", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Debit Instrument", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Designated Payment Instrument", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Designated Payment System", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Electronic Fund or Electronic Money", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Electronic Fund Transfer", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:Electronic Money Institution", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Electronic Payment System", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:Electronic Terminal", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Financial Institution", .inForce⟩, ⟨"y", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"z", .inForce⟩, ⟨"def:Netting", .inForce⟩, ⟨"za", .inForce⟩, ⟨"def:Operator", .inForce⟩, ⟨"zb", .inForce⟩, ⟨"def:Participant", .inForce⟩, ⟨"zc", .inForce⟩, ⟨"def:Payment Instrument", .inForce⟩, ⟨"zd", .inForce⟩, ⟨"ze", .inForce⟩, ⟨"def:Person", .inForce⟩, ⟨"zf", .inForce⟩, ⟨"def:Preauthorized Electronic Fund Transfer", .inForce⟩, ⟨"zg", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"zh", .inForce⟩, ⟨"def:Real Time Gross Settlement System", .inForce⟩, ⟨"zi", .inForce⟩, ⟨"def:Service Provider", .inForce⟩, ⟨"zj", .inForce⟩, ⟨"def:State Bank", .inForce⟩, ⟨"zk", .inForce⟩, ⟨"def:Systemic Risk", .inForce⟩, ⟨"zl", .inForce⟩, ⟨"def:Truncated Cheque", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"3/vi", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/ii", .inForce⟩, ⟨"5/iii", .inForce⟩, ⟨"5/iv", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩]
def instr_680_sections_1 : List Section :=
  [⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"i", .inForce⟩, ⟨"i/a", .inForce⟩, ⟨"i/b", .inForce⟩, ⟨"i/c", .inForce⟩, ⟨"i/d", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, [⟨"s", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"6/expl", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/prov", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, []⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, []⟩,
   ⟨"body", "69", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/i/a", .inForce⟩, ⟨"1/i/b", .inForce⟩, ⟨"1/ii", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_680_sections : List Section :=
  instr_680_sections_0 ++ (instr_680_sections_1)
def instr_680_defs : List String :=
  ["Accepted Card", "Access Code", "Account", "Authorized", "Authorized Party", "Bank", "Book Entry Government Securities", "Business Day", "Card", "Cheque in the Electronic Form", "Clearing House", "Consumer", "Debit Instrument", "Designated Payment Instrument", "Designated Payment System", "Electronic Fund or Electronic Money", "Electronic Fund Transfer", "Electronic Money Institution", "Electronic Payment System", "Electronic Terminal", "Financial Institution", "Government", "Netting", "Operator", "Participant", "Payment Instrument", "Person", "Preauthorized Electronic Fund Transfer", "Prescribed", "Real Time Gross Settlement System", "Service Provider", "State Bank", "Systemic Risk", "Truncated Cheque"]
def instr_680_internalRefs : List InternalRef :=
  [⟨"body:2", "12", "", 11, 4, "body"⟩, ⟨"body:2", "4", "", 3, 2, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:9", "8", "", 7, 4, "body"⟩, ⟨"body:12", "13", "", 12, 9, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "3", 16, 2, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:26", "29", "", 28, 6, "body"⟩, ⟨"body:28", "26", "", 25, 0, "body"⟩, ⟨"body:29", "3", "", 2, 13, "body"⟩, ⟨"body:29", "29", "2", 28, 3, "body"⟩, ⟨"body:29", "29", "3", 28, 4, "body"⟩, ⟨"body:29", "29", "1", 28, 0, "body"⟩, ⟨"body:29", "29", "1", 28, 0, "body"⟩, ⟨"body:29", "29", "1", 28, 0, "body"⟩, ⟨"body:29", "29", "2", 28, 3, "body"⟩, ⟨"body:29", "29", "3", 28, 4, "body"⟩, ⟨"body:30", "29", "", 28, 6, "body"⟩, ⟨"body:30", "36", "", 35, 10, "body"⟩, ⟨"body:31", "29", "1", 28, 0, "body"⟩, ⟨"body:31", "31", "1", 30, 0, "body"⟩, ⟨"body:34", "31", "", 30, 2, "body"⟩, ⟨"body:34", "32", "", 31, 6, "body"⟩, ⟨"body:36", "37", "", 36, 1, "body"⟩, ⟨"body:36", "36", "2", 35, 7, "body"⟩, ⟨"body:36", "36", "3", 35, 8, "body"⟩, ⟨"body:39", "50", "", 49, 0, "body"⟩, ⟨"body:39", "37", "", 36, 1, "body"⟩, ⟨"body:39", "39", "2", 38, 1, "body"⟩, ⟨"body:39", "39", "3", 38, 2, "body"⟩, ⟨"body:39", "39", "1", 38, 0, "body"⟩, ⟨"body:39", "39", "1", 38, 0, "body"⟩, ⟨"body:43", "44", "", 43, 2, "body"⟩, ⟨"body:44", "43", "i", 42, 0, "body"⟩, ⟨"body:44", "43", "ii", 42, 5, "body"⟩, ⟨"body:45", "43", "i", 42, 0, "body"⟩, ⟨"body:45", "43", "ii", 42, 5, "body"⟩, ⟨"body:47", "46", "", 45, 0, "body"⟩, ⟨"body:51", "50", "", 49, 0, "body"⟩, ⟨"body:52", "50", "", 49, 0, "body"⟩, ⟨"body:52", "50", "", 49, 0, "body"⟩, ⟨"body:52", "52", "1", 51, 0, "body"⟩, ⟨"body:53", "39", "", 38, 3, "body"⟩, ⟨"body:60", "60", "2", 59, 4, "body"⟩, ⟨"body:69", "24", "", 23, 2, "body"⟩, ⟨"body:69", "69", "1", 68, 0, "body"⟩, ⟨"body:69", "69", "2", 68, 1, "body"⟩, ⟨"body:72", "72", "1", 71, 0, "body"⟩, ⟨"body:74", "74", "1", 73, 0, "body"⟩]
def instr_680_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LVII-1962", 726), ("body:2", "ORD-LI-2002", 712), ("body:2", "ORD-XLVI-2001", 832), ("body:2", "ACT-XXVI-1881", 561), ("body:2", "ACT-XXXIII-1956", 617), ("body:7", "ORD-LI-2002", 712), ("body:17", "ACT-XXVI-1881", 561), ("body:62", "ACT-V-1898", 164), ("body:62", "ACT-V-1898", 164), ("body:62", "ACT-V-1898", 164), ("body:63", "ACT-V-1898", 164), ("body:65", "ACT-V-1898", 164), ("body:66", "ACT-V-1898", 164)]
def instr_680_defRefs : List (String × String × Nat) :=
  []
def instr_680 : Instr :=
  { code := "ACT-IV-2007-3",
    title := "Payment Systems and Electronic Fund Transfers Act, 2007",
    year := 2007,
    sections := instr_680_sections,
    defs := instr_680_defs,
    internalRefs := instr_680_internalRefs,
    externalRefs := instr_680_externalRefs,
    defRefs := instr_680_defRefs }
theorem instr_680_missing_sec : internalMissingSectionFaults instr_680 = [] := by decide +kernel
theorem instr_680_omitted_sec : internalOmittedSectionFaults instr_680 = [] := by decide +kernel
theorem instr_680_missing_sub : internalMissingSubFaults instr_680 = [("body:60", "60", "2")] := by decide +kernel
theorem instr_680_omitted_sub : internalOmittedSubFaults instr_680 = [] := by decide +kernel
theorem instr_680_external : externalFaults statuteIndex statuteIndexTree instr_680 = [] := by decide +kernel
theorem instr_680_defrefs : defRefFaults instr_680 = [] := by decide +kernel
theorem instr_680_dup_secs : duplicateSectionKeys instr_680 = [] := by decide +kernel
def instr_680_dup_subs_expected_0 : List (String × String) := []
theorem instr_680_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_680_sections_0, [], [], [], []⟩ = instr_680_dup_subs_expected_0 := by decide +kernel
def instr_680_dup_subs_expected_1 : List (String × String) := [("body:43", "ii")]
theorem instr_680_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_680_sections_1, [], [], [], []⟩ = instr_680_dup_subs_expected_1 := by decide +kernel
theorem instr_680_dup_subs : duplicateSubPaths instr_680 = instr_680_dup_subs_expected_0 ++ (instr_680_dup_subs_expected_1) := ((splitDupSub instr_680_sections_0 (instr_680_sections_1)).trans (appEq instr_680_dup_subs_0 instr_680_dup_subs_1))
theorem instr_680_body_gaps : bodySectionGaps instr_680 = [] := by decide +kernel

-- ACT-XIX-2024: Peaceful Assembly and Public Order Act, 2024
def instr_681_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Assembly", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authorized member", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chief Commissioner", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:District Magistrate", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Designated area", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Event Coordinator", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Organization", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Regulation", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/g/i", .inForce⟩, ⟨"2/g/ii", .inForce⟩, ⟨"2/g/iii", .inForce⟩, ⟨"2/g/iv", .inForce⟩, ⟨"2/g/v", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩]
def instr_681_defs : List String :=
  ["Assembly", "Authorized member", "Chief Commissioner", "Code", "District Magistrate", "Designated area", "Event Coordinator", "Government", "Organization", "Prescribed", "Regulation", "Rules"]
def instr_681_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩]
def instr_681_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164)]
def instr_681_defRefs : List (String × String × Nat) :=
  []
def instr_681 : Instr :=
  { code := "ACT-XIX-2024",
    title := "Peaceful Assembly and Public Order Act, 2024",
    year := 2024,
    sections := instr_681_sections,
    defs := instr_681_defs,
    internalRefs := instr_681_internalRefs,
    externalRefs := instr_681_externalRefs,
    defRefs := instr_681_defRefs }
theorem instr_681_missing_sec : internalMissingSectionFaults instr_681 = [] := by decide +kernel
theorem instr_681_omitted_sec : internalOmittedSectionFaults instr_681 = [] := by decide +kernel
theorem instr_681_missing_sub : internalMissingSubFaults instr_681 = [] := by decide +kernel
theorem instr_681_omitted_sub : internalOmittedSubFaults instr_681 = [] := by decide +kernel
theorem instr_681_external : externalFaults statuteIndex statuteIndexTree instr_681 = [] := by decide +kernel
theorem instr_681_defrefs : defRefFaults instr_681 = [] := by decide +kernel
theorem instr_681_dup_secs : duplicateSectionKeys instr_681 = [] := by decide +kernel
theorem instr_681_dup_subs : duplicateSubPaths instr_681 = [] := by decide +kernel
theorem instr_681_body_gaps : bodySectionGaps instr_681 = [] := by decide +kernel

-- ACT-XXIII-1871: Pensions Act, 1871
def instr_682_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, [⟨"def:grant of money or land revenue", .inForce⟩]⟩,
   ⟨"body", "3A", .inForce, [⟨"def:the appropriate Government'", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩]
def instr_682_defs : List String :=
  ["grant of money or land revenue", "the appropriate Government'"]
def instr_682_internalRefs : List InternalRef :=
  [⟨"body:7", "4", "", 4, 0, "body"⟩, ⟨"body:7", "6", "", 6, 0, "body"⟩, ⟨"body:9", "4", "", 4, 0, "body"⟩, ⟨"body:9", "8", "", 8, 0, "body"⟩, ⟨"body:12", "11", "", 11, 0, "body"⟩]
def instr_682_externalRefs : List (String × String × Nat) :=
  []
def instr_682_defRefs : List (String × String × Nat) :=
  []
def instr_682 : Instr :=
  { code := "ACT-XXIII-1871",
    title := "Pensions Act, 1871",
    year := 1871,
    sections := instr_682_sections,
    defs := instr_682_defs,
    internalRefs := instr_682_internalRefs,
    externalRefs := instr_682_externalRefs,
    defRefs := instr_682_defRefs }
theorem instr_682_missing_sec : internalMissingSectionFaults instr_682 = [] := by decide +kernel
theorem instr_682_omitted_sec : internalOmittedSectionFaults instr_682 = [] := by decide +kernel
theorem instr_682_missing_sub : internalMissingSubFaults instr_682 = [] := by decide +kernel
theorem instr_682_omitted_sub : internalOmittedSubFaults instr_682 = [] := by decide +kernel
theorem instr_682_external : externalFaults statuteIndex statuteIndexTree instr_682 = [] := by decide +kernel
theorem instr_682_defrefs : defRefFaults instr_682 = [] := by decide +kernel
theorem instr_682_dup_secs : duplicateSectionKeys instr_682 = [] := by decide +kernel
theorem instr_682_dup_subs : duplicateSubPaths instr_682 = [] := by decide +kernel
theorem instr_682_body_gaps : bodySectionGaps instr_682 = [] := by decide +kernel

-- ACT-XXX-1934: Petroleum Act, 1934
def instr_683_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:petroleum", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:petroleum class A", .inForce⟩, ⟨"ba", .inForce⟩, ⟨"def:petroleum class B", .inForce⟩, ⟨"bb", .inForce⟩, ⟨"def:petroleum class C", .inForce⟩, ⟨"bc", .inForce⟩, ⟨"def:excluded petroleum", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:to transport", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:motor conveyance", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:illegal sale of petroleum", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:oil marketing company", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"kk", .inForce⟩, ⟨"l", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .omitted⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"3B", .inForce⟩, ⟨"3B/prov", .inForce⟩, ⟨"3C", .inForce⟩, ⟨"3D", .inForce⟩, ⟨"3E", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩]
def instr_683_defs : List String :=
  ["petroleum", "petroleum class A", "petroleum class B", "petroleum class C", "excluded petroleum", "to transport", "motor conveyance", "prescribed", "illegal sale of petroleum", "oil marketing company"]
def instr_683_internalRefs : List InternalRef :=
  [⟨"body:3", "4", "", 3, 12, "body"⟩, ⟨"body:3", "4", "", 3, 12, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩, ⟨"body:9", "8", "2", 7, 1, "body"⟩, ⟨"body:9", "9", "1/a", 8, 1, "body"⟩, ⟨"body:9", "9", "1/b", 8, 2, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:15", "21", "", 20, 10, "body"⟩, ⟨"body:16", "15", "", 14, 3, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:18", "16", "", 15, 5, "body"⟩, ⟨"body:18", "21", "", 20, 10, "body"⟩, ⟨"body:20", "14", "", 13, 4, "body"⟩, ⟨"body:20", "19", "", 18, 3, "body"⟩, ⟨"body:21", "20", "", 19, 3, "body"⟩, ⟨"body:22", "21", "", 20, 10, "body"⟩, ⟨"body:23", "4", "", 3, 12, "body"⟩, ⟨"body:23", "5", "", 4, 4, "body"⟩, ⟨"body:23", "4", "", 3, 12, "body"⟩, ⟨"body:23", "13", "", 12, 2, "body"⟩, ⟨"body:23", "14", "", 13, 4, "body"⟩, ⟨"body:23", "27", "", 26, 0, "body"⟩, ⟨"body:23", "4", "", 3, 12, "body"⟩, ⟨"body:23", "4", "", 3, 12, "body"⟩, ⟨"body:23", "4", "", 3, 12, "body"⟩, ⟨"body:23", "23", "1", 22, 0, "body"⟩, ⟨"body:23", "23", "3/a", 22, 9, "body"⟩, ⟨"body:24", "23", "1/a", 22, 1, "body"⟩, ⟨"body:24", "23", "1/b", 22, 2, "body"⟩, ⟨"body:24", "23", "1/c", 22, 3, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:26", "26", "2", 25, 1, "body"⟩, ⟨"body:28", "28", "1", 27, 0, "body"⟩, ⟨"body:30", "30", "1", 29, 0, "body"⟩]
def instr_683_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1923", 82), ("body:10", "ACT-IX-1890", 104), ("body:23", "ACT-IV-1969", 87), ("body:23", "ACT-IV-1969", 87), ("body:26", "ACT-V-1898", 164), ("body:28", "ACT-V-1898", 164)]
def instr_683_defRefs : List (String × String × Nat) :=
  []
def instr_683 : Instr :=
  { code := "ACT-XXX-1934",
    title := "Petroleum Act, 1934",
    year := 1934,
    sections := instr_683_sections,
    defs := instr_683_defs,
    internalRefs := instr_683_internalRefs,
    externalRefs := instr_683_externalRefs,
    defRefs := instr_683_defRefs }
theorem instr_683_missing_sec : internalMissingSectionFaults instr_683 = [] := by decide +kernel
theorem instr_683_omitted_sec : internalOmittedSectionFaults instr_683 = [] := by decide +kernel
theorem instr_683_missing_sub : internalMissingSubFaults instr_683 = [] := by decide +kernel
theorem instr_683_omitted_sub : internalOmittedSubFaults instr_683 = [] := by decide +kernel
theorem instr_683_external : externalFaults statuteIndex statuteIndexTree instr_683 = [] := by decide +kernel
theorem instr_683_defrefs : defRefFaults instr_683 = [] := by decide +kernel
theorem instr_683_dup_secs : duplicateSectionKeys instr_683 = [] := by decide +kernel
theorem instr_683_dup_subs : duplicateSubPaths instr_683 = [] := by decide +kernel
theorem instr_683_body_gaps : bodySectionGaps instr_683 = [] := by decide +kernel

-- ORD-XXV-1961: Petroleum Products (Petroleum Levy) and Climate Support Levy Ordinance, 1961
def instr_684_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:Company", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"def:depot", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .omitted⟩, ⟨"4", .inForce⟩, ⟨"def:fixed sale price", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"def:inland freight margin", .inForce⟩, ⟨"4B", .inForce⟩, ⟨"def:installation", .inForce⟩, ⟨"4BA", .omitted⟩, ⟨"4C", .inForce⟩, ⟨"def:licensee", .inForce⟩, ⟨"4D", .omitted⟩, ⟨"5", .inForce⟩, ⟨"def:Petroleum Product", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:Prescribed price", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:Refinery", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "3A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/aa", .inForce⟩, ⟨"2/aaa", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "9", .inForce, []⟩,
   ⟨"sch1", "10", .inForce, []⟩,
   ⟨"sch1", "11", .omitted, []⟩,
   ⟨"sch1", "12", .inForce, []⟩,
   ⟨"sch1", "13", .omitted, []⟩,
   ⟨"sch1", "14", .inForce, []⟩,
   ⟨"sch1", "15", .inForce, []⟩,
   ⟨"sch1", "16", .omitted, []⟩,
   ⟨"sch1", "17", .inForce, []⟩,
   ⟨"sch1", "18", .inForce, []⟩,
   ⟨"sch1", "19", .inForce, []⟩,
   ⟨"sch1", "20", .inForce, []⟩,
   ⟨"sch1", "21", .inForce, []⟩,
   ⟨"sch1", "22", .inForce, []⟩,
   ⟨"sch1", "23", .inForce, []⟩,
   ⟨"sch1", "24", .inForce, []⟩,
   ⟨"sch1", "25", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "9", .inForce, []⟩,
   ⟨"sch1", "10", .inForce, []⟩,
   ⟨"sch1", "11", .inForce, []⟩,
   ⟨"sch1", "12", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩]
def instr_684_defs : List String :=
  ["Company", "depot", "fixed sale price", "inland freight margin", "installation", "licensee", "Petroleum Product", "Prescribed price", "Refinery"]
def instr_684_internalRefs : List InternalRef :=
  [⟨"body:2", "6", "", 6, 6, "body"⟩, ⟨"body:2", "6", "", 6, 6, "body"⟩, ⟨"body:2", "6", "", 6, 6, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "1", 4, 0, "body"⟩, ⟨"body:5", "3", "", 2, 4, "body"⟩, ⟨"sch1:12", "2", "7", 1, 22, "body"⟩]
def instr_684_externalRefs : List (String × String × Nat) :=
  [("body:3A", "ACT-IV-1969", 87), ("body:3A", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 950), ("body:3A", "ACT-IV-1969", 87), ("body:3A", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 950), ("body:4", "ACT-XXIX-1977", 547), ("body:5", "ORD-XLIX-2001", 824)]
def instr_684_defRefs : List (String × String × Nat) :=
  []
def instr_684 : Instr :=
  { code := "ORD-XXV-1961",
    title := "Petroleum Products (Petroleum Levy) and Climate Support Levy Ordinance, 1961",
    year := 1961,
    sections := instr_684_sections,
    defs := instr_684_defs,
    internalRefs := instr_684_internalRefs,
    externalRefs := instr_684_externalRefs,
    defRefs := instr_684_defRefs }
theorem instr_684_missing_sec : internalMissingSectionFaults instr_684 = [] := by decide +kernel
theorem instr_684_omitted_sec : internalOmittedSectionFaults instr_684 = [] := by decide +kernel
theorem instr_684_missing_sub : internalMissingSubFaults instr_684 = [] := by decide +kernel
theorem instr_684_omitted_sub : internalOmittedSubFaults instr_684 = [] := by decide +kernel
theorem instr_684_external : externalFaults statuteIndex statuteIndexTree instr_684 = [] := by decide +kernel
theorem instr_684_defrefs : defRefFaults instr_684 = [] := by decide +kernel
theorem instr_684_dup_secs : duplicateSectionKeys instr_684 = ["sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:5", "sch1:6", "sch1:7", "sch1:8", "sch1:9", "sch1:10", "sch1:11", "sch1:12", "sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:5", "sch1:6"] := by decide +kernel
theorem instr_684_dup_subs : duplicateSubPaths instr_684 = [] := by decide +kernel
theorem instr_684_body_gaps : bodySectionGaps instr_684 = [] := by decide +kernel

-- ACT-XI-1967: Pharmacy Act, 1967
def instr_685_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:approved", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Central Council", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Medical Institution", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Pakistan Pharmacists Association", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Pharmacist", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Provincial Council", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_685_defs : List String :=
  ["approved", "Central Council", "Council", "Medical Institution", "Pakistan Pharmacists Association", "Pharmacist", "Provincial Council"]
def instr_685_internalRefs : List InternalRef :=
  [⟨"body:2", "18", "", 17, 2, "body"⟩, ⟨"body:2", "19", "", 18, 2, "body"⟩, ⟨"body:2", "3", "", 2, 4, "body"⟩, ⟨"body:2", "3", "", 2, 4, "body"⟩, ⟨"body:2", "24", "", 23, 15, "body"⟩, ⟨"body:2", "3", "", 2, 4, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "2", 3, 7, "body"⟩, ⟨"body:4", "4", "1/a", 3, 1, "body"⟩, ⟨"body:4", "4", "1/c", 3, 3, "body"⟩, ⟨"body:5", "5", "2", 4, 5, "body"⟩, ⟨"body:5", "5", "1/a", 4, 1, "body"⟩, ⟨"body:5", "5", "1/c", 4, 3, "body"⟩, ⟨"body:6", "5", "1/c", 4, 3, "body"⟩, ⟨"body:8", "8", "2", 7, 2, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:20", "18", "", 17, 2, "body"⟩, ⟨"body:20", "19", "", 18, 2, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:22", "22", "1", 21, 0, "body"⟩, ⟨"body:22", "22", "2", 21, 1, "body"⟩, ⟨"body:24", "25", "1/a", 24, 1, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:25", "25", "3", 24, 10, "body"⟩, ⟨"body:25", "25", "3", 24, 10, "body"⟩, ⟨"body:25", "25", "3", 24, 10, "body"⟩, ⟨"body:26", "24", "", 23, 15, "body"⟩, ⟨"body:26", "25", "", 24, 13, "body"⟩, ⟨"body:26", "26", "4", 25, 3, "body"⟩, ⟨"body:27", "26", "", 25, 5, "body"⟩, ⟨"body:27", "27", "1", 26, 0, "body"⟩, ⟨"body:27", "27", "2", 26, 1, "body"⟩, ⟨"body:28", "25", "3", 24, 10, "body"⟩, ⟨"body:28", "28", "1", 27, 0, "body"⟩, ⟨"body:28", "28", "2", 27, 5, "body"⟩, ⟨"body:29", "29", "1", 28, 0, "body"⟩, ⟨"body:30", "29", "", 28, 7, "body"⟩, ⟨"body:30", "24", "1", 23, 0, "body"⟩, ⟨"body:30", "29", "", 28, 7, "body"⟩, ⟨"body:31", "31", "4", 30, 3, "body"⟩, ⟨"body:31", "31", "1", 30, 0, "body"⟩, ⟨"body:31", "31", "2", 30, 1, "body"⟩, ⟨"body:31", "31", "1", 30, 0, "body"⟩, ⟨"body:34", "34", "2", 33, 1, "body"⟩]
def instr_685_externalRefs : List (String × String × Nat) :=
  [("body:2", "Medical and Dental Council Ordinance, 1962", 962), ("body:2", "ACT-XXI-1860", 494), ("body:2", "Pharmacy (Amendment) Act, 1973", 962), ("body:25", "Pharmacy (Amendment) Act, 1973", 962), ("body:25", "ACT-XXXI-1976", 603), ("body:28", "ACT-XII-1919", 303), ("body:28", "Dangerous Drugs Act, 1930", 962), ("body:28", "ACT-XXXI-1976", 603), ("body:31", "Medical and Dental Council Ordinance, 1962", 962), ("body:31", "ORD-LXV-1962", 733), ("body:31", "Drugs Act, 1940", 962), ("body:31", "Pharmacy (Amendment) Act, 1973", 962), ("body:32", "ACT-XXXI-1976", 603)]
def instr_685_defRefs : List (String × String × Nat) :=
  []
def instr_685 : Instr :=
  { code := "ACT-XI-1967",
    title := "Pharmacy Act, 1967",
    year := 1967,
    sections := instr_685_sections,
    defs := instr_685_defs,
    internalRefs := instr_685_internalRefs,
    externalRefs := instr_685_externalRefs,
    defRefs := instr_685_defRefs }
theorem instr_685_missing_sec : internalMissingSectionFaults instr_685 = [] := by decide +kernel
theorem instr_685_omitted_sec : internalOmittedSectionFaults instr_685 = [] := by decide +kernel
theorem instr_685_missing_sub : internalMissingSubFaults instr_685 = [] := by decide +kernel
theorem instr_685_omitted_sub : internalOmittedSubFaults instr_685 = [] := by decide +kernel
theorem instr_685_external : externalFaults statuteIndex statuteIndexTree instr_685 = [("body:2", "Medical and Dental Council Ordinance, 1962"), ("body:2", "Pharmacy (Amendment) Act, 1973"), ("body:25", "Pharmacy (Amendment) Act, 1973"), ("body:28", "Dangerous Drugs Act, 1930"), ("body:31", "Medical and Dental Council Ordinance, 1962"), ("body:31", "Drugs Act, 1940"), ("body:31", "Pharmacy (Amendment) Act, 1973")] := by decide +kernel
theorem instr_685_defrefs : defRefFaults instr_685 = [] := by decide +kernel
theorem instr_685_dup_secs : duplicateSectionKeys instr_685 = [] := by decide +kernel
theorem instr_685_dup_subs : duplicateSubPaths instr_685 = [] := by decide +kernel
theorem instr_685_body_gaps : bodySectionGaps instr_685 = [] := by decide +kernel

-- ACT-XXV-2023: Pir Roshaan Institute of Progressive Sciences and Technologies, Miranshah Act, 2023
def instr_686_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Affiliated College", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Campus", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:College", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Constituent College", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:Controller of Examination", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:department", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:employees", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:PIPST", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:Minister", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:Ministry", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:Pro-Chancellor", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:Representation Committees", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:Rector", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:Registered Graduate", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"def:Teachers", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"xxxv", .inForce⟩, ⟨"def:Institute Teacher", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"xxxv", .inForce⟩, ⟨"xxxvi", .inForce⟩, ⟨"xxxvii", .inForce⟩, ⟨"xxxviii", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩, ⟨"4/iv", .inForce⟩, ⟨"4/v", .inForce⟩, ⟨"4/vi", .inForce⟩, ⟨"4/vii", .inForce⟩, ⟨"4/viii", .inForce⟩, ⟨"4/ix", .inForce⟩, ⟨"4/x", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"3/vi", .inForce⟩, ⟨"3/vii", .inForce⟩, ⟨"3/viii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def instr_686_sections_1 : List Section :=
  [⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"3/vi", .inForce⟩, ⟨"3/vii", .inForce⟩, ⟨"3/viii", .inForce⟩, ⟨"3/viii/a", .inForce⟩, ⟨"3/viii/b", .inForce⟩, ⟨"3/viii/c", .inForce⟩, ⟨"3/viii/d", .inForce⟩, ⟨"3/viii/e", .inForce⟩, ⟨"3/viii/f", .inForce⟩, ⟨"3/viii/g", .inForce⟩, ⟨"3/viii/h", .inForce⟩, ⟨"3/viii/i", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/vi", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"3/vi", .inForce⟩, ⟨"3/vii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/a/v", .inForce⟩, ⟨"1/a/vi", .inForce⟩, ⟨"1/a/vii", .inForce⟩, ⟨"1/a/viii", .inForce⟩, ⟨"1/a/ix", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/m/i", .inForce⟩, ⟨"2/m/ii", .inForce⟩, ⟨"2/m/iii", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩, ⟨"2/x", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_686_sections_2 : List Section :=
  [⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩]⟩,
   ⟨"sch1", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch1", "11", .inForce, []⟩]
def instr_686_sections : List Section :=
  instr_686_sections_0 ++ (instr_686_sections_1 ++ (instr_686_sections_2))
def instr_686_defs : List String :=
  ["Academic Council", "Affiliated College", "Authority", "Board", "Campus", "College", "Chancellor", "Chairperson", "Commission", "Constituent College", "Controller of Examination", "Dean", "department", "Director", "employees", "Government", "PIPST", "Minister", "Ministry", "Principal", "Pro-Chancellor", "Representation Committees", "Rector", "Registered Graduate", "Registrar", "Review Panel", "Schedule", "Search Committee", "Rules", "Syndicate", "Teachers", "Institute Teacher"]
def instr_686_internalRefs : List InternalRef :=
  [⟨"body:2", "24", "", 22, 18, "body"⟩, ⟨"body:2", "32", "", 30, 13, "body"⟩, ⟨"body:2", "9", "", 7, 5, "body"⟩, ⟨"body:2", "14", "", 12, 10, "body"⟩, ⟨"body:9", "30", "", 28, 15, "body"⟩, ⟨"body:25", "33", "", 31, 18, "body"⟩, ⟨"body:25", "25", "1/f", 23, 7, "body"⟩, ⟨"body:25", "25", "1/g", 23, 8, "body"⟩, ⟨"body:25", "25", "1/h", 23, 9, "body"⟩, ⟨"body:25", "25", "1/i", 23, 10, "body"⟩, ⟨"body:25", "25", "1", 23, 0, "body"⟩, ⟨"body:25", "25", "1", 23, 0, "body"⟩, ⟨"body:25", "25", "1/h", 23, 9, "body"⟩, ⟨"body:28", "32", "", 30, 13, "body"⟩, ⟨"body:32", "25", "", 23, 22, "body"⟩, ⟨"body:32", "28", "", 26, 21, "body"⟩, ⟨"body:32", "30", "", 28, 15, "body"⟩]
def instr_686_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:4", "ORD-LIII-2002", 717), ("body:29", "ACT-II-1882", 23), ("body:35", "ACT-XIX-1925", 359), ("body:45", "the Constitution of the Islamic Republic of Pakistan, 1973", 962)]
def instr_686_defRefs : List (String × String × Nat) :=
  []
def instr_686 : Instr :=
  { code := "ACT-XXV-2023",
    title := "Pir Roshaan Institute of Progressive Sciences and Technologies, Miranshah Act, 2023",
    year := 2023,
    sections := instr_686_sections,
    defs := instr_686_defs,
    internalRefs := instr_686_internalRefs,
    externalRefs := instr_686_externalRefs,
    defRefs := instr_686_defRefs }
theorem instr_686_missing_sec : internalMissingSectionFaults instr_686 = [] := by decide +kernel
theorem instr_686_omitted_sec : internalOmittedSectionFaults instr_686 = [] := by decide +kernel
theorem instr_686_missing_sub : internalMissingSubFaults instr_686 = [] := by decide +kernel
theorem instr_686_omitted_sub : internalOmittedSubFaults instr_686 = [] := by decide +kernel
theorem instr_686_external : externalFaults statuteIndex statuteIndexTree instr_686 = [("body:45", "the Constitution of the Islamic Republic of Pakistan, 1973")] := by decide +kernel
theorem instr_686_defrefs : defRefFaults instr_686 = [] := by decide +kernel
theorem instr_686_dup_secs : duplicateSectionKeys instr_686 = [] := by decide +kernel
def instr_686_dup_subs_expected_0 : List (String × String) := []
theorem instr_686_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_686_sections_0, [], [], [], []⟩ = instr_686_dup_subs_expected_0 := by decide +kernel
def instr_686_dup_subs_expected_1 : List (String × String) := [("body:21", "3/vi")]
theorem instr_686_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_686_sections_1, [], [], [], []⟩ = instr_686_dup_subs_expected_1 := by decide +kernel
def instr_686_dup_subs_expected_2 : List (String × String) := [("sch1:3", "1/l")]
theorem instr_686_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_686_sections_2, [], [], [], []⟩ = instr_686_dup_subs_expected_2 := by decide +kernel
theorem instr_686_dup_subs : duplicateSubPaths instr_686 = instr_686_dup_subs_expected_0 ++ (instr_686_dup_subs_expected_1 ++ (instr_686_dup_subs_expected_2)) := ((splitDupSub instr_686_sections_0 (instr_686_sections_1 ++ (instr_686_sections_2))).trans (appEq instr_686_dup_subs_0 ((splitDupSub instr_686_sections_1 (instr_686_sections_2)).trans (appEq instr_686_dup_subs_1 instr_686_dup_subs_2))))
theorem instr_686_body_gaps : bodySectionGaps instr_686 = [3] := by decide +kernel

-- ACT-L-2016: Plant Breeders´ Rights Act, 2016
def instr_687_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:applicant", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:breeder", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:certificate", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:commercial", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Convener", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:Director General", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:essentially derived variety", .inForce⟩, ⟨"x/a", .inForce⟩, ⟨"x/b", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:farmer", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:genetically modified plant variety", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:hybrid", .inForce⟩, ⟨"2", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:invention", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:Local communities", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:Ministry", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:National Bio-safety Committee", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:plant", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:Plant Breeders' Rights Journal", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:plant variety", .inForce⟩, ⟨"xxii/a", .inForce⟩, ⟨"xxii/b", .inForce⟩, ⟨"xxii/c", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:protected variety", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:public sector research institution", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:register", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:Registry", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"def:terminator technology", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩]
def instr_687_sections_1 : List Section :=
  [⟨"body", "37", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩]
def instr_687_sections : List Section :=
  instr_687_sections_0 ++ (instr_687_sections_1)
def instr_687_defs : List String :=
  ["applicant", "breeder", "Committee", "certificate", "commercial", "Convener", "Director General", "Department", "essentially derived variety", "farmer", "genetically modified plant variety", "hybrid", "invention", "Local communities", "Ministry", "National Bio-safety Committee", "plant", "Plant Breeders' Rights Journal", "plant variety", "prescribed", "protected variety", "public sector research institution", "register", "Registrar", "Registry", "rules", "terminator technology"]
def instr_687_internalRefs : List InternalRef :=
  [⟨"body:1", "10", "", 9, 6, "body"⟩, ⟨"body:2", "10", "", 9, 6, "body"⟩, ⟨"body:2", "20", "3", 19, 2, "body"⟩, ⟨"body:2", "21", "", 20, 0, "body"⟩, ⟨"body:2", "10", "", 9, 6, "body"⟩, ⟨"body:2", "15", "d", 14, 3, "body"⟩, ⟨"body:2", "9", "", 8, 0, "body"⟩, ⟨"body:2", "5", "", 4, 3, "body"⟩, ⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:5", "3", "3", 2, 2, "body"⟩, ⟨"body:11", "13", "", 12, 11, "body"⟩, ⟨"body:13", "15", "", 14, 12, "body"⟩, ⟨"body:13", "13", "1/a", 12, 1, "body"⟩, ⟨"body:16", "13", "", 12, 11, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:16", "16", "2", 15, 1, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:16", "16", "2", 15, 1, "body"⟩, ⟨"body:19", "18", "", 17, 0, "body"⟩, ⟨"body:19", "24", "", 23, 0, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:20", "13", "", 12, 11, "body"⟩, ⟨"body:20", "15", "", 14, 12, "body"⟩, ⟨"body:20", "18", "", 17, 0, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:20", "20", "2", 19, 1, "body"⟩, ⟨"body:20", "20", "2", 19, 1, "body"⟩, ⟨"body:22", "22", "1/a", 21, 1, "body"⟩, ⟨"body:22", "22", "1/b", 21, 2, "body"⟩, ⟨"body:22", "22", "1/c", 21, 3, "body"⟩, ⟨"body:22", "22", "1/a", 21, 1, "body"⟩, ⟨"body:22", "22", "1/b", 21, 2, "body"⟩, ⟨"body:22", "22", "1/c", 21, 3, "body"⟩, ⟨"body:22", "22", "1/d", 21, 4, "body"⟩, ⟨"body:22", "22", "1/a", 21, 1, "body"⟩, ⟨"body:22", "22", "1/b", 21, 2, "body"⟩, ⟨"body:22", "22", "1/c", 21, 3, "body"⟩, ⟨"body:22", "22", "1/d", 21, 4, "body"⟩, ⟨"body:22", "22", "1", 21, 0, "body"⟩, ⟨"body:23", "22", "", 21, 9, "body"⟩, ⟨"body:24", "29", "", 28, 2, "body"⟩, ⟨"body:25", "20", "", 19, 7, "body"⟩, ⟨"body:29", "29", "1", 28, 0, "body"⟩, ⟨"body:31", "31", "2", 30, 1, "body"⟩, ⟨"body:32", "32", "1", 31, 0, "body"⟩, ⟨"body:32", "32", "2", 31, 1, "body"⟩, ⟨"body:32", "32", "2", 31, 1, "body"⟩, ⟨"body:32", "32", "4", 31, 6, "body"⟩, ⟨"body:33", "33", "2", 32, 6, "body"⟩, ⟨"body:33", "33", "1", 32, 0, "body"⟩, ⟨"body:38", "22", "1", 21, 0, "body"⟩, ⟨"body:38", "38", "2/a", 37, 2, "body"⟩, ⟨"body:38", "38", "2/b", 37, 3, "body"⟩, ⟨"body:39", "38", "", 37, 5, "body"⟩, ⟨"body:39", "39", "1", 38, 0, "body"⟩, ⟨"body:45", "13", "4", 12, 5, "body"⟩]
def instr_687_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XXII-2012", 514), ("body:7", "ACT-V-1908", 165), ("body:14", "ORD-XIX-2001", 810), ("body:25", "ACT-XXIX-1976", 546), ("body:37", "ACT-XXIX-1976", 546)]
def instr_687_defRefs : List (String × String × Nat) :=
  [("body:20", "essentially derived variety", 8), ("body:20", "essentially derived variety", 8)]
def instr_687 : Instr :=
  { code := "ACT-L-2016",
    title := "Plant Breeders´ Rights Act, 2016",
    year := 2016,
    sections := instr_687_sections,
    defs := instr_687_defs,
    internalRefs := instr_687_internalRefs,
    externalRefs := instr_687_externalRefs,
    defRefs := instr_687_defRefs }
theorem instr_687_missing_sec : internalMissingSectionFaults instr_687 = [] := by decide +kernel
theorem instr_687_omitted_sec : internalOmittedSectionFaults instr_687 = [] := by decide +kernel
theorem instr_687_missing_sub : internalMissingSubFaults instr_687 = [] := by decide +kernel
theorem instr_687_omitted_sub : internalOmittedSubFaults instr_687 = [] := by decide +kernel
theorem instr_687_external : externalFaults statuteIndex statuteIndexTree instr_687 = [] := by decide +kernel
theorem instr_687_defrefs : defRefFaults instr_687 = [] := by decide +kernel
theorem instr_687_dup_secs : duplicateSectionKeys instr_687 = [] := by decide +kernel
def instr_687_dup_subs_expected_0 : List (String × String) := []
theorem instr_687_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_687_sections_0, [], [], [], []⟩ = instr_687_dup_subs_expected_0 := by decide +kernel
def instr_687_dup_subs_expected_1 : List (String × String) := []
theorem instr_687_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_687_sections_1, [], [], [], []⟩ = instr_687_dup_subs_expected_1 := by decide +kernel
theorem instr_687_dup_subs : duplicateSubPaths instr_687 = instr_687_dup_subs_expected_0 ++ (instr_687_dup_subs_expected_1) := ((splitDupSub instr_687_sections_0 (instr_687_sections_1)).trans (appEq instr_687_dup_subs_0 instr_687_dup_subs_1))
theorem instr_687_body_gaps : bodySectionGaps instr_687 = [] := by decide +kernel

-- ACT-XII-1919: Poisons Act, 1919
def instr_688_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "10", .repealed, []⟩]
def instr_688_defs : List String :=
  []
def instr_688_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:6", "2", "", 1, 9, "body"⟩, ⟨"body:6", "3", "", 2, 0, "body"⟩, ⟨"body:6", "3", "", 2, 0, "body"⟩, ⟨"body:8", "3", "", 2, 0, "body"⟩, ⟨"body:9", "3", "", 2, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩]
def instr_688_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-V-1898", 164)]
def instr_688_defRefs : List (String × String × Nat) :=
  []
def instr_688 : Instr :=
  { code := "ACT-XII-1919",
    title := "Poisons Act, 1919",
    year := 1919,
    sections := instr_688_sections,
    defs := instr_688_defs,
    internalRefs := instr_688_internalRefs,
    externalRefs := instr_688_externalRefs,
    defRefs := instr_688_defRefs }
theorem instr_688_missing_sec : internalMissingSectionFaults instr_688 = [] := by decide +kernel
theorem instr_688_omitted_sec : internalOmittedSectionFaults instr_688 = [] := by decide +kernel
theorem instr_688_missing_sub : internalMissingSubFaults instr_688 = [] := by decide +kernel
theorem instr_688_omitted_sub : internalOmittedSubFaults instr_688 = [] := by decide +kernel
theorem instr_688_external : externalFaults statuteIndex statuteIndexTree instr_688 = [] := by decide +kernel
theorem instr_688_defrefs : defRefFaults instr_688 = [] := by decide +kernel
theorem instr_688_dup_secs : duplicateSectionKeys instr_688 = [] := by decide +kernel
theorem instr_688_dup_subs : duplicateSubPaths instr_688 = [] := by decide +kernel
theorem instr_688_body_gaps : bodySectionGaps instr_688 = [] := by decide +kernel

-- ACT-XXII-1922: Police (Incitement to Disaffection) Act, 1922
def instr_689_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:member of a police-force", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_689_defs : List String :=
  ["member of a police-force"]
def instr_689_internalRefs : List InternalRef :=
  [⟨"body:6", "2", "", 1, 1, "body"⟩]
def instr_689_externalRefs : List (String × String × Nat) :=
  [("body:6", "ACT-V-1898", 164), ("body:6", "V The Police Act, 1861", 962), ("body:6", "III The Police Act, 1888", 962), ("body:6", "V The Bengal Military Police Act, 1892", 962), ("body:6", "Bombay District Police Act, 1890", 962), ("body:6", "II The Eastern Frontier Rifles (Bengal Battalion) Act, 1920", 962)]
def instr_689_defRefs : List (String × String × Nat) :=
  []
def instr_689 : Instr :=
  { code := "ACT-XXII-1922",
    title := "Police (Incitement to Disaffection) Act, 1922",
    year := 1922,
    sections := instr_689_sections,
    defs := instr_689_defs,
    internalRefs := instr_689_internalRefs,
    externalRefs := instr_689_externalRefs,
    defRefs := instr_689_defRefs }
theorem instr_689_missing_sec : internalMissingSectionFaults instr_689 = [] := by decide +kernel
theorem instr_689_omitted_sec : internalOmittedSectionFaults instr_689 = [] := by decide +kernel
theorem instr_689_missing_sub : internalMissingSubFaults instr_689 = [] := by decide +kernel
theorem instr_689_omitted_sub : internalOmittedSubFaults instr_689 = [] := by decide +kernel
theorem instr_689_external : externalFaults statuteIndex statuteIndexTree instr_689 = [("body:6", "V The Police Act, 1861"), ("body:6", "III The Police Act, 1888"), ("body:6", "V The Bengal Military Police Act, 1892"), ("body:6", "Bombay District Police Act, 1890"), ("body:6", "II The Eastern Frontier Rifles (Bengal Battalion) Act, 1920")] := by decide +kernel
theorem instr_689_defrefs : defRefFaults instr_689 = [] := by decide +kernel
theorem instr_689_dup_secs : duplicateSectionKeys instr_689 = [] := by decide +kernel
theorem instr_689_dup_subs : duplicateSubPaths instr_689 = [] := by decide +kernel
theorem instr_689_body_gaps : bodySectionGaps instr_689 = [] := by decide +kernel

-- ACT-V-1861: Police Act 1861
def instr_690_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5A", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .repealed, []⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .repealed, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .omitted, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "30A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "34A", .inForce, []⟩,
   ⟨"body", "34B", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "38", .repealed, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .repealed, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"3B", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "54A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/e/i", .inForce⟩, ⟨"1/e/ii", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "55A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, []⟩]
def instr_690_defs : List String :=
  []
def instr_690_internalRefs : List InternalRef :=
  [⟨"body:8", "4", "", 3, 0, "body"⟩, ⟨"body:13", "13", "1", 13, 0, "body"⟩, ⟨"body:27", "26", "", 24, 2, "body"⟩, ⟨"body:32", "30", "", 28, 5, "body"⟩, ⟨"body:32", "30A", "", 29, 2, "body"⟩, ⟨"body:32", "31", "", 30, 0, "body"⟩, ⟨"body:33A", "33A", "1/j", 32, 10, "body"⟩, ⟨"body:34A", "33A", "", 32, 18, "body"⟩, ⟨"body:34B", "34", "", 33, 0, "body"⟩, ⟨"body:34B", "34", "", 33, 0, "body"⟩, ⟨"body:34B", "34B", "2", 35, 3, "body"⟩, ⟨"body:37", "34", "", 33, 0, "body"⟩, ⟨"body:48", "50", "3", 51, 2, "body"⟩, ⟨"body:48", "48", "2", 49, 1, "body"⟩, ⟨"body:48", "48", "5", 49, 6, "body"⟩, ⟨"body:50", "48", "", 49, 7, "body"⟩, ⟨"body:50", "50", "3", 51, 2, "body"⟩, ⟨"body:51", "51", "2", 52, 1, "body"⟩, ⟨"body:52", "50", "3", 51, 2, "body"⟩, ⟨"body:52", "48", "", 49, 7, "body"⟩, ⟨"body:52", "58", "", 61, 0, "body"⟩, ⟨"body:54", "50", "", 51, 6, "body"⟩, ⟨"body:54", "51", "", 52, 11, "body"⟩]
def instr_690_externalRefs : List (String × String × Nat) :=
  [("body:26", "ACT-V-1898", 164), ("body:37", "ACT-XLV-1860", 399), ("body:37", "ACT-V-1898", 164), ("body:55", "ACT-V-1898", 164)]
def instr_690_defRefs : List (String × String × Nat) :=
  []
def instr_690 : Instr :=
  { code := "ACT-V-1861",
    title := "Police Act 1861",
    year := 1861,
    sections := instr_690_sections,
    defs := instr_690_defs,
    internalRefs := instr_690_internalRefs,
    externalRefs := instr_690_externalRefs,
    defRefs := instr_690_defRefs }
theorem instr_690_missing_sec : internalMissingSectionFaults instr_690 = [] := by decide +kernel
theorem instr_690_omitted_sec : internalOmittedSectionFaults instr_690 = [] := by decide +kernel
theorem instr_690_missing_sub : internalMissingSubFaults instr_690 = [] := by decide +kernel
theorem instr_690_omitted_sub : internalOmittedSubFaults instr_690 = [] := by decide +kernel
theorem instr_690_external : externalFaults statuteIndex statuteIndexTree instr_690 = [] := by decide +kernel
theorem instr_690_defrefs : defRefFaults instr_690 = [] := by decide +kernel
theorem instr_690_dup_secs : duplicateSectionKeys instr_690 = [] := by decide +kernel
theorem instr_690_dup_subs : duplicateSubPaths instr_690 = [] := by decide +kernel
theorem instr_690_body_gaps : bodySectionGaps instr_690 = [16, 21, 33] := by decide +kernel

-- ACT-III-1888: Police Act, 1888
def instr_691_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩]
def instr_691_defs : List String :=
  []
def instr_691_internalRefs : List InternalRef :=
  []
def instr_691_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1861", 161)]
def instr_691_defRefs : List (String × String × Nat) :=
  []
def instr_691 : Instr :=
  { code := "ACT-III-1888",
    title := "Police Act, 1888",
    year := 1888,
    sections := instr_691_sections,
    defs := instr_691_defs,
    internalRefs := instr_691_internalRefs,
    externalRefs := instr_691_externalRefs,
    defRefs := instr_691_defRefs }
theorem instr_691_missing_sec : internalMissingSectionFaults instr_691 = [] := by decide +kernel
theorem instr_691_omitted_sec : internalOmittedSectionFaults instr_691 = [] := by decide +kernel
theorem instr_691_missing_sub : internalMissingSubFaults instr_691 = [] := by decide +kernel
theorem instr_691_omitted_sub : internalOmittedSubFaults instr_691 = [] := by decide +kernel
theorem instr_691_external : externalFaults statuteIndex statuteIndexTree instr_691 = [] := by decide +kernel
theorem instr_691_defrefs : defRefFaults instr_691 = [] := by decide +kernel
theorem instr_691_dup_secs : duplicateSectionKeys instr_691 = [] := by decide +kernel
theorem instr_691_dup_subs : duplicateSubPaths instr_691 = [] := by decide +kernel
theorem instr_691_body_gaps : bodySectionGaps instr_691 = [] := by decide +kernel

-- PO-22-2002: Police Order, 2002
def instr_692_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:Administration", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"def:Capital City Police Officer", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"def:City Police Officer", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"def:District", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"def:District Police Officer", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"def:Federal Law Enforcement Agencies", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"def:General Police Area", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"def:Head of District Police", .inForce⟩, ⟨"1/xii", .inForce⟩, ⟨"def:junior ranks", .inForce⟩, ⟨"1/xiii", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"1/xiv", .inForce⟩, ⟨"def:Place", .inForce⟩, ⟨"1/xiv/a", .inForce⟩, ⟨"1/xiv/b", .inForce⟩, ⟨"1/xv", .inForce⟩, ⟨"def:place of public amusement", .inForce⟩, ⟨"1/xvi", .inForce⟩, ⟨"def:place of public entertainment", .inForce⟩, ⟨"1/xvii", .inForce⟩, ⟨"def:Provincial Police Officer", .inForce⟩, ⟨"1/xviii", .inForce⟩, ⟨"def:Police Officer", .inForce⟩, ⟨"1/xix", .inForce⟩, ⟨"def:Police or Police Establishment", .inForce⟩, ⟨"1/xix/a", .inForce⟩, ⟨"1/xix/b", .inForce⟩, ⟨"1/xix/xx", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/xxi", .inForce⟩, ⟨"def:property", .inForce⟩, ⟨"1/xxii", .inForce⟩, ⟨"def:public place", .inForce⟩, ⟨"1/xxiii", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/xxiv", .inForce⟩, ⟨"def:schedule", .inForce⟩, ⟨"1/xxv", .inForce⟩, ⟨"def:senior ranks", .inForce⟩, ⟨"1/xxvi", .inForce⟩, ⟨"def:street", .inForce⟩, ⟨"1/xxvii", .inForce⟩, ⟨"def:vehicle", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_692_sections_1 : List Section :=
  [⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"i/ii", .inForce⟩, ⟨"i/iii", .inForce⟩, ⟨"i/i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"i/ii", .inForce⟩, ⟨"i/iii", .inForce⟩, ⟨"i/i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, []⟩,
   ⟨"body", "67", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"i/ii", .inForce⟩, ⟨"i/iii", .inForce⟩, ⟨"i/i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, []⟩,
   ⟨"body", "74", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, []⟩]
def instr_692_sections_2 : List Section :=
  [⟨"body", "77", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, []⟩,
   ⟨"body", "79", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/f/i", .inForce⟩, ⟨"2/f/ii", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/i/i", .inForce⟩, ⟨"2/i/ii", .inForce⟩, ⟨"2/i/iii", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩]⟩,
   ⟨"body", "81", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "82", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "85", .inForce, []⟩,
   ⟨"body", "86", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "87", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "88", .inForce, []⟩,
   ⟨"body", "89", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "90", .inForce, []⟩,
   ⟨"body", "91", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "92", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/d/i", .inForce⟩, ⟨"3/d/ii", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/g/i", .inForce⟩, ⟨"3/g/ii", .inForce⟩, ⟨"3/g/iii", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/k", .inForce⟩, ⟨"3/l", .inForce⟩, ⟨"3/m", .inForce⟩, ⟨"3/n", .inForce⟩]⟩,
   ⟨"body", "93", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "94", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "95", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "96", .inForce, []⟩,
   ⟨"body", "97", .inForce, []⟩,
   ⟨"body", "98", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "99", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "100", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"body", "101", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "102", .inForce, []⟩,
   ⟨"body", "103", .inForce, []⟩,
   ⟨"body", "104", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "105", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "106", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "107", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "108", .inForce, []⟩,
   ⟨"body", "109", .inForce, []⟩,
   ⟨"body", "110", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "111", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "112", .inForce, []⟩,
   ⟨"body", "113", .inForce, []⟩,
   ⟨"body", "114", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "115", .inForce, []⟩]
def instr_692_sections_3 : List Section :=
  [⟨"body", "116", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "117", .inForce, []⟩,
   ⟨"body", "118", .inForce, []⟩,
   ⟨"body", "119", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "120", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "121", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "122", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "123", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "124", .inForce, []⟩,
   ⟨"body", "125", .inForce, []⟩,
   ⟨"body", "126", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "127", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "128", .inForce, []⟩,
   ⟨"body", "129", .inForce, []⟩,
   ⟨"body", "130", .inForce, []⟩,
   ⟨"body", "131", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "132", .inForce, []⟩,
   ⟨"body", "133", .inForce, []⟩,
   ⟨"body", "134", .inForce, []⟩,
   ⟨"body", "135", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "136", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "137", .inForce, []⟩,
   ⟨"body", "138", .inForce, []⟩,
   ⟨"body", "139", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "140", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "141", .inForce, []⟩,
   ⟨"body", "142", .inForce, []⟩,
   ⟨"body", "143", .inForce, []⟩,
   ⟨"body", "144", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "145", .inForce, []⟩,
   ⟨"body", "146", .inForce, []⟩,
   ⟨"body", "147", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "148", .inForce, []⟩,
   ⟨"body", "149", .inForce, []⟩,
   ⟨"body", "150", .inForce, []⟩,
   ⟨"body", "151", .inForce, []⟩,
   ⟨"body", "152", .inForce, []⟩,
   ⟨"body", "153", .inForce, []⟩,
   ⟨"body", "154", .inForce, []⟩,
   ⟨"body", "155", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "156", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "157", .inForce, []⟩,
   ⟨"body", "158", .inForce, []⟩,
   ⟨"body", "159", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "160", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "161", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "162", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "163", .inForce, []⟩,
   ⟨"body", "164", .inForce, []⟩,
   ⟨"body", "165", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "166", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "167", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "168", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "169", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩]⟩,
   ⟨"body", "170", .inForce, []⟩,
   ⟨"body", "171", .inForce, []⟩,
   ⟨"body", "172", .inForce, []⟩,
   ⟨"body", "173", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "174", .inForce, []⟩,
   ⟨"body", "175", .inForce, []⟩,
   ⟨"body", "176", .inForce, []⟩,
   ⟨"body", "177", .inForce, []⟩,
   ⟨"body", "178", .inForce, []⟩,
   ⟨"body", "179", .inForce, []⟩,
   ⟨"body", "180", .inForce, []⟩,
   ⟨"body", "181", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "182", .inForce, []⟩,
   ⟨"body", "183", .inForce, []⟩,
   ⟨"body", "184", .inForce, []⟩,
   ⟨"body", "185", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "186", .inForce, []⟩,
   ⟨"body", "187", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩]
def instr_692_sections : List Section :=
  instr_692_sections_0 ++ (instr_692_sections_1 ++ (instr_692_sections_2 ++ (instr_692_sections_3)))
def instr_692_defs : List String :=
  ["Administration", "Capital City Police Officer", "City Police Officer", "Code", "Commission", "District", "District Police Officer", "Federal Law Enforcement Agencies", "General Police Area", "Government", "Head of District Police", "junior ranks", "person", "Place", "place of public amusement", "place of public entertainment", "Provincial Police Officer", "Police Officer", "Police or Police Establishment", "prescribed", "property", "public place", "rules", "schedule", "senior ranks", "street", "vehicle"]
def instr_692_internalRefs : List InternalRef :=
  [⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "2", 10, 2, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "2", 10, 2, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "2", 10, 2, "body"⟩, ⟨"body:12", "12", "2", 11, 1, "body"⟩, ⟨"body:12", "12", "4", 11, 3, "body"⟩, ⟨"body:12", "12", "3", 11, 2, "body"⟩, ⟨"body:12", "12", "5", 11, 4, "body"⟩, ⟨"body:16", "16", "3", 15, 2, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "2", 16, 1, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:28", "28", "1", 27, 0, "body"⟩, ⟨"body:31", "31", "1", 30, 0, "body"⟩, ⟨"body:31", "31", "2", 30, 1, "body"⟩, ⟨"body:35", "35", "1", 34, 0, "body"⟩, ⟨"body:38", "38", "1", 37, 0, "body"⟩, ⟨"body:50", "50", "1", 49, 0, "body"⟩, ⟨"body:62", "62", "1", 61, 0, "body"⟩, ⟨"body:74", "74", "1", 73, 0, "body"⟩, ⟨"body:74", "74", "2", 73, 2, "body"⟩, ⟨"body:80", "80", "1", 79, 0, "body"⟩, ⟨"body:86", "86", "1", 85, 0, "body"⟩, ⟨"body:86", "86", "2", 85, 2, "body"⟩, ⟨"body:92", "92", "1", 91, 0, "body"⟩, ⟨"body:100", "100", "f", 99, 5, "body"⟩, ⟨"body:106", "106", "e", 105, 4, "body"⟩, ⟨"body:121", "121", "1", 120, 0, "body"⟩, ⟨"body:122", "122", "1", 121, 0, "body"⟩, ⟨"body:123", "123", "1", 122, 0, "body"⟩, ⟨"body:131", "131", "1", 130, 0, "body"⟩, ⟨"body:131", "131", "1", 130, 0, "body"⟩, ⟨"body:135", "135", "1", 134, 0, "body"⟩, ⟨"body:135", "135", "3", 134, 2, "body"⟩, ⟨"body:166", "166", "1", 165, 0, "body"⟩, ⟨"body:166", "166", "3", 165, 2, "body"⟩, ⟨"body:169", "169", "1/a", 168, 1, "body"⟩, ⟨"body:169", "169", "1/b", 168, 2, "body"⟩, ⟨"body:169", "169", "2", 168, 3, "body"⟩]
def instr_692_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:18", "ACT-XLV-1860", 399), ("body:173", "ACT-V-1908", 165), ("body:173", "ACT-V-1908", 165), ("body:185", "ACT-V-1861", 161)]
def instr_692_defRefs : List (String × String × Nat) :=
  []
def instr_692 : Instr :=
  { code := "PO-22-2002",
    title := "Police Order, 2002",
    year := 2002,
    sections := instr_692_sections,
    defs := instr_692_defs,
    internalRefs := instr_692_internalRefs,
    externalRefs := instr_692_externalRefs,
    defRefs := instr_692_defRefs }
theorem instr_692_missing_sec : internalMissingSectionFaults instr_692 = [] := by decide +kernel
theorem instr_692_omitted_sec : internalOmittedSectionFaults instr_692 = [] := by decide +kernel
theorem instr_692_missing_sub : internalMissingSubFaults instr_692 = [] := by decide +kernel
theorem instr_692_omitted_sub : internalOmittedSubFaults instr_692 = [] := by decide +kernel
theorem instr_692_external : externalFaults statuteIndex statuteIndexTree instr_692 = [] := by decide +kernel
theorem instr_692_defrefs : defRefFaults instr_692 = [] := by decide +kernel
theorem instr_692_dup_secs : duplicateSectionKeys instr_692 = [] := by decide +kernel
def instr_692_dup_subs_expected_0 : List (String × String) := []
theorem instr_692_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_692_sections_0, [], [], [], []⟩ = instr_692_dup_subs_expected_0 := by decide +kernel
def instr_692_dup_subs_expected_1 : List (String × String) := []
theorem instr_692_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_692_sections_1, [], [], [], []⟩ = instr_692_dup_subs_expected_1 := by decide +kernel
def instr_692_dup_subs_expected_2 : List (String × String) := []
theorem instr_692_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_692_sections_2, [], [], [], []⟩ = instr_692_dup_subs_expected_2 := by decide +kernel
def instr_692_dup_subs_expected_3 : List (String × String) := [("body:165", "c")]
theorem instr_692_dup_subs_3 : duplicateSubPaths ⟨"", "", 0, instr_692_sections_3, [], [], [], []⟩ = instr_692_dup_subs_expected_3 := by decide +kernel
theorem instr_692_dup_subs : duplicateSubPaths instr_692 = instr_692_dup_subs_expected_0 ++ (instr_692_dup_subs_expected_1 ++ (instr_692_dup_subs_expected_2 ++ (instr_692_dup_subs_expected_3))) := ((splitDupSub instr_692_sections_0 (instr_692_sections_1 ++ (instr_692_sections_2 ++ (instr_692_sections_3)))).trans (appEq instr_692_dup_subs_0 ((splitDupSub instr_692_sections_1 (instr_692_sections_2 ++ (instr_692_sections_3))).trans (appEq instr_692_dup_subs_1 ((splitDupSub instr_692_sections_2 (instr_692_sections_3)).trans (appEq instr_692_dup_subs_2 instr_692_dup_subs_3))))))
theorem instr_692_body_gaps : bodySectionGaps instr_692 = [] := by decide +kernel

-- ORD-XIV-1981: Population Welfare Planning Programme (Appointment and Temination of Service) Ordinance, 1981
def instr_693_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:appointing authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Departmental Selection Committee", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Employee", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Population Programme", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩]
def instr_693_defs : List String :=
  ["appointing authority", "Board", "Commission", "Council", "Departmental Selection Committee", "Employee", "Population Programme", "Prescribed"]
def instr_693_internalRefs : List InternalRef :=
  [⟨"body:3", "4", "", 3, 2, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:5", "4", "", 3, 2, "body"⟩, ⟨"body:6", "3", "", 2, 2, "body"⟩, ⟨"body:7", "6", "", 5, 0, "body"⟩, ⟨"body:8", "3", "", 2, 2, "body"⟩, ⟨"body:9", "3", "", 2, 2, "body"⟩]
def instr_693_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-LXXI-1973", 151), ("body:4", "ORD-XLV-1977", 826), ("body:4", "ACT-LXXI-1973", 151), ("body:5", "ACT-LXXI-1973", 151), ("body:9", "ACT-LXXI-1973", 151)]
def instr_693_defRefs : List (String × String × Nat) :=
  []
def instr_693 : Instr :=
  { code := "ORD-XIV-1981",
    title := "Population Welfare Planning Programme (Appointment and Temination of Service) Ordinance, 1981",
    year := 1981,
    sections := instr_693_sections,
    defs := instr_693_defs,
    internalRefs := instr_693_internalRefs,
    externalRefs := instr_693_externalRefs,
    defRefs := instr_693_defRefs }
theorem instr_693_missing_sec : internalMissingSectionFaults instr_693 = [] := by decide +kernel
theorem instr_693_omitted_sec : internalOmittedSectionFaults instr_693 = [] := by decide +kernel
theorem instr_693_missing_sub : internalMissingSubFaults instr_693 = [] := by decide +kernel
theorem instr_693_omitted_sub : internalOmittedSubFaults instr_693 = [] := by decide +kernel
theorem instr_693_external : externalFaults statuteIndex statuteIndexTree instr_693 = [] := by decide +kernel
theorem instr_693_defrefs : defRefFaults instr_693 = [] := by decide +kernel
theorem instr_693_dup_secs : duplicateSectionKeys instr_693 = [] := by decide +kernel
theorem instr_693_dup_subs : duplicateSubPaths instr_693 = [] := by decide +kernel
theorem instr_693_body_gaps : bodySectionGaps instr_693 = [] := by decide +kernel

-- ORD-IX-1962: Port Authorities Lands And Buildings (Recovery Of Possession) Ordinance, 1962
def instr_694_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:allotment", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authorized Officer", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:land or building", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:major port", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:port authority", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:unauthorized occupant", .inForce⟩, ⟨"i", .inForce⟩, ⟨"i/ii", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩]
def instr_694_defs : List String :=
  ["allotment", "Authorized Officer", "land or building", "major port", "port authority", "prescribed", "unauthorized occupant"]
def instr_694_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "2", 2, 1, "body"⟩, ⟨"body:4", "3", "", 2, 5, "body"⟩, ⟨"body:4", "5", "", 4, 3, "body"⟩, ⟨"body:4", "4", "1/b", 3, 2, "body"⟩, ⟨"body:4", "4", "2", 3, 3, "body"⟩, ⟨"body:5", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "3", "", 2, 5, "body"⟩, ⟨"body:6", "4", "", 3, 5, "body"⟩, ⟨"body:7", "3", "", 2, 5, "body"⟩, ⟨"body:7", "4", "", 3, 5, "body"⟩, ⟨"body:7", "7", "2", 6, 1, "body"⟩]
def instr_694_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1882", 76), ("body:2", "ACT-XV-1908", 414)]
def instr_694_defRefs : List (String × String × Nat) :=
  []
def instr_694 : Instr :=
  { code := "ORD-IX-1962",
    title := "Port Authorities Lands And Buildings (Recovery Of Possession) Ordinance, 1962",
    year := 1962,
    sections := instr_694_sections,
    defs := instr_694_defs,
    internalRefs := instr_694_internalRefs,
    externalRefs := instr_694_externalRefs,
    defRefs := instr_694_defRefs }
theorem instr_694_missing_sec : internalMissingSectionFaults instr_694 = [] := by decide +kernel
theorem instr_694_omitted_sec : internalOmittedSectionFaults instr_694 = [] := by decide +kernel
theorem instr_694_missing_sub : internalMissingSubFaults instr_694 = [] := by decide +kernel
theorem instr_694_omitted_sub : internalOmittedSubFaults instr_694 = [] := by decide +kernel
theorem instr_694_external : externalFaults statuteIndex statuteIndexTree instr_694 = [] := by decide +kernel
theorem instr_694_defrefs : defRefFaults instr_694 = [] := by decide +kernel
theorem instr_694_dup_secs : duplicateSectionKeys instr_694 = [] := by decide +kernel
theorem instr_694_dup_subs : duplicateSubPaths instr_694 = [] := by decide +kernel
theorem instr_694_body_gaps : bodySectionGaps instr_694 = [] := by decide +kernel

end PkLaw.Gen
