-- shard-weight: 76637 heavy=false
-- Generated shard pk-acts-01 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-XX-1975, ACT-XXI-2013, ACT-VII-1996, PO-12-1961, ACT-XL-2022, ORD-L-1980, ACT-III-1913, ORD-XLII-1980, ORD-CXIV-2002, ORD-LX-2002, ORD-II-1971, ACT-I-1937, ACT-XXVII-1940, ACT-XII-1884, ORD-CVII-2002, ORD-XII-1965, ACT-LXXVII-1975, ACT-XVII-2026, ACT-XLVIII-2021, ACT-XXXIX-1974, ACT-IX-2022, ORD-LXV-1962, ACT-XX-2017, ACT-VII-1909, ACT-III-1997, ACT-XXVII-1997, ACT-XIV-2015, ACT-VII-2010, ACT-XXX-2021, ACT-VII-1976, ACT-XXI-2024, ACT-I-2018, ACT-IX-2011, ACT-X-1940, ACT-XLVI-1975, ACT-XLV-1975, ACT-XV-1947, ORD-CXXII-2002, ACT-XI-1878, ACT-XIX-1937, ACT-XXXVIII-2025, ORD-IX-1971, ACT-V-2019, ACT-VII-1975, ORD-LXXX-2002, ORD-XXIII-2001, ORD-XXII-1979, ORD-V-2000, ACT-XVIII-1891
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

-- ACT-XX-1975: Abandoned Properties (Management) Act, 1975
def instr_1_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:abandoned property", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Administrator", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:specified person", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .omitted⟩, ⟨"2/l", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩]⟩,
   ⟨"body", "31", .omitted, []⟩]
def instr_1_defs : List String :=
  ["abandoned property", "Administrator", "Board", "prescribed", "rules", "specified person"]
def instr_1_internalRefs : List InternalRef :=
  [⟨"body:2", "5", "", 4, 2, "body"⟩, ⟨"body:2", "4", "", 3, 5, "body"⟩, ⟨"body:7", "13", "", 12, 6, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:13", "13", "3", 12, 2, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "2", 13, 3, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:18", "14", "", 13, 5, "body"⟩, ⟨"body:30", "16", "2/b", 15, 3, "body"⟩, ⟨"body:30", "16", "2/e", 15, 6, "body"⟩, ⟨"body:30", "13", "", 12, 6, "body"⟩, ⟨"body:30", "14", "", 13, 5, "body"⟩, ⟨"body:30", "13", "", 12, 6, "body"⟩]
def instr_1_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies (Shifting of Registered Office) Ordinance, 1972", 962), ("body:20", "ACT-V-1908", 165), ("body:20", "ACT-XLV-1860", 399), ("body:20", "ACT-XLV-1860", 399), ("body:20", "ACT-V-1898", 164), ("body:20", "ACT-V-1898", 164)]
def instr_1_defRefs : List (String × String × Nat) :=
  []
def instr_1 : Instr :=
  { code := "ACT-XX-1975",
    title := "Abandoned Properties (Management) Act, 1975",
    year := 1975,
    sections := instr_1_sections,
    defs := instr_1_defs,
    internalRefs := instr_1_internalRefs,
    externalRefs := instr_1_externalRefs,
    defRefs := instr_1_defRefs }
theorem instr_1_missing_sec : internalMissingSectionFaults instr_1 = [] := by decide +kernel
theorem instr_1_omitted_sec : internalOmittedSectionFaults instr_1 = [] := by decide +kernel
theorem instr_1_missing_sub : internalMissingSubFaults instr_1 = [] := by decide +kernel
theorem instr_1_omitted_sub : internalOmittedSubFaults instr_1 = [] := by decide +kernel
theorem instr_1_external : externalFaults statuteIndex statuteIndexTree instr_1 = [("body:2", "Companies (Shifting of Registered Office) Ordinance, 1972")] := by decide +kernel
theorem instr_1_defrefs : defRefFaults instr_1 = [] := by decide +kernel
theorem instr_1_dup_secs : duplicateSectionKeys instr_1 = [] := by decide +kernel
theorem instr_1_dup_subs : duplicateSubPaths instr_1 = [] := by decide +kernel
theorem instr_1_body_gaps : bodySectionGaps instr_1 = [] := by decide +kernel

-- ACT-XXI-2013: Abolition of the Discretionary Quotas in Housing Schemes Act, 2013
def instr_2_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:discretionary quota in housing schemes", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:housing scheme in the public sector", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:person", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩]
def instr_2_defs : List String :=
  ["discretionary quota in housing schemes", "housing scheme in the public sector", "person"]
def instr_2_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩]
def instr_2_externalRefs : List (String × String × Nat) :=
  []
def instr_2_defRefs : List (String × String × Nat) :=
  []
def instr_2 : Instr :=
  { code := "ACT-XXI-2013",
    title := "Abolition of the Discretionary Quotas in Housing Schemes Act, 2013",
    year := 2013,
    sections := instr_2_sections,
    defs := instr_2_defs,
    internalRefs := instr_2_internalRefs,
    externalRefs := instr_2_externalRefs,
    defRefs := instr_2_defRefs }
theorem instr_2_missing_sec : internalMissingSectionFaults instr_2 = [] := by decide +kernel
theorem instr_2_omitted_sec : internalOmittedSectionFaults instr_2 = [] := by decide +kernel
theorem instr_2_missing_sub : internalMissingSubFaults instr_2 = [] := by decide +kernel
theorem instr_2_omitted_sub : internalOmittedSubFaults instr_2 = [] := by decide +kernel
theorem instr_2_external : externalFaults statuteIndex statuteIndexTree instr_2 = [] := by decide +kernel
theorem instr_2_defrefs : defRefFaults instr_2 = [] := by decide +kernel
theorem instr_2_dup_secs : duplicateSectionKeys instr_2 = [] := by decide +kernel
theorem instr_2_dup_subs : duplicateSubPaths instr_2 = [] := by decide +kernel
theorem instr_2_body_gaps : bodySectionGaps instr_2 = [] := by decide +kernel

-- ACT-VII-1996: Abolition of the Punishment of Whipping Act, 1996
def instr_3_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:had", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩]
def instr_3_defs : List String :=
  ["had"]
def instr_3_internalRefs : List InternalRef :=
  []
def instr_3_externalRefs : List (String × String × Nat) :=
  [("body:4", "Whipping Act, 1909", 962)]
def instr_3_defRefs : List (String × String × Nat) :=
  []
def instr_3 : Instr :=
  { code := "ACT-VII-1996",
    title := "Abolition of the Punishment of Whipping Act, 1996",
    year := 1996,
    sections := instr_3_sections,
    defs := instr_3_defs,
    internalRefs := instr_3_internalRefs,
    externalRefs := instr_3_externalRefs,
    defRefs := instr_3_defRefs }
theorem instr_3_missing_sec : internalMissingSectionFaults instr_3 = [] := by decide +kernel
theorem instr_3_omitted_sec : internalOmittedSectionFaults instr_3 = [] := by decide +kernel
theorem instr_3_missing_sub : internalMissingSubFaults instr_3 = [] := by decide +kernel
theorem instr_3_omitted_sub : internalOmittedSubFaults instr_3 = [] := by decide +kernel
theorem instr_3_external : externalFaults statuteIndex statuteIndexTree instr_3 = [("body:4", "Whipping Act, 1909")] := by decide +kernel
theorem instr_3_defrefs : defRefFaults instr_3 = [] := by decide +kernel
theorem instr_3_dup_secs : duplicateSectionKeys instr_3 = [] := by decide +kernel
theorem instr_3_dup_subs : duplicateSubPaths instr_3 = [] := by decide +kernel
theorem instr_3_body_gaps : bodySectionGaps instr_3 = [] := by decide +kernel

-- PO-12-1961: Acceding State (Property) Order, 1961
def instr_4_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩]
def instr_4_defs : List String :=
  []
def instr_4_internalRefs : List InternalRef :=
  [⟨"body:5", "5", "1", 4, 0, "body"⟩]
def instr_4_externalRefs : List (String × String × Nat) :=
  [("body:2", "Rulers (Recognition of Successors) Order, 1960", 962)]
def instr_4_defRefs : List (String × String × Nat) :=
  []
def instr_4 : Instr :=
  { code := "PO-12-1961",
    title := "Acceding State (Property) Order, 1961",
    year := 1961,
    sections := instr_4_sections,
    defs := instr_4_defs,
    internalRefs := instr_4_internalRefs,
    externalRefs := instr_4_externalRefs,
    defRefs := instr_4_defRefs }
theorem instr_4_missing_sec : internalMissingSectionFaults instr_4 = [] := by decide +kernel
theorem instr_4_omitted_sec : internalOmittedSectionFaults instr_4 = [] := by decide +kernel
theorem instr_4_missing_sub : internalMissingSubFaults instr_4 = [] := by decide +kernel
theorem instr_4_omitted_sub : internalOmittedSubFaults instr_4 = [] := by decide +kernel
theorem instr_4_external : externalFaults statuteIndex statuteIndexTree instr_4 = [("body:2", "Rulers (Recognition of Successors) Order, 1960")] := by decide +kernel
theorem instr_4_defrefs : defRefFaults instr_4 = [] := by decide +kernel
theorem instr_4_dup_secs : duplicateSectionKeys instr_4 = [] := by decide +kernel
theorem instr_4_dup_subs : duplicateSubPaths instr_4 = [] := by decide +kernel
theorem instr_4_body_gaps : bodySectionGaps instr_4 = [] := by decide +kernel

-- ACT-XL-2022: Access to the Media (Deaf) Persons Act, 2022
def instr_5_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:broadcast media", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Cable TV", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:channel", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:Division concerned", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:electronic media", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:media", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:national broadcaster", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩]
def instr_5_defs : List String :=
  ["Authority", "Board", "broadcast media", "Cable TV", "channel", "Division concerned", "electronic media", "Government", "media", "member", "national broadcaster", "prescribed", "regulations", "rules"]
def instr_5_internalRefs : List InternalRef :=
  [⟨"body:2", "5", "", 4, 16, "body"⟩, ⟨"body:5", "5", "2/j", 4, 11, "body"⟩]
def instr_5_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XIII-2002", 798), ("body:2", "ORD-XIII-2002", 798)]
def instr_5_defRefs : List (String × String × Nat) :=
  []
def instr_5 : Instr :=
  { code := "ACT-XL-2022",
    title := "Access to the Media (Deaf) Persons Act, 2022",
    year := 2022,
    sections := instr_5_sections,
    defs := instr_5_defs,
    internalRefs := instr_5_internalRefs,
    externalRefs := instr_5_externalRefs,
    defRefs := instr_5_defRefs }
theorem instr_5_missing_sec : internalMissingSectionFaults instr_5 = [] := by decide +kernel
theorem instr_5_omitted_sec : internalOmittedSectionFaults instr_5 = [] := by decide +kernel
theorem instr_5_missing_sub : internalMissingSubFaults instr_5 = [] := by decide +kernel
theorem instr_5_omitted_sub : internalOmittedSubFaults instr_5 = [] := by decide +kernel
theorem instr_5_external : externalFaults statuteIndex statuteIndexTree instr_5 = [] := by decide +kernel
theorem instr_5_defrefs : defRefFaults instr_5 = [] := by decide +kernel
theorem instr_5_dup_secs : duplicateSectionKeys instr_5 = [] := by decide +kernel
theorem instr_5_dup_subs : duplicateSubPaths instr_5 = [] := by decide +kernel
theorem instr_5_body_gaps : bodySectionGaps instr_5 = [] := by decide +kernel

-- ORD-L-1980: Acting as Agents of Moallims (Prohibition) Ordinance, 1980
def instr_6_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:intending pilgrim", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Moallim", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩]
def instr_6_defs : List String :=
  ["intending pilgrim", "Moallim"]
def instr_6_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "2", 3, 7, "body"⟩]
def instr_6_externalRefs : List (String × String × Nat) :=
  []
def instr_6_defRefs : List (String × String × Nat) :=
  []
def instr_6 : Instr :=
  { code := "ORD-L-1980",
    title := "Acting as Agents of Moallims (Prohibition) Ordinance, 1980",
    year := 1980,
    sections := instr_6_sections,
    defs := instr_6_defs,
    internalRefs := instr_6_internalRefs,
    externalRefs := instr_6_externalRefs,
    defRefs := instr_6_defRefs }
theorem instr_6_missing_sec : internalMissingSectionFaults instr_6 = [] := by decide +kernel
theorem instr_6_omitted_sec : internalOmittedSectionFaults instr_6 = [] := by decide +kernel
theorem instr_6_missing_sub : internalMissingSubFaults instr_6 = [] := by decide +kernel
theorem instr_6_omitted_sub : internalOmittedSubFaults instr_6 = [] := by decide +kernel
theorem instr_6_external : externalFaults statuteIndex statuteIndexTree instr_6 = [] := by decide +kernel
theorem instr_6_defrefs : defRefFaults instr_6 = [] := by decide +kernel
theorem instr_6_dup_secs : duplicateSectionKeys instr_6 = [] := by decide +kernel
theorem instr_6_dup_subs : duplicateSubPaths instr_6 = [] := by decide +kernel
theorem instr_6_body_gaps : bodySectionGaps instr_6 = [] := by decide +kernel

-- ACT-III-1913: Administrator General's Act, 1913
def instr_7_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:assets", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:exempted person", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:the Government", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:Pakistani Christian", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:letters of administration", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:next-of-kin", .inForce⟩, ⟨"7", .omitted⟩, ⟨"8", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"9", .omitted⟩, ⟨"10", .omitted⟩, ⟨"11", .omitted⟩, ⟨"12", .omitted⟩, ⟨"13", .omitted⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩]⟩,
   ⟨"body", "6", .omitted, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"body", "15", .omitted, []⟩,
   ⟨"body", "16", .omitted, []⟩,
   ⟨"body", "17", .inForce, [⟨"c", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"d", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"prov", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"f", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/ff", .omitted⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .omitted, []⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "59A", .omitted, []⟩,
   ⟨"body", "60", .omitted, []⟩]
def instr_7_defs : List String :=
  ["assets", "exempted person", "the Government", "Pakistani Christian", "letters of administration", "next-of-kin", "prescribed"]
def instr_7_internalRefs : List InternalRef :=
  [⟨"body:12", "9", "", 8, 0, "body"⟩, ⟨"body:12", "10", "", 9, 1, "body"⟩, ⟨"body:12", "11", "", 10, 5, "body"⟩, ⟨"body:13", "9", "", 8, 0, "body"⟩, ⟨"body:13", "10", "", 9, 1, "body"⟩, ⟨"body:13", "11", "", 10, 5, "body"⟩, ⟨"body:19", "11", "2/c", 10, 4, "body"⟩, ⟨"body:28", "28", "1", 27, 0, "body"⟩, ⟨"body:32", "31", "", 30, 3, "body"⟩, ⟨"body:32", "31", "", 30, 3, "body"⟩, ⟨"body:33", "31", "", 30, 3, "body"⟩, ⟨"body:33", "32", "", 31, 1, "body"⟩, ⟨"body:34", "31", "", 30, 3, "body"⟩, ⟨"body:34", "32", "", 31, 1, "body"⟩, ⟨"body:34", "32", "", 31, 1, "body"⟩, ⟨"body:35", "31", "", 30, 3, "body"⟩, ⟨"body:35", "32", "", 31, 1, "body"⟩, ⟨"body:36", "35", "", 34, 2, "body"⟩, ⟨"body:37", "31", "", 30, 3, "body"⟩, ⟨"body:37", "32", "", 31, 1, "body"⟩, ⟨"body:37", "35", "", 34, 2, "body"⟩, ⟨"body:38", "31", "", 30, 3, "body"⟩, ⟨"body:38", "32", "", 31, 1, "body"⟩, ⟨"body:38", "31", "", 30, 3, "body"⟩, ⟨"body:38", "32", "", 31, 1, "body"⟩, ⟨"body:43", "42", "", 41, 3, "body"⟩, ⟨"body:50", "46", "", 45, 6, "body"⟩]
def instr_7_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIX-1925", 630), ("body:27", "ACT-II-1913", 29), ("body:31", "ACT-XIX-1925", 359), ("body:31", "ACT-XIX-1925", 359), ("body:41", "ACT-V-1908", 165), ("body:42", "Administrator General's Act, 1874", 962), ("body:46", "ACT-V-1908", 165), ("body:46", "ACT-XLV-1860", 399), ("body:54", "ACT-XXXIX-1925", 630), ("body:54", "ACT-XXXIX-1925", 630), ("body:54", "ACT-XXXIX-1925", 630), ("body:55", "ACT-XXXIX-1925", 630), ("body:55", "Companies Act, 1913", 962), ("body:59", "ACT-XVI-1908", 433)]
def instr_7_defRefs : List (String × String × Nat) :=
  []
def instr_7 : Instr :=
  { code := "ACT-III-1913",
    title := "Administrator General's Act, 1913",
    year := 1913,
    sections := instr_7_sections,
    defs := instr_7_defs,
    internalRefs := instr_7_internalRefs,
    externalRefs := instr_7_externalRefs,
    defRefs := instr_7_defRefs }
theorem instr_7_missing_sec : internalMissingSectionFaults instr_7 = [] := by decide +kernel
theorem instr_7_omitted_sec : internalOmittedSectionFaults instr_7 = [] := by decide +kernel
theorem instr_7_missing_sub : internalMissingSubFaults instr_7 = [] := by decide +kernel
theorem instr_7_omitted_sub : internalOmittedSubFaults instr_7 = [] := by decide +kernel
theorem instr_7_external : externalFaults statuteIndex statuteIndexTree instr_7 = [("body:42", "Administrator General's Act, 1874"), ("body:55", "Companies Act, 1913")] := by decide +kernel
theorem instr_7_defrefs : defRefFaults instr_7 = [] := by decide +kernel
theorem instr_7_dup_secs : duplicateSectionKeys instr_7 = [] := by decide +kernel
theorem instr_7_dup_subs : duplicateSubPaths instr_7 = [] := by decide +kernel
theorem instr_7_body_gaps : bodySectionGaps instr_7 = [] := by decide +kernel

-- ORD-XLII-1980: Admiralty Jurisdiction of High Courts Ordinance, 1980
def instr_8_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:aircraft", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:cause", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:goods", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:internal waters", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:master", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Merchant Shipping Acts", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:party", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:port", .inForce⟩, ⟨"def:limits of a port", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:proceedings", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:ship", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:territorial waters", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_8_defs : List String :=
  ["aircraft", "cause", "goods", "internal waters", "master", "Merchant Shipping Acts", "party", "port", "limits of a port", "proceedings", "ship", "territorial waters"]
def instr_8_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "2/b", 2, 3, "body"⟩, ⟨"body:3", "3", "2/i", 2, 10, "body"⟩, ⟨"body:4", "5", "", 4, 9, "body"⟩, ⟨"body:4", "3", "2/a", 2, 2, "body"⟩, ⟨"body:4", "3", "2/b", 2, 3, "body"⟩, ⟨"body:4", "3", "2/c", 2, 4, "body"⟩, ⟨"body:4", "3", "2/d", 2, 5, "body"⟩, ⟨"body:4", "3", "2/i", 2, 10, "body"⟩, ⟨"body:4", "3", "2/r", 2, 19, "body"⟩, ⟨"body:4", "3", "2/e", 2, 6, "body"⟩, ⟨"body:4", "3", "2/f", 2, 7, "body"⟩, ⟨"body:4", "3", "2/g", 2, 8, "body"⟩, ⟨"body:4", "3", "2/h", 2, 9, "body"⟩, ⟨"body:4", "3", "2/j", 2, 11, "body"⟩, ⟨"body:4", "3", "2/k", 2, 12, "body"⟩, ⟨"body:4", "3", "2/l", 2, 13, "body"⟩, ⟨"body:4", "3", "2/m", 2, 14, "body"⟩, ⟨"body:4", "3", "2/n", 2, 15, "body"⟩, ⟨"body:4", "3", "2/o", 2, 16, "body"⟩, ⟨"body:4", "3", "2/p", 2, 17, "body"⟩, ⟨"body:4", "3", "2/q", 2, 18, "body"⟩, ⟨"body:4", "3", "2/n", 2, 15, "body"⟩, ⟨"body:4", "4", "4", 3, 4, "body"⟩, ⟨"body:4", "4", "5", 3, 7, "body"⟩, ⟨"body:5", "5", "2", 4, 4, "body"⟩, ⟨"body:5", "5", "1/a", 4, 1, "body"⟩, ⟨"body:5", "5", "1/b", 4, 2, "body"⟩, ⟨"body:5", "5", "1/c", 4, 3, "body"⟩]
def instr_8_externalRefs : List (String × String × Nat) :=
  [("body:2", "Merchant Shipping Act, 1894", 962), ("body:3", "ORD-XXXII-1960", 915), ("body:3", "Merchant Shipping Act, 1973", 962), ("body:3", "Merchant Shipping Act, 1923", 962), ("body:3", "Merchant Shipping Act, 1923", 962), ("body:5", "Merchant Shipping Act, 1923", 962), ("body:9", "Courts of Admiralty (Pakistan) Act, 1891", 962), ("body:9", "Admiralty Court Act, 1840", 962), ("body:9", "Admiralty Court Act, 1861", 962)]
def instr_8_defRefs : List (String × String × Nat) :=
  []
def instr_8 : Instr :=
  { code := "ORD-XLII-1980",
    title := "Admiralty Jurisdiction of High Courts Ordinance, 1980",
    year := 1980,
    sections := instr_8_sections,
    defs := instr_8_defs,
    internalRefs := instr_8_internalRefs,
    externalRefs := instr_8_externalRefs,
    defRefs := instr_8_defRefs }
theorem instr_8_missing_sec : internalMissingSectionFaults instr_8 = [] := by decide +kernel
theorem instr_8_omitted_sec : internalOmittedSectionFaults instr_8 = [] := by decide +kernel
theorem instr_8_missing_sub : internalMissingSubFaults instr_8 = [] := by decide +kernel
theorem instr_8_omitted_sub : internalOmittedSubFaults instr_8 = [] := by decide +kernel
theorem instr_8_external : externalFaults statuteIndex statuteIndexTree instr_8 = [("body:2", "Merchant Shipping Act, 1894"), ("body:3", "Merchant Shipping Act, 1973"), ("body:3", "Merchant Shipping Act, 1923"), ("body:3", "Merchant Shipping Act, 1923"), ("body:5", "Merchant Shipping Act, 1923"), ("body:9", "Courts of Admiralty (Pakistan) Act, 1891"), ("body:9", "Admiralty Court Act, 1840"), ("body:9", "Admiralty Court Act, 1861")] := by decide +kernel
theorem instr_8_defrefs : defRefFaults instr_8 = [] := by decide +kernel
theorem instr_8_dup_secs : duplicateSectionKeys instr_8 = [] := by decide +kernel
theorem instr_8_dup_subs : duplicateSubPaths instr_8 = [] := by decide +kernel
theorem instr_8_body_gaps : bodySectionGaps instr_8 = [] := by decide +kernel

-- ORD-CXIV-2002: Agha Khan University Examination Board Ordinance, 2002
def instr_9_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Board of Trustees", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Certificate", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Certification", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Examinations", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:Examination Board", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_9_defs : List String :=
  ["Board of Trustees", "Certificate", "Certification", "Examinations", "Examination Board", "Prescribed", "University"]
def instr_9_internalRefs : List InternalRef :=
  [⟨"body:2", "10", "", 9, 2, "body"⟩]
def instr_9_externalRefs : List (String × String × Nat) :=
  [("body:2", "Agha Khan University Order, 1983", 962), ("body:2", "Agha Khan University Order, 1983", 962)]
def instr_9_defRefs : List (String × String × Nat) :=
  []
def instr_9 : Instr :=
  { code := "ORD-CXIV-2002",
    title := "Agha Khan University Examination Board Ordinance, 2002",
    year := 2002,
    sections := instr_9_sections,
    defs := instr_9_defs,
    internalRefs := instr_9_internalRefs,
    externalRefs := instr_9_externalRefs,
    defRefs := instr_9_defRefs }
theorem instr_9_missing_sec : internalMissingSectionFaults instr_9 = [] := by decide +kernel
theorem instr_9_omitted_sec : internalOmittedSectionFaults instr_9 = [] := by decide +kernel
theorem instr_9_missing_sub : internalMissingSubFaults instr_9 = [] := by decide +kernel
theorem instr_9_omitted_sub : internalOmittedSubFaults instr_9 = [] := by decide +kernel
theorem instr_9_external : externalFaults statuteIndex statuteIndexTree instr_9 = [("body:2", "Agha Khan University Order, 1983"), ("body:2", "Agha Khan University Order, 1983")] := by decide +kernel
theorem instr_9_defrefs : defRefFaults instr_9 = [] := by decide +kernel
theorem instr_9_dup_secs : duplicateSectionKeys instr_9 = [] := by decide +kernel
theorem instr_9_dup_subs : duplicateSubPaths instr_9 = [] := by decide +kernel
theorem instr_9_body_gaps : bodySectionGaps instr_9 = [] := by decide +kernel

-- ORD-LX-2002: Agricultural Development Bank of Pakistan (Reorganization and Conversion) Ordinance, 2002
def instr_10_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:ADBP", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:assets", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Company", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:contracts", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:deposits", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:effective date", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:liabilities", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:Order", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:proceedings", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:transfer", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:undertaking", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩]
def instr_10_defs : List String :=
  ["ADBP", "assets", "Company", "contracts", "deposits", "effective date", "liabilities", "Order", "proceedings", "transfer", "undertaking"]
def instr_10_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 0, "body"⟩, ⟨"body:2", "4", "1", 3, 0, "body"⟩, ⟨"body:2", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩]
def instr_10_externalRefs : List (String × String × Nat) :=
  [("body:2", "Agricultural Development Bank Ordinance, 1961", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:3", "Companies Ordinance, 1984", 962), ("body:4", "ACT-II-1899", 26), ("body:4", "Companies Ordinance, 1984", 962), ("body:7", "Agricultural Development Bank Ordinance, 1961", 962), ("body:12", "Agricultural Development Bank Ordinance, 1961", 962)]
def instr_10_defRefs : List (String × String × Nat) :=
  []
def instr_10 : Instr :=
  { code := "ORD-LX-2002",
    title := "Agricultural Development Bank of Pakistan (Reorganization and Conversion) Ordinance, 2002",
    year := 2002,
    sections := instr_10_sections,
    defs := instr_10_defs,
    internalRefs := instr_10_internalRefs,
    externalRefs := instr_10_externalRefs,
    defRefs := instr_10_defRefs }
theorem instr_10_missing_sec : internalMissingSectionFaults instr_10 = [] := by decide +kernel
theorem instr_10_omitted_sec : internalOmittedSectionFaults instr_10 = [] := by decide +kernel
theorem instr_10_missing_sub : internalMissingSubFaults instr_10 = [] := by decide +kernel
theorem instr_10_omitted_sub : internalOmittedSubFaults instr_10 = [] := by decide +kernel
theorem instr_10_external : externalFaults statuteIndex statuteIndexTree instr_10 = [("body:2", "Agricultural Development Bank Ordinance, 1961"), ("body:2", "Companies Ordinance, 1984"), ("body:3", "Companies Ordinance, 1984"), ("body:4", "Companies Ordinance, 1984"), ("body:7", "Agricultural Development Bank Ordinance, 1961"), ("body:12", "Agricultural Development Bank Ordinance, 1961")] := by decide +kernel
theorem instr_10_defrefs : defRefFaults instr_10 = [] := by decide +kernel
theorem instr_10_dup_secs : duplicateSectionKeys instr_10 = [] := by decide +kernel
theorem instr_10_dup_subs : duplicateSubPaths instr_10 = [] := by decide +kernel
theorem instr_10_body_gaps : bodySectionGaps instr_10 = [] := by decide +kernel

-- ORD-II-1971: Agricultural Pesticides Ordinance, 1971
def instr_11_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:advertise", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:formulation", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:fungi", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Government Analyst", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:guarantee", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Inspector", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:ingredient", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:insect", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:label", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:package", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:pesticide", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:registered", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:registration number", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/rr", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:weed", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "21A", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26A", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/e/i", .inForce⟩, ⟨"2/e/ii", .inForce⟩, ⟨"2/e/iii", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/n/i", .inForce⟩, ⟨"2/n/ii", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩]
def instr_11_defs : List String :=
  ["advertise", "Committee", "formulation", "fungi", "Government Analyst", "guarantee", "Inspector", "ingredient", "insect", "label", "package", "pesticide", "prescribed", "registered", "registration number", "rules", "weed"]
def instr_11_internalRefs : List InternalRef :=
  [⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:17", "16", "", 15, 0, "body"⟩, ⟨"body:18", "17", "2", 16, 2, "body"⟩, ⟨"body:18", "18", "2", 17, 1, "body"⟩, ⟨"body:18", "18", "3", 17, 2, "body"⟩, ⟨"body:19", "18", "", 17, 6, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:20", "20", "2", 19, 1, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:22", "21", "", 20, 4, "body"⟩, ⟨"body:23", "23", "a", 23, 0, "body"⟩, ⟨"body:23", "23", "b", 23, 1, "body"⟩, ⟨"body:23", "23", "c", 23, 2, "body"⟩, ⟨"body:24", "24", "1", 24, 0, "body"⟩]
def instr_11_externalRefs : List (String × String × Nat) :=
  [("body:2", "Pension Act, 1919", 962), ("body:3", "ACT-XXXI-1976", 603), ("body:26", "ACT-V-1898", 164), ("body:27", "ACT-V-1898", 164)]
def instr_11_defRefs : List (String × String × Nat) :=
  []
def instr_11 : Instr :=
  { code := "ORD-II-1971",
    title := "Agricultural Pesticides Ordinance, 1971",
    year := 1971,
    sections := instr_11_sections,
    defs := instr_11_defs,
    internalRefs := instr_11_internalRefs,
    externalRefs := instr_11_externalRefs,
    defRefs := instr_11_defRefs }
theorem instr_11_missing_sec : internalMissingSectionFaults instr_11 = [] := by decide +kernel
theorem instr_11_omitted_sec : internalOmittedSectionFaults instr_11 = [] := by decide +kernel
theorem instr_11_missing_sub : internalMissingSubFaults instr_11 = [] := by decide +kernel
theorem instr_11_omitted_sub : internalOmittedSubFaults instr_11 = [] := by decide +kernel
theorem instr_11_external : externalFaults statuteIndex statuteIndexTree instr_11 = [("body:2", "Pension Act, 1919")] := by decide +kernel
theorem instr_11_defrefs : defRefFaults instr_11 = [] := by decide +kernel
theorem instr_11_dup_secs : duplicateSectionKeys instr_11 = [] := by decide +kernel
theorem instr_11_dup_subs : duplicateSubPaths instr_11 = [] := by decide +kernel
theorem instr_11_body_gaps : bodySectionGaps instr_11 = [] := by decide +kernel

-- ACT-I-1937: Agricultural Produce (Grading and Marketing) Act, 1937
def instr_12_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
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
   ⟨"sch1", "24", .inForce, []⟩,
   ⟨"sch1", "26", .inForce, []⟩,
   ⟨"sch1", "27", .inForce, []⟩,
   ⟨"sch1", "28", .inForce, []⟩,
   ⟨"sch1", "29", .inForce, []⟩,
   ⟨"sch1", "30", .inForce, []⟩,
   ⟨"sch1", "31", .inForce, []⟩]
def instr_12_defs : List String :=
  []
def instr_12_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "d", 2, 2, "body"⟩, ⟨"body:4", "3", "", 2, 6, "body"⟩]
def instr_12_externalRefs : List (String × String × Nat) :=
  []
def instr_12_defRefs : List (String × String × Nat) :=
  []
def instr_12 : Instr :=
  { code := "ACT-I-1937",
    title := "Agricultural Produce (Grading and Marketing) Act, 1937",
    year := 1937,
    sections := instr_12_sections,
    defs := instr_12_defs,
    internalRefs := instr_12_internalRefs,
    externalRefs := instr_12_externalRefs,
    defRefs := instr_12_defRefs }
theorem instr_12_missing_sec : internalMissingSectionFaults instr_12 = [] := by decide +kernel
theorem instr_12_omitted_sec : internalOmittedSectionFaults instr_12 = [] := by decide +kernel
theorem instr_12_missing_sub : internalMissingSubFaults instr_12 = [] := by decide +kernel
theorem instr_12_omitted_sub : internalOmittedSubFaults instr_12 = [] := by decide +kernel
theorem instr_12_external : externalFaults statuteIndex statuteIndexTree instr_12 = [] := by decide +kernel
theorem instr_12_defrefs : defRefFaults instr_12 = [] := by decide +kernel
theorem instr_12_dup_secs : duplicateSectionKeys instr_12 = [] := by decide +kernel
theorem instr_12_dup_subs : duplicateSubPaths instr_12 = [] := by decide +kernel
theorem instr_12_body_gaps : bodySectionGaps instr_12 = [] := by decide +kernel

-- ACT-XXVII-1940: Agricultural Produce Cess Act, 1940
def instr_13_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .omitted, []⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "5A", .omitted, []⟩,
   ⟨"body", "5B", .omitted, []⟩,
   ⟨"body", "5C", .omitted, []⟩,
   ⟨"body", "6", .omitted, []⟩,
   ⟨"body", "6A", .omitted, []⟩,
   ⟨"body", "6B", .omitted, []⟩,
   ⟨"body", "6C", .omitted, []⟩,
   ⟨"body", "6D", .omitted, []⟩,
   ⟨"body", "7", .omitted, []⟩,
   ⟨"body", "8", .omitted, []⟩,
   ⟨"body", "9", .omitted, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .omitted, []⟩,
   ⟨"body", "12", .inForce, []⟩,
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
   ⟨"sch1", "21", .inForce, []⟩]
def instr_13_defs : List String :=
  []
def instr_13_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "", 2, 3, "body"⟩, ⟨"body:12", "10", "", 16, 2, "body"⟩]
def instr_13_externalRefs : List (String × String × Nat) :=
  []
def instr_13_defRefs : List (String × String × Nat) :=
  []
def instr_13 : Instr :=
  { code := "ACT-XXVII-1940",
    title := "Agricultural Produce Cess Act, 1940",
    year := 1940,
    sections := instr_13_sections,
    defs := instr_13_defs,
    internalRefs := instr_13_internalRefs,
    externalRefs := instr_13_externalRefs,
    defRefs := instr_13_defRefs }
theorem instr_13_missing_sec : internalMissingSectionFaults instr_13 = [] := by decide +kernel
theorem instr_13_omitted_sec : internalOmittedSectionFaults instr_13 = [] := by decide +kernel
theorem instr_13_missing_sub : internalMissingSubFaults instr_13 = [] := by decide +kernel
theorem instr_13_omitted_sub : internalOmittedSubFaults instr_13 = [] := by decide +kernel
theorem instr_13_external : externalFaults statuteIndex statuteIndexTree instr_13 = [] := by decide +kernel
theorem instr_13_defrefs : defRefFaults instr_13 = [] := by decide +kernel
theorem instr_13_dup_secs : duplicateSectionKeys instr_13 = [] := by decide +kernel
theorem instr_13_dup_subs : duplicateSubPaths instr_13 = [] := by decide +kernel
theorem instr_13_body_gaps : bodySectionGaps instr_13 = [] := by decide +kernel

-- ACT-XII-1884: Agriculturists Loans Act, 1884
def instr_14_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "3", .repealed, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩]
def instr_14_defs : List String :=
  []
def instr_14_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 0, "body"⟩]
def instr_14_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-XIX-1883", 357)]
def instr_14_defRefs : List (String × String × Nat) :=
  []
def instr_14 : Instr :=
  { code := "ACT-XII-1884",
    title := "Agriculturists Loans Act, 1884",
    year := 1884,
    sections := instr_14_sections,
    defs := instr_14_defs,
    internalRefs := instr_14_internalRefs,
    externalRefs := instr_14_externalRefs,
    defRefs := instr_14_defRefs }
theorem instr_14_missing_sec : internalMissingSectionFaults instr_14 = [] := by decide +kernel
theorem instr_14_omitted_sec : internalOmittedSectionFaults instr_14 = [("body:2", "3")] := by decide +kernel
theorem instr_14_missing_sub : internalMissingSubFaults instr_14 = [] := by decide +kernel
theorem instr_14_omitted_sub : internalOmittedSubFaults instr_14 = [] := by decide +kernel
theorem instr_14_external : externalFaults statuteIndex statuteIndexTree instr_14 = [] := by decide +kernel
theorem instr_14_defrefs : defRefFaults instr_14 = [] := by decide +kernel
theorem instr_14_dup_secs : duplicateSectionKeys instr_14 = [] := by decide +kernel
theorem instr_14_dup_subs : duplicateSubPaths instr_14 = [] := by decide +kernel
theorem instr_14_body_gaps : bodySectionGaps instr_14 = [] := by decide +kernel

-- ORD-CVII-2002: Air University Ordinance, 2002
def instr_15_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:affiliated institutions", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:constituent units", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Director Academic Affairs", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Director Examinations", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Director Finance", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Director Research and Development", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:Head", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:Pro-Chancellor", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/k", .inForce⟩, ⟨"3/m", .inForce⟩, ⟨"3/n", .inForce⟩, ⟨"3/o", .inForce⟩, ⟨"3/p", .inForce⟩, ⟨"3/q", .inForce⟩, ⟨"3/r", .inForce⟩, ⟨"3/s", .inForce⟩, ⟨"3/t", .inForce⟩, ⟨"3/u", .inForce⟩, ⟨"3/v", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/j", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/k", .inForce⟩, ⟨"3/m", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_15_sections_1 : List Section :=
  [⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_15_sections : List Section :=
  instr_15_sections_0 ++ (instr_15_sections_1)
def instr_15_defs : List String :=
  ["Academic Council", "affiliated institutions", "Authority", "Board", "Chancellor", "Committee", "constituent units", "Director Academic Affairs", "Director Examinations", "Director Finance", "Director Research and Development", "Head", "Institute", "prescribed", "Pro-Chancellor", "Registrar", "University", "Vice-Chancellor"]
def instr_15_internalRefs : List InternalRef :=
  [⟨"body:2", "24", "", 23, 5, "body"⟩, ⟨"body:2", "18", "", 17, 8, "body"⟩, ⟨"body:2", "19", "", 18, 19, "body"⟩, ⟨"body:2", "23", "", 22, 23, "body"⟩, ⟨"body:2", "12", "", 11, 2, "body"⟩, ⟨"body:2", "13", "", 12, 2, "body"⟩, ⟨"body:2", "14", "", 13, 2, "body"⟩, ⟨"body:2", "9", "", 8, 3, "body"⟩, ⟨"body:2", "10", "", 9, 16, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:39", "39", "1", 38, 0, "body"⟩, ⟨"body:44", "44", "1", 43, 0, "body"⟩]
def instr_15_externalRefs : List (String × String × Nat) :=
  [("body:39", "ACT-XIX-1925", 359)]
def instr_15_defRefs : List (String × String × Nat) :=
  []
def instr_15 : Instr :=
  { code := "ORD-CVII-2002",
    title := "Air University Ordinance, 2002",
    year := 2002,
    sections := instr_15_sections,
    defs := instr_15_defs,
    internalRefs := instr_15_internalRefs,
    externalRefs := instr_15_externalRefs,
    defRefs := instr_15_defRefs }
theorem instr_15_missing_sec : internalMissingSectionFaults instr_15 = [] := by decide +kernel
theorem instr_15_omitted_sec : internalOmittedSectionFaults instr_15 = [] := by decide +kernel
theorem instr_15_missing_sub : internalMissingSubFaults instr_15 = [] := by decide +kernel
theorem instr_15_omitted_sub : internalOmittedSubFaults instr_15 = [] := by decide +kernel
theorem instr_15_external : externalFaults statuteIndex statuteIndexTree instr_15 = [] := by decide +kernel
theorem instr_15_defrefs : defRefFaults instr_15 = [] := by decide +kernel
theorem instr_15_dup_secs : duplicateSectionKeys instr_15 = [] := by decide +kernel
def instr_15_dup_subs_expected_0 : List (String × String) := [("body:2", "h")]
theorem instr_15_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_15_sections_0, [], [], [], []⟩ = instr_15_dup_subs_expected_0 := by decide +kernel
def instr_15_dup_subs_expected_1 : List (String × String) := []
theorem instr_15_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_15_sections_1, [], [], [], []⟩ = instr_15_dup_subs_expected_1 := by decide +kernel
theorem instr_15_dup_subs : duplicateSubPaths instr_15 = instr_15_dup_subs_expected_0 ++ (instr_15_dup_subs_expected_1) := ((splitDupSub instr_15_sections_0 (instr_15_sections_1)).trans (appEq instr_15_dup_subs_0 instr_15_dup_subs_1))
theorem instr_15_body_gaps : bodySectionGaps instr_15 = [] := by decide +kernel

-- ORD-XII-1965: AirCraft (Removal of Danger to Safety) Ordinance, 1965
def instr_16_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:airfield", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:specified area", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩]
def instr_16_defs : List String :=
  ["airfield", "specified area"]
def instr_16_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "2", 2, 1, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "3", "1", 2, 0, "body"⟩]
def instr_16_externalRefs : List (String × String × Nat) :=
  []
def instr_16_defRefs : List (String × String × Nat) :=
  []
def instr_16 : Instr :=
  { code := "ORD-XII-1965",
    title := "AirCraft (Removal of Danger to Safety) Ordinance, 1965",
    year := 1965,
    sections := instr_16_sections,
    defs := instr_16_defs,
    internalRefs := instr_16_internalRefs,
    externalRefs := instr_16_externalRefs,
    defRefs := instr_16_defRefs }
theorem instr_16_missing_sec : internalMissingSectionFaults instr_16 = [] := by decide +kernel
theorem instr_16_omitted_sec : internalOmittedSectionFaults instr_16 = [] := by decide +kernel
theorem instr_16_missing_sub : internalMissingSubFaults instr_16 = [] := by decide +kernel
theorem instr_16_omitted_sub : internalOmittedSubFaults instr_16 = [] := by decide +kernel
theorem instr_16_external : externalFaults statuteIndex statuteIndexTree instr_16 = [] := by decide +kernel
theorem instr_16_defrefs : defRefFaults instr_16 = [] := by decide +kernel
theorem instr_16_dup_secs : duplicateSectionKeys instr_16 = [] := by decide +kernel
theorem instr_16_dup_subs : duplicateSubPaths instr_16 = [] := by decide +kernel
theorem instr_16_body_gaps : bodySectionGaps instr_16 = [] := by decide +kernel

-- ACT-LXXVII-1975: Airports Security Force Act, 1975
def instr_17_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:aerodrome", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:aircraft", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:airport", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:air service", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:air side", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:competent authority", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Force", .inForce⟩, ⟨"i", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:officer", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:operator", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:purposes of civil aviation", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7B", .inForce, []⟩,
   ⟨"body", "7C", .inForce, []⟩,
   ⟨"body", "7D", .inForce, []⟩,
   ⟨"body", "7E", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7F", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7G", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"b", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .omitted, []⟩]
def instr_17_defs : List String :=
  ["aerodrome", "aircraft", "airport", "air service", "air side", "competent authority", "Force", "member", "officer", "operator", "prescribed", "purposes of civil aviation", "regulations", "rules"]
def instr_17_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 8, "body"⟩, ⟨"body:4", "4", "4", 3, 3, "body"⟩, ⟨"body:7A", "7F", "1", 12, 0, "body"⟩, ⟨"body:7A", "7F", "2", 12, 1, "body"⟩, ⟨"body:7A", "7A", "2", 7, 1, "body"⟩, ⟨"body:9", "11", "", 17, 2, "body"⟩]
def instr_17_externalRefs : List (String × String × Nat) :=
  [("body:6", "ACT-IV-1969", 87), ("body:6", "PO-22-2002", 956), ("body:6", "ACT-V-1898", 164), ("body:7A", "ACT-XXXIX-1952", 632), ("body:7A", "ACT-XXXIX-1952", 632)]
def instr_17_defRefs : List (String × String × Nat) :=
  []
def instr_17 : Instr :=
  { code := "ACT-LXXVII-1975",
    title := "Airports Security Force Act, 1975",
    year := 1975,
    sections := instr_17_sections,
    defs := instr_17_defs,
    internalRefs := instr_17_internalRefs,
    externalRefs := instr_17_externalRefs,
    defRefs := instr_17_defRefs }
theorem instr_17_missing_sec : internalMissingSectionFaults instr_17 = [] := by decide +kernel
theorem instr_17_omitted_sec : internalOmittedSectionFaults instr_17 = [] := by decide +kernel
theorem instr_17_missing_sub : internalMissingSubFaults instr_17 = [] := by decide +kernel
theorem instr_17_omitted_sub : internalOmittedSubFaults instr_17 = [] := by decide +kernel
theorem instr_17_external : externalFaults statuteIndex statuteIndexTree instr_17 = [] := by decide +kernel
theorem instr_17_defrefs : defRefFaults instr_17 = [] := by decide +kernel
theorem instr_17_dup_secs : duplicateSectionKeys instr_17 = [] := by decide +kernel
theorem instr_17_dup_subs : duplicateSubPaths instr_17 = [] := by decide +kernel
theorem instr_17_body_gaps : bodySectionGaps instr_17 = [] := by decide +kernel

-- ACT-XVII-2026: Akhuwat Institute Kasur Act, 2026
def instr_18_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Board of Directors", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Board of Governors", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Constituent College", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Institute Teacher", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Patron", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:Rector", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Representation Committees", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Society", .inForce⟩, ⟨"x", .inForce⟩, ⟨"y", .inForce⟩, ⟨"def:Teachers", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/j", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩]
def instr_18_sections_1 : List Section :=
  [⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/k", .inForce⟩, ⟨"3/l", .inForce⟩, ⟨"3/m", .inForce⟩, ⟨"3/n", .inForce⟩, ⟨"3/o", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"1/b/viii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/n/i", .inForce⟩, ⟨"2/n/ii", .inForce⟩, ⟨"2/n/iii", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩, ⟨"2/x", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, []⟩]
def instr_18_sections_2 : List Section :=
  [⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩]
def instr_18_sections : List Section :=
  instr_18_sections_0 ++ (instr_18_sections_1 ++ (instr_18_sections_2))
def instr_18_defs : List String :=
  ["Academic Council", "Authority", "Board of Directors", "Board of Governors", "Chancellor", "Commission", "Constituent College", "Dean", "Department", "Director", "Faculty", "Government", "Institute", "Institute Teacher", "Patron", "Prescribed", "Rector", "Representation Committees", "Review Panel", "Search Committee", "Schedule", "Society", "Teachers"]
def instr_18_internalRefs : List InternalRef :=
  [⟨"body:2", "24", "", 23, 15, "body"⟩, ⟨"body:2", "32", "", 31, 14, "body"⟩, ⟨"body:3", "7", "", 6, 14, "body"⟩, ⟨"body:13", "13", "1/a", 12, 1, "body"⟩, ⟨"body:13", "13", "1/b", 12, 2, "body"⟩, ⟨"body:26", "31", "", 30, 12, "body"⟩, ⟨"body:26", "32", "", 31, 14, "body"⟩, ⟨"body:28", "32", "", 31, 14, "body"⟩, ⟨"body:28", "28", "1/f", 27, 6, "body"⟩, ⟨"body:28", "28", "1/n", 27, 14, "body"⟩, ⟨"body:30", "28", "", 27, 20, "body"⟩, ⟨"body:32", "25", "", 24, 5, "body"⟩, ⟨"body:32", "25", "", 24, 5, "body"⟩, ⟨"body:32", "28", "", 27, 20, "body"⟩, ⟨"body:34", "34", "1/a", 33, 1, "body"⟩, ⟨"body:34", "34", "1/l", 33, 12, "body"⟩, ⟨"body:35", "6", "1", 5, 0, "body"⟩, ⟨"body:35", "35", "1/h", 34, 8, "body"⟩, ⟨"body:48", "34", "", 33, 17, "body"⟩, ⟨"body:48", "35", "", 34, 12, "body"⟩]
def instr_18_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:2", "ACT-XXI-1860", 494), ("body:3", "Higher Education Commission Act, 2002", 962), ("body:29", "ACT-II-1882", 23)]
def instr_18_defRefs : List (String × String × Nat) :=
  []
def instr_18 : Instr :=
  { code := "ACT-XVII-2026",
    title := "Akhuwat Institute Kasur Act, 2026",
    year := 2026,
    sections := instr_18_sections,
    defs := instr_18_defs,
    internalRefs := instr_18_internalRefs,
    externalRefs := instr_18_externalRefs,
    defRefs := instr_18_defRefs }
theorem instr_18_missing_sec : internalMissingSectionFaults instr_18 = [] := by decide +kernel
theorem instr_18_omitted_sec : internalOmittedSectionFaults instr_18 = [] := by decide +kernel
theorem instr_18_missing_sub : internalMissingSubFaults instr_18 = [] := by decide +kernel
theorem instr_18_omitted_sub : internalOmittedSubFaults instr_18 = [] := by decide +kernel
theorem instr_18_external : externalFaults statuteIndex statuteIndexTree instr_18 = [("body:3", "Higher Education Commission Act, 2002")] := by decide +kernel
theorem instr_18_defrefs : defRefFaults instr_18 = [] := by decide +kernel
theorem instr_18_dup_secs : duplicateSectionKeys instr_18 = [] := by decide +kernel
def instr_18_dup_subs_expected_0 : List (String × String) := [("body:2", "x")]
theorem instr_18_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_18_sections_0, [], [], [], []⟩ = instr_18_dup_subs_expected_0 := by decide +kernel
def instr_18_dup_subs_expected_1 : List (String × String) := []
theorem instr_18_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_18_sections_1, [], [], [], []⟩ = instr_18_dup_subs_expected_1 := by decide +kernel
def instr_18_dup_subs_expected_2 : List (String × String) := []
theorem instr_18_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_18_sections_2, [], [], [], []⟩ = instr_18_dup_subs_expected_2 := by decide +kernel
theorem instr_18_dup_subs : duplicateSubPaths instr_18 = instr_18_dup_subs_expected_0 ++ (instr_18_dup_subs_expected_1 ++ (instr_18_dup_subs_expected_2)) := ((splitDupSub instr_18_sections_0 (instr_18_sections_1 ++ (instr_18_sections_2))).trans (appEq instr_18_dup_subs_0 ((splitDupSub instr_18_sections_1 (instr_18_sections_2)).trans (appEq instr_18_dup_subs_1 instr_18_dup_subs_2))))
theorem instr_18_body_gaps : bodySectionGaps instr_18 = [] := by decide +kernel

-- ACT-XLVIII-2021: Al-Karam International Institute Act, 2021
def instr_19_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Anjuman", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:college or school", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:department", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Professor Emeritus", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Representation Committees", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Review Pannel", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:Senate", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"u", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:Teacher", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"7/e", .inForce⟩, ⟨"7/f", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"8/d", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩]⟩]
def instr_19_sections_1 : List Section :=
  [⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/k", .inForce⟩, ⟨"3/l", .inForce⟩, ⟨"3/m", .inForce⟩, ⟨"3/n", .inForce⟩, ⟨"3/o", .inForce⟩, ⟨"3/o/i", .inForce⟩, ⟨"3/o/ii", .inForce⟩, ⟨"3/o/iii", .inForce⟩, ⟨"3/p", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩]⟩]
def instr_19_sections_2 : List Section :=
  [⟨"sch1", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"sch1", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"sch1", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩]
def instr_19_sections : List Section :=
  instr_19_sections_0 ++ (instr_19_sections_1 ++ (instr_19_sections_2))
def instr_19_defs : List String :=
  ["Academic Council", "Anjuman", "Authority", "Chancellor", "college or school", "Commission", "Dean", "department", "Director", "Faculty", "Government", "Institute", "prescribed", "Principal", "Professor Emeritus", "Representation Committees", "Review Pannel", "Senate", "Schedule", "Search Committee", "Syndicate", "Teacher", "Vice-Chancellor"]
def instr_19_internalRefs : List InternalRef :=
  [⟨"body:10", "19", "", 18, 23, "body"⟩, ⟨"body:10", "10", "4", 9, 3, "body"⟩, ⟨"body:11", "11", "2", 10, 5, "body"⟩, ⟨"body:21", "21", "1/c", 20, 3, "body"⟩, ⟨"body:41", "26", "", 25, 2, "body"⟩]
def instr_19_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:3", "ORD-LIII-2002", 717), ("body:22", "ACT-II-1882", 23)]
def instr_19_defRefs : List (String × String × Nat) :=
  []
def instr_19 : Instr :=
  { code := "ACT-XLVIII-2021",
    title := "Al-Karam International Institute Act, 2021",
    year := 2021,
    sections := instr_19_sections,
    defs := instr_19_defs,
    internalRefs := instr_19_internalRefs,
    externalRefs := instr_19_externalRefs,
    defRefs := instr_19_defRefs }
theorem instr_19_missing_sec : internalMissingSectionFaults instr_19 = [] := by decide +kernel
theorem instr_19_omitted_sec : internalOmittedSectionFaults instr_19 = [] := by decide +kernel
theorem instr_19_missing_sub : internalMissingSubFaults instr_19 = [] := by decide +kernel
theorem instr_19_omitted_sub : internalOmittedSubFaults instr_19 = [] := by decide +kernel
theorem instr_19_external : externalFaults statuteIndex statuteIndexTree instr_19 = [] := by decide +kernel
theorem instr_19_defrefs : defRefFaults instr_19 = [] := by decide +kernel
theorem instr_19_dup_secs : duplicateSectionKeys instr_19 = [] := by decide +kernel
def instr_19_dup_subs_expected_0 : List (String × String) := []
theorem instr_19_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_19_sections_0, [], [], [], []⟩ = instr_19_dup_subs_expected_0 := by decide +kernel
def instr_19_dup_subs_expected_1 : List (String × String) := []
theorem instr_19_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_19_sections_1, [], [], [], []⟩ = instr_19_dup_subs_expected_1 := by decide +kernel
def instr_19_dup_subs_expected_2 : List (String × String) := []
theorem instr_19_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_19_sections_2, [], [], [], []⟩ = instr_19_dup_subs_expected_2 := by decide +kernel
theorem instr_19_dup_subs : duplicateSubPaths instr_19 = instr_19_dup_subs_expected_0 ++ (instr_19_dup_subs_expected_1 ++ (instr_19_dup_subs_expected_2)) := ((splitDupSub instr_19_sections_0 (instr_19_sections_1 ++ (instr_19_sections_2))).trans (appEq instr_19_dup_subs_0 ((splitDupSub instr_19_sections_1 (instr_19_sections_2)).trans (appEq instr_19_dup_subs_1 instr_19_dup_subs_2))))
theorem instr_19_body_gaps : bodySectionGaps instr_19 = [] := by decide +kernel

-- ACT-XXXIX-1974: Allama Iqbal Open University Act, 1974
def instr_20_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Audience level regional centre", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Committee of Courses", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Executive Council", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"jj", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:Pro-Chancellor", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:Registered Graduate", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:Teachers", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:University Teacher", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩, ⟨"u", .inForce⟩, ⟨"v", .inForce⟩, ⟨"w", .inForce⟩, ⟨"x", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"va", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/ii", .inForce⟩, ⟨"5/iii", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩, ⟨"4/iv", .inForce⟩, ⟨"4/v", .inForce⟩, ⟨"4/vi", .inForce⟩, ⟨"4/vii", .inForce⟩, ⟨"4/viii", .inForce⟩, ⟨"4/ix", .inForce⟩, ⟨"4/x", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/l/i", .inForce⟩, ⟨"1/l/ii", .inForce⟩, ⟨"1/l/iii", .inForce⟩, ⟨"1/l/iv", .inForce⟩, ⟨"1/l/v", .inForce⟩, ⟨"1/l/vi", .inForce⟩, ⟨"1/l/vii", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/l/viii", .inForce⟩, ⟨"1/l/ix", .inForce⟩, ⟨"1/l/x", .inForce⟩, ⟨"1/l/xi", .inForce⟩, ⟨"1/l/xii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩, ⟨"2/x", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/va", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"1/xii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def instr_20_sections_1 : List Section :=
  [⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "33A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩, ⟨"4/iv", .inForce⟩, ⟨"4/v", .inForce⟩, ⟨"4/vi", .inForce⟩, ⟨"4/vii", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩]⟩,
   ⟨"sch1", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "11", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩]
def instr_20_sections : List Section :=
  instr_20_sections_0 ++ (instr_20_sections_1)
def instr_20_defs : List String :=
  ["Academic Council", "Audience level regional centre", "Authority", "Chancellor", "Committee of Courses", "Dean", "Department", "Executive Council", "Faculty", "Government", "Institute", "Prescribed", "Pro-Chancellor", "Registered Graduate", "Rules", "Teachers", "University", "University Teacher", "Vice-Chancellor"]
def instr_20_internalRefs : List InternalRef :=
  [⟨"body:2", "17", "", 16, 9, "body"⟩, ⟨"body:6", "6", "4", 5, 3, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "3", 9, 6, "body"⟩, ⟨"body:38", "24", "", 23, 13, "body"⟩]
def instr_20_externalRefs : List (String × String × Nat) :=
  [("body:3", "People's Open University (Amendment) Ordinance, 1977", 962), ("body:19", "ACT-II-1882", 23), ("body:32", "ACT-XIX-1925", 359), ("body:38", "ACT-XXVIII-1973", 577)]
def instr_20_defRefs : List (String × String × Nat) :=
  []
def instr_20 : Instr :=
  { code := "ACT-XXXIX-1974",
    title := "Allama Iqbal Open University Act, 1974",
    year := 1974,
    sections := instr_20_sections,
    defs := instr_20_defs,
    internalRefs := instr_20_internalRefs,
    externalRefs := instr_20_externalRefs,
    defRefs := instr_20_defRefs }
theorem instr_20_missing_sec : internalMissingSectionFaults instr_20 = [] := by decide +kernel
theorem instr_20_omitted_sec : internalOmittedSectionFaults instr_20 = [] := by decide +kernel
theorem instr_20_missing_sub : internalMissingSubFaults instr_20 = [] := by decide +kernel
theorem instr_20_omitted_sub : internalOmittedSubFaults instr_20 = [] := by decide +kernel
theorem instr_20_external : externalFaults statuteIndex statuteIndexTree instr_20 = [("body:3", "People's Open University (Amendment) Ordinance, 1977")] := by decide +kernel
theorem instr_20_defrefs : defRefFaults instr_20 = [] := by decide +kernel
theorem instr_20_dup_secs : duplicateSectionKeys instr_20 = [] := by decide +kernel
def instr_20_dup_subs_expected_0 : List (String × String) := []
theorem instr_20_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_20_sections_0, [], [], [], []⟩ = instr_20_dup_subs_expected_0 := by decide +kernel
def instr_20_dup_subs_expected_1 : List (String × String) := [("body:35", "b")]
theorem instr_20_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_20_sections_1, [], [], [], []⟩ = instr_20_dup_subs_expected_1 := by decide +kernel
theorem instr_20_dup_subs : duplicateSubPaths instr_20 = instr_20_dup_subs_expected_0 ++ (instr_20_dup_subs_expected_1) := ((splitDupSub instr_20_sections_0 (instr_20_sections_1)).trans (appEq instr_20_dup_subs_0 instr_20_dup_subs_1))
theorem instr_20_body_gaps : bodySectionGaps instr_20 = [] := by decide +kernel

-- ACT-IX-2022: Allied Health Professionals Council Act, 2022
def instr_21_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:AHP", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:bachelor degree", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:basic qualification", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:certificate", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:continuous professional development", .inForce⟩, ⟨"1/f/i", .inForce⟩, ⟨"1/f/ii", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:continuous professional development opportunity provider", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:diploma", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:doctorate degree", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:eligible", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:Ex-officio member", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:healthcare establishment", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:Higher qualification", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:institution", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:masters degree", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:M. Phil", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:National Medical Authority", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"def:Recognized Qualification", .inForce⟩, ⟨"1/t/i", .inForce⟩, ⟨"1/t/ii", .inForce⟩, ⟨"1/t/iii", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩]
def instr_21_sections_1 : List Section :=
  [⟨"sch1", "8", .inForce, []⟩,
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
   ⟨"sch1", "25", .inForce, []⟩]
def instr_21_sections : List Section :=
  instr_21_sections_0 ++ (instr_21_sections_1)
def instr_21_defs : List String :=
  ["AHP", "bachelor degree", "basic qualification", "certificate", "continuous professional development", "continuous professional development opportunity provider", "diploma", "doctorate degree", "eligible", "Ex-officio member", "healthcare establishment", "Higher qualification", "institution", "masters degree", "Member", "M. Phil", "National Medical Authority", "Prescribed", "Recognized Qualification"]
def instr_21_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 10, "body"⟩, ⟨"body:2", "3", "", 2, 10, "body"⟩, ⟨"body:5", "3", "3/c", 2, 5, "body"⟩, ⟨"body:5", "3", "3/d", 2, 6, "body"⟩, ⟨"body:5", "3", "3/e", 2, 7, "body"⟩, ⟨"body:5", "3", "3/g", 2, 10, "body"⟩, ⟨"body:5", "3", "3/d", 2, 6, "body"⟩, ⟨"body:5", "3", "3/e", 2, 7, "body"⟩, ⟨"body:7", "7", "2", 6, 1, "body"⟩, ⟨"body:13", "16", "", 15, 3, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:22", "22", "1", 21, 0, "body"⟩, ⟨"body:28", "28", "1", 27, 0, "body"⟩, ⟨"body:28", "28", "1", 27, 0, "body"⟩, ⟨"body:35", "35", "2", 34, 1, "body"⟩, ⟨"body:39", "28", "", 27, 2, "body"⟩, ⟨"body:39", "29", "", 28, 3, "body"⟩]
def instr_21_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIII-2020", 621), ("body:11", "ACT-XLV-1860", 399), ("body:22", "ACT-V-1908", 165)]
def instr_21_defRefs : List (String × String × Nat) :=
  []
def instr_21 : Instr :=
  { code := "ACT-IX-2022",
    title := "Allied Health Professionals Council Act, 2022",
    year := 2022,
    sections := instr_21_sections,
    defs := instr_21_defs,
    internalRefs := instr_21_internalRefs,
    externalRefs := instr_21_externalRefs,
    defRefs := instr_21_defRefs }
theorem instr_21_missing_sec : internalMissingSectionFaults instr_21 = [] := by decide +kernel
theorem instr_21_omitted_sec : internalOmittedSectionFaults instr_21 = [] := by decide +kernel
theorem instr_21_missing_sub : internalMissingSubFaults instr_21 = [("body:5", "3", "3/g")] := by decide +kernel
theorem instr_21_omitted_sub : internalOmittedSubFaults instr_21 = [] := by decide +kernel
theorem instr_21_external : externalFaults statuteIndex statuteIndexTree instr_21 = [] := by decide +kernel
theorem instr_21_defrefs : defRefFaults instr_21 = [] := by decide +kernel
theorem instr_21_dup_secs : duplicateSectionKeys instr_21 = [] := by decide +kernel
def instr_21_dup_subs_expected_0 : List (String × String) := [("body:12", "1"), ("body:24", "1")]
theorem instr_21_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_21_sections_0, [], [], [], []⟩ = instr_21_dup_subs_expected_0 := by decide +kernel
def instr_21_dup_subs_expected_1 : List (String × String) := []
theorem instr_21_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_21_sections_1, [], [], [], []⟩ = instr_21_dup_subs_expected_1 := by decide +kernel
theorem instr_21_dup_subs : duplicateSubPaths instr_21 = instr_21_dup_subs_expected_0 ++ (instr_21_dup_subs_expected_1) := ((splitDupSub instr_21_sections_0 (instr_21_sections_1)).trans (appEq instr_21_dup_subs_0 instr_21_dup_subs_1))
theorem instr_21_body_gaps : bodySectionGaps instr_21 = [] := by decide +kernel

-- ORD-LXV-1962: Allopathic System (Prevention of Misuse) Ordinance, 1962
def instr_22_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:registered medical practitioner", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩]
def instr_22_defs : List String :=
  ["registered medical practitioner"]
def instr_22_internalRefs : List InternalRef :=
  [⟨"body:9", "3", "", 2, 1, "body"⟩, ⟨"body:9", "4", "", 3, 0, "body"⟩, ⟨"body:9", "5", "", 4, 0, "body"⟩, ⟨"body:9", "6", "", 5, 0, "body"⟩, ⟨"body:9", "7", "", 6, 0, "body"⟩, ⟨"body:11", "10", "", 9, 2, "body"⟩]
def instr_22_externalRefs : List (String × String × Nat) :=
  [("body:2", "Medical and Dental Council Ordinance, 1962", 962), ("body:4", "Medical and Dental Council Ordinance, 1962", 962), ("body:10", "ACT-XXXI-1976", 603), ("body:10", "ACT-V-1898", 164)]
def instr_22_defRefs : List (String × String × Nat) :=
  []
def instr_22 : Instr :=
  { code := "ORD-LXV-1962",
    title := "Allopathic System (Prevention of Misuse) Ordinance, 1962",
    year := 1962,
    sections := instr_22_sections,
    defs := instr_22_defs,
    internalRefs := instr_22_internalRefs,
    externalRefs := instr_22_externalRefs,
    defRefs := instr_22_defRefs }
theorem instr_22_missing_sec : internalMissingSectionFaults instr_22 = [] := by decide +kernel
theorem instr_22_omitted_sec : internalOmittedSectionFaults instr_22 = [] := by decide +kernel
theorem instr_22_missing_sub : internalMissingSubFaults instr_22 = [] := by decide +kernel
theorem instr_22_omitted_sub : internalOmittedSubFaults instr_22 = [] := by decide +kernel
theorem instr_22_external : externalFaults statuteIndex statuteIndexTree instr_22 = [("body:2", "Medical and Dental Council Ordinance, 1962"), ("body:4", "Medical and Dental Council Ordinance, 1962")] := by decide +kernel
theorem instr_22_defrefs : defRefFaults instr_22 = [] := by decide +kernel
theorem instr_22_dup_secs : duplicateSectionKeys instr_22 = [] := by decide +kernel
theorem instr_22_dup_subs : duplicateSubPaths instr_22 = [] := by decide +kernel
theorem instr_22_body_gaps : bodySectionGaps instr_22 = [] := by decide +kernel

-- ACT-XX-2017: Alternative Dispute Resolution Act, 2017
def instr_23_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:ADR Centre", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:arbitration", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:award", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:conciliation", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:High Court", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:mediation", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Neutral", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:panel", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:settlement", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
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
   ⟨"sch1", "21", .inForce, []⟩]
def instr_23_defs : List String :=
  ["ADR Centre", "arbitration", "award", "conciliation", "Court", "Government", "High Court", "mediation", "Neutral", "panel", "prescribed", "rules", "Schedule", "settlement"]
def instr_23_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 5, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:21", "20", "", 19, 8, "body"⟩, ⟨"body:25", "25", "1", 24, 0, "body"⟩]
def instr_23_externalRefs : List (String × String × Nat) :=
  [("body:14", "ACT-V-1898", 164), ("body:14", "ACT-V-1898", 164), ("body:14", "ACT-V-1898", 164), ("body:20", "ACT-X-1873", 257), ("body:20", "ACT-IX-1908", 106), ("body:20", "ACT-X-1940", 265), ("body:20", "ACT-X-1940", 265), ("body:20", "ACT-V-1898", 164), ("body:20", "ACT-V-1908", 165), ("body:20", "PO-X-1984", 961), ("body:27", "ACT-V-1908", 165), ("sch1:4", "ORD-XXVI-2002", 889)]
def instr_23_defRefs : List (String × String × Nat) :=
  []
def instr_23 : Instr :=
  { code := "ACT-XX-2017",
    title := "Alternative Dispute Resolution Act, 2017",
    year := 2017,
    sections := instr_23_sections,
    defs := instr_23_defs,
    internalRefs := instr_23_internalRefs,
    externalRefs := instr_23_externalRefs,
    defRefs := instr_23_defRefs }
theorem instr_23_missing_sec : internalMissingSectionFaults instr_23 = [] := by decide +kernel
theorem instr_23_omitted_sec : internalOmittedSectionFaults instr_23 = [] := by decide +kernel
theorem instr_23_missing_sub : internalMissingSubFaults instr_23 = [] := by decide +kernel
theorem instr_23_omitted_sub : internalOmittedSubFaults instr_23 = [] := by decide +kernel
theorem instr_23_external : externalFaults statuteIndex statuteIndexTree instr_23 = [] := by decide +kernel
theorem instr_23_defrefs : defRefFaults instr_23 = [] := by decide +kernel
theorem instr_23_dup_secs : duplicateSectionKeys instr_23 = [] := by decide +kernel
theorem instr_23_dup_subs : duplicateSubPaths instr_23 = [] := by decide +kernel
theorem instr_23_body_gaps : bodySectionGaps instr_23 = [] := by decide +kernel

-- ACT-VII-1909: Anand Marriage Act, 1909
def instr_24_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩]
def instr_24_defs : List String :=
  []
def instr_24_internalRefs : List InternalRef :=
  []
def instr_24_externalRefs : List (String × String × Nat) :=
  []
def instr_24_defRefs : List (String × String × Nat) :=
  []
def instr_24 : Instr :=
  { code := "ACT-VII-1909",
    title := "Anand Marriage Act, 1909",
    year := 1909,
    sections := instr_24_sections,
    defs := instr_24_defs,
    internalRefs := instr_24_internalRefs,
    externalRefs := instr_24_externalRefs,
    defRefs := instr_24_defRefs }
theorem instr_24_missing_sec : internalMissingSectionFaults instr_24 = [] := by decide +kernel
theorem instr_24_omitted_sec : internalOmittedSectionFaults instr_24 = [] := by decide +kernel
theorem instr_24_missing_sub : internalMissingSubFaults instr_24 = [] := by decide +kernel
theorem instr_24_omitted_sub : internalOmittedSubFaults instr_24 = [] := by decide +kernel
theorem instr_24_external : externalFaults statuteIndex statuteIndexTree instr_24 = [] := by decide +kernel
theorem instr_24_defrefs : defRefFaults instr_24 = [] := by decide +kernel
theorem instr_24_dup_secs : duplicateSectionKeys instr_24 = [] := by decide +kernel
theorem instr_24_dup_subs : duplicateSubPaths instr_24 = [] := by decide +kernel
theorem instr_24_body_gaps : bodySectionGaps instr_24 = [] := by decide +kernel

-- ACT-III-1997: Anti Narcotics Force Act (ANF 1997)
def instr_25_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Director-General", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Force", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:narcotics", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:police", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/expl", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/a/v", .inForce⟩, ⟨"1/a/vi", .inForce⟩, ⟨"1/a/vii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "9", .inForce, []⟩]
def instr_25_defs : List String :=
  ["Code", "Director-General", "Force", "narcotics", "police", "prescribed", "rules"]
def instr_25_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 5, "body"⟩, ⟨"body:6", "5", "a", 4, 0, "body"⟩, ⟨"body:6", "5", "a", 4, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:6", "6", "4", 5, 3, "body"⟩, ⟨"body:6", "6", "4", 5, 3, "body"⟩, ⟨"body:6", "6", "5", 5, 4, "body"⟩, ⟨"body:9", "8", "1", 7, 0, "body"⟩, ⟨"body:10", "8", "", 7, 19, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩]
def instr_25_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:2", "Control of Narcotic Substances Ordinance, 1996", 962), ("body:2", "ACT-V-1861", 161), ("body:2", "Control of Narcotic Substances Ordinance, 1996", 962), ("body:3", "Anti-Narcotics Task Force Ordinance, 1994", 962), ("body:3", "ACT-X-1897", 260), ("body:3", "Anti-Narcotics Task Force Ordinance, 1994", 962), ("body:4", "ACT-V-1861", 161), ("body:4", "ACT-XXXIX-1952", 632), ("body:4", "ACT-VI-1953", 199), ("body:4", "ORD-XXXV-1961", 933), ("body:5", "Control of Narcotics Substances Ordinance, 1996", 962), ("body:5", "PO-4-1979", 959), ("body:12", "ACT-LXXI-1973", 151)]
def instr_25_defRefs : List (String × String × Nat) :=
  []
def instr_25 : Instr :=
  { code := "ACT-III-1997",
    title := "Anti Narcotics Force Act (ANF 1997)",
    year := 1997,
    sections := instr_25_sections,
    defs := instr_25_defs,
    internalRefs := instr_25_internalRefs,
    externalRefs := instr_25_externalRefs,
    defRefs := instr_25_defRefs }
theorem instr_25_missing_sec : internalMissingSectionFaults instr_25 = [] := by decide +kernel
theorem instr_25_omitted_sec : internalOmittedSectionFaults instr_25 = [] := by decide +kernel
theorem instr_25_missing_sub : internalMissingSubFaults instr_25 = [] := by decide +kernel
theorem instr_25_omitted_sub : internalOmittedSubFaults instr_25 = [] := by decide +kernel
theorem instr_25_external : externalFaults statuteIndex statuteIndexTree instr_25 = [("body:2", "Control of Narcotic Substances Ordinance, 1996"), ("body:2", "Control of Narcotic Substances Ordinance, 1996"), ("body:3", "Anti-Narcotics Task Force Ordinance, 1994"), ("body:3", "Anti-Narcotics Task Force Ordinance, 1994"), ("body:5", "Control of Narcotics Substances Ordinance, 1996")] := by decide +kernel
theorem instr_25_defrefs : defRefFaults instr_25 = [] := by decide +kernel
theorem instr_25_dup_secs : duplicateSectionKeys instr_25 = [] := by decide +kernel
theorem instr_25_dup_subs : duplicateSubPaths instr_25 = [] := by decide +kernel
theorem instr_25_body_gaps : bodySectionGaps instr_25 = [] := by decide +kernel

-- ACT-XXVII-1997: Anti Terrorism Act (ATA),1997
def instr_26_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:armed forces", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:civil armed forces", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:child", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:court", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:explosives", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:firearms", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:fine", .inForce⟩, ⟨"ha", .inForce⟩, ⟨"def:freeze", .inForce⟩, ⟨"ha/i", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:High Court", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:hijacking", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:hostage taking", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:kidnapping for ransom", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:meeting", .inForce⟩, ⟨"oa", .inForce⟩, ⟨"def:money", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:organization", .inForce⟩, ⟨"pa", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"paa", .inForce⟩, ⟨"def:property", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:proscribed organization", .inForce⟩, ⟨"qa", .inForce⟩, ⟨"def:proscribed person", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Scheduled offence", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:sectarian", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:sectarian hatred", .inForce⟩, ⟨"v/va", .inForce⟩, ⟨"def:seize", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:serious", .inForce⟩, ⟨"x", .inForce⟩, ⟨"y", .inForce⟩, ⟨"z", .inForce⟩, ⟨"def:terrorist investigation", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"def:terrorist property", .inForce⟩, ⟨"aa/i", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .omitted⟩, ⟨"bb", .inForce⟩, ⟨"def:weapons", .inForce⟩, ⟨"cc", .inForce⟩]⟩,
   ⟨"body", "3", .omitted, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/ee", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/ff", .inForce⟩, ⟨"1/ee", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7A", .omitted, []⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "11B", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩]⟩,
   ⟨"body", "11CC", .inForce, []⟩,
   ⟨"body", "11D", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11E", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1A/a", .inForce⟩, ⟨"1A/b", .inForce⟩, ⟨"1A/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11EE", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"2/c/iii", .inForce⟩, ⟨"2/c/iv", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/d/i", .inForce⟩, ⟨"2/d/ii", .inForce⟩, ⟨"2/d/iii", .inForce⟩, ⟨"2/d/iv", .inForce⟩, ⟨"2/d/v", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11EEE", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11EEEE", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11EEEEE", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_26_sections_1 : List Section :=
  [⟨"body", "11F", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩, ⟨"3/b/iii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "11G", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11H", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11I", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "11J", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "11K", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11L", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11M", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "11N", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "11O", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11OO", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11OOO", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11P", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11Q", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"6A", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "11R", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11S", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11T", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11U", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11V", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11W", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11WW", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11X", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .omitted⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"5", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8A", .inForce⟩, ⟨"8B", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/prov", .inForce⟩, ⟨"10/expl", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11A", .inForce⟩, ⟨"12", .inForce⟩, ⟨"12/prov", .inForce⟩, ⟨"13", .omitted⟩, ⟨"14", .inForce⟩]⟩,
   ⟨"body", "19A", .inForce, []⟩,
   ⟨"body", "19B", .inForce, []⟩,
   ⟨"body", "19C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .omitted, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩]⟩]
def instr_26_sections_2 : List Section :=
  [⟨"body", "21AA", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "21B", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/i", .inForce⟩]⟩,
   ⟨"body", "21C", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"7/e", .inForce⟩, ⟨"7/f", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "21D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩]⟩,
   ⟨"body", "21E", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "21EE", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21F", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "21G", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "21H", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "21I", .inForce, []⟩,
   ⟨"body", "21J", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21K", .inForce, []⟩,
   ⟨"body", "21L", .inForce, []⟩,
   ⟨"body", "21M", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .omitted, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"4B", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "26", .omitted, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27A", .inForce, []⟩,
   ⟨"body", "27AA", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "27B", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "28A", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .omitted⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "39A", .inForce, []⟩,
   ⟨"body", "39B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/ii", .inForce⟩]⟩,
   ⟨"sch3", "1", .inForce, []⟩,
   ⟨"sch3", "2", .inForce, []⟩,
   ⟨"sch3", "3", .inForce, []⟩,
   ⟨"sch3", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩]
def instr_26_sections : List Section :=
  instr_26_sections_0 ++ (instr_26_sections_1 ++ (instr_26_sections_2))
def instr_26_defs : List String :=
  ["armed forces", "civil armed forces", "Code", "child", "court", "explosives", "firearms", "fine", "freeze", "Government", "High Court", "hijacking", "hostage taking", "kidnapping for ransom", "meeting", "money", "organization", "person", "property", "proscribed organization", "proscribed person", "Schedule", "Scheduled offence", "sectarian", "sectarian hatred", "seize", "serious", "terrorist investigation", "terrorist property", "weapons"]
def instr_26_internalRefs : List InternalRef :=
  [⟨"body:2", "13", "", 45, 6, "body"⟩, ⟨"body:2", "11B", "", 13, 6, "body"⟩, ⟨"body:2", "11EE", "", 18, 26, "body"⟩, ⟨"body:2", "6", "", 5, 32, "body"⟩, ⟨"body:4", "4", "2", 3, 1, "body"⟩, ⟨"body:4", "4", "3/i", 3, 3, "body"⟩, ⟨"body:4", "4", "3/ii", 3, 4, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "2", 5, 5, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "7/a", 5, 30, "body"⟩, ⟨"body:7", "6", "2/ee", 5, 11, "body"⟩, ⟨"body:7", "6", "2/f", 5, 12, "body"⟩, ⟨"body:7", "6", "2/h", 5, 14, "body"⟩, ⟨"body:7", "6", "2/i", 5, 15, "body"⟩, ⟨"body:7", "6", "2/j", 5, 16, "body"⟩, ⟨"body:7", "6", "2/k", 5, 17, "body"⟩, ⟨"body:7", "6", "2/l", 5, 18, "body"⟩, ⟨"body:7", "6", "2/m", 5, 19, "body"⟩, ⟨"body:7", "6", "2/n", 5, 20, "body"⟩, ⟨"body:7", "7", "1/a", 6, 1, "body"⟩, ⟨"body:7", "7", "1/b", 6, 2, "body"⟩, ⟨"body:7", "7", "1/c", 6, 3, "body"⟩, ⟨"body:7", "7", "1/d", 6, 4, "body"⟩, ⟨"body:7", "7", "1/e", 6, 5, "body"⟩, ⟨"body:7", "7", "1/f", 6, 6, "body"⟩, ⟨"body:7", "7", "1/g", 6, 9, "body"⟩, ⟨"body:7", "7", "1/h", 6, 11, "body"⟩, ⟨"body:9", "8", "", 8, 6, "body"⟩, ⟨"body:10", "8", "", 8, 6, "body"⟩, ⟨"body:11", "9", "", 9, 0, "body"⟩, ⟨"body:11A", "11A", "1", 12, 0, "body"⟩, ⟨"body:11A", "11A", "1", 12, 0, "body"⟩, ⟨"body:11A", "11A", "1", 12, 0, "body"⟩, ⟨"body:11C", "11B", "", 13, 6, "body"⟩, ⟨"body:11C", "11C", "1", 14, 0, "body"⟩, ⟨"body:11CC", "11C", "", 14, 3, "body"⟩, ⟨"body:11CC", "11EE", "", 18, 26, "body"⟩, ⟨"body:11D", "11D", "1", 16, 0, "body"⟩, ⟨"body:11EE", "11D", "", 16, 7, "body"⟩, ⟨"body:11EE", "11B", "", 13, 6, "body"⟩, ⟨"body:11EE", "11EE", "1", 18, 0, "body"⟩, ⟨"body:11EE", "11EE", "2/a", 18, 7, "body"⟩, ⟨"body:11EE", "11EE", "2/d", 18, 15, "body"⟩, ⟨"body:11EE", "11EE", "2/e", 18, 21, "body"⟩, ⟨"body:11EE", "11EE", "1", 18, 0, "body"⟩, ⟨"body:11EE", "11EE", "3", 18, 23, "body"⟩, ⟨"body:11EE", "11EE", "2", 18, 6, "body"⟩, ⟨"body:11EEE", "11EE", "", 18, 26, "body"⟩, ⟨"body:11EEEE", "4", "", 3, 5, "body"⟩, ⟨"body:11EEEE", "11EEEE", "1", 20, 0, "body"⟩, ⟨"body:11EEEE", "11EEEE", "2", 20, 2, "body"⟩, ⟨"body:11EEEE", "11EEEE", "3", 20, 5, "body"⟩, ⟨"body:11EEEEE", "11EEEEE", "1", 21, 0, "body"⟩, ⟨"body:11F", "11F", "1", 22, 0, "body"⟩, ⟨"body:11F", "11F", "3", 22, 2, "body"⟩, ⟨"body:11F", "11F", "4", 22, 8, "body"⟩, ⟨"body:11F", "11F", "5", 22, 9, "body"⟩, ⟨"body:11G", "11G", "1", 23, 0, "body"⟩, ⟨"body:11J", "11J", "2", 26, 3, "body"⟩, ⟨"body:11K", "11K", "1", 27, 0, "body"⟩, ⟨"body:11L", "11L", "1", 28, 0, "body"⟩, ⟨"body:11L", "11L", "3", 28, 5, "body"⟩, ⟨"body:11M", "11H", "", 24, 10, "body"⟩, ⟨"body:11M", "11K", "", 27, 6, "body"⟩, ⟨"body:11M", "11H", "", 24, 10, "body"⟩, ⟨"body:11M", "11K", "", 27, 6, "body"⟩, ⟨"body:11M", "11H", "", 24, 10, "body"⟩, ⟨"body:11M", "11J", "", 26, 8, "body"⟩, ⟨"body:11M", "11M", "3", 29, 4, "body"⟩, ⟨"body:11M", "11M", "4", 29, 8, "body"⟩, ⟨"body:11M", "11M", "2", 29, 1, "body"⟩, ⟨"body:11M", "11M", "2", 29, 1, "body"⟩, ⟨"body:11N", "11H", "", 24, 10, "body"⟩, ⟨"body:11N", "11K", "", 27, 6, "body"⟩, ⟨"body:11N", "11H", "", 24, 10, "body"⟩, ⟨"body:11N", "11K", "", 27, 6, "body"⟩, ⟨"body:11O", "11B", "", 13, 6, "body"⟩, ⟨"body:11O", "11EE", "", 18, 26, "body"⟩, ⟨"body:11O", "11O", "1/a", 31, 1, "body"⟩, ⟨"body:11O", "11O", "1/c", 31, 3, "body"⟩, ⟨"body:11O", "11O", "1", 31, 0, "body"⟩, ⟨"body:11O", "11O", "1", 31, 0, "body"⟩, ⟨"body:11O", "11O", "2", 31, 6, "body"⟩, ⟨"body:11O", "11O", "1", 31, 0, "body"⟩, ⟨"body:11O", "11O", "1", 31, 0, "body"⟩, ⟨"body:11OOO", "11OOO", "", 33, 4, "body"⟩, ⟨"body:11OOO", "11OOO", "1", 33, 0, "body"⟩, ⟨"body:11OOO", "11OOO", "1", 33, 0, "body"⟩, ⟨"body:11Q", "11H", "", 24, 10, "body"⟩, ⟨"body:11Q", "11", "", 11, 2, "body"⟩, ⟨"body:11Q", "11H", "1", 24, 0, "body"⟩, ⟨"body:11Q", "11I", "", 25, 4, "body"⟩, ⟨"body:11Q", "11H", "3", 24, 6, "body"⟩, ⟨"body:11Q", "11J", "", 26, 8, "body"⟩, ⟨"body:11Q", "11K", "", 27, 6, "body"⟩, ⟨"body:11Q", "11H", "", 24, 10, "body"⟩, ⟨"body:11Q", "11K", "", 27, 6, "body"⟩, ⟨"body:11R", "11Q", "", 35, 15, "body"⟩, ⟨"body:11R", "11Q", "", 35, 15, "body"⟩, ⟨"body:11S", "11Q", "", 35, 15, "body"⟩, ⟨"body:11T", "11R", "", 36, 4, "body"⟩, ⟨"body:11T", "11S", "", 37, 2, "body"⟩, ⟨"body:11T", "11S", "2", 37, 1, "body"⟩, ⟨"body:11T", "11S", "", 37, 2, "body"⟩, ⟨"body:11T", "11T", "1", 38, 0, "body"⟩, ⟨"body:11U", "11U", "1", 39, 0, "body"⟩, ⟨"body:11V", "11V", "1", 40, 0, "body"⟩, ⟨"body:11W", "11W", "1", 41, 0, "body"⟩, ⟨"body:11WW", "11WW", "1", 42, 0, "body"⟩, ⟨"body:11X", "11X", "1", 43, 0, "body"⟩, ⟨"body:11X", "11X", "1", 43, 0, "body"⟩, ⟨"body:12", "12", "1", 44, 0, "body"⟩, ⟨"body:13", "28", "1", 81, 0, "body"⟩, ⟨"body:13", "13", "2", 45, 1, "body"⟩, ⟨"body:13", "13", "2", 45, 1, "body"⟩, ⟨"body:13", "13", "3", 45, 3, "body"⟩, ⟨"body:13", "13", "4", 45, 4, "body"⟩, ⟨"body:15", "15", "2", 47, 1, "body"⟩, ⟨"body:15", "15", "3", 47, 2, "body"⟩, ⟨"body:15", "15", "2", 47, 1, "body"⟩, ⟨"body:19", "4", "", 3, 5, "body"⟩, ⟨"body:19", "5", "", 4, 7, "body"⟩, ⟨"body:19", "5", "", 4, 7, "body"⟩, ⟨"body:19", "12", "3", 44, 3, "body"⟩, ⟨"body:19", "19", "1", 51, 0, "body"⟩, ⟨"body:19", "19", "7", 51, 10, "body"⟩, ⟨"body:19", "19", "8", 51, 11, "body"⟩, ⟨"body:19", "19", "10", 51, 15, "body"⟩, ⟨"body:19", "19", "10", 51, 15, "body"⟩, ⟨"body:19", "19", "11", 51, 18, "body"⟩, ⟨"body:19", "19", "10", 51, 15, "body"⟩, ⟨"body:21A", "21A", "6", 57, 6, "body"⟩, ⟨"body:21A", "21A", "6", 57, 6, "body"⟩, ⟨"body:21C", "21C", "1", 60, 0, "body"⟩, ⟨"body:21C", "21C", "4", 60, 9, "body"⟩, ⟨"body:21C", "21C", "1", 60, 0, "body"⟩, ⟨"body:21C", "21C", "3", 60, 5, "body"⟩, ⟨"body:21D", "21D", "2", 61, 1, "body"⟩, ⟨"body:21E", "21E", "1", 62, 0, "body"⟩, ⟨"body:21EE", "4", "", 3, 5, "body"⟩, ⟨"body:21EE", "5", "", 4, 7, "body"⟩, ⟨"body:21EE", "21EE", "1/d", 63, 4, "body"⟩, ⟨"body:21EE", "21EE", "1/e", 63, 5, "body"⟩, ⟨"body:21EE", "21EE", "1", 63, 0, "body"⟩, ⟨"body:21J", "21J", "1", 68, 0, "body"⟩, ⟨"body:25", "25", "1", 75, 0, "body"⟩, ⟨"body:28", "28", "1", 81, 0, "body"⟩, ⟨"body:28", "28", "3", 81, 4, "body"⟩, ⟨"body:32", "32", "1", 86, 0, "body"⟩, ⟨"body:36", "36", "1", 90, 0, "body"⟩, ⟨"body:39B", "39B", "2/d", 95, 5, "body"⟩, ⟨"sch3:1", "34", "", 88, 0, "body"⟩]
def instr_26_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:2", "ACT-IV-1884", 77), ("body:2", "Arms Ordinance, 1965", 962), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-XXI-1991", 500), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-V-1898", 164), ("body:11E", "ORD-XX-1965", 855), ("body:11EE", "ORD-XX-1965", 855), ("body:11EEE", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:11EEEE", "the Constitution", 962), ("body:11EEEE", "ACT-VIII-1975", 248), ("body:11EEEE", "Anti-Terrorism (Amendment) Act, 2025", 962), ("body:11EEEE", "Shariah Nizam-e- Adl Regulation, 2009", 962), ("body:11OOO", "ACT-XIV-1948", 341), ("body:14", "(Second Amendment) Ordinance, 2002", 962), ("body:16", "the Constitution", 962), ("body:19", "ACT-VI-1908", 195), ("body:21", "PO-X-1984", 961), ("body:21E", "Shariah Nizam-e-Adl Regulation, 2009", 962), ("body:21G", "Shariah Nizam-e- Adl Regulation, 2009", 962), ("body:21H", "PO-X-1984", 961), ("body:21J", "ACT-XLV-1860", 399), ("body:21J", "ACT-XLV-1860", 399), ("body:21M", "ACT-V-1898", 164), ("body:27B", "PO-X-1984", 961), ("body:27B", "PO-X-1984", 961), ("body:39B", "Suppression of Terrorist Activities (Special Courts) Act, 1975", 962), ("body:39B", "Suppression of Terrorist Activities (Special Courts) Act, 1975", 962), ("body:39B", "(Amendment) Ordinance, 2001", 962), ("body:39B", "Suppression of Terrorist Activities (Special Courts) Act, 1975", 962), ("body:39B", "Suppression of Terrorist Activities (Special Courts) Act 1975", 962), ("body:39B", "Suppression of Terrorists Activities (Special Courts) Act, 1975", 962), ("body:39B", "Anti-terrorism (Amendment) Ordinance, 2001", 962), ("body:39B", "Anti-terrorism (Amendment) Ordinance, 2001", 962), ("body:39B", "ACT-V-1898", 164)]
def instr_26_defRefs : List (String × String × Nat) :=
  []
def instr_26 : Instr :=
  { code := "ACT-XXVII-1997",
    title := "Anti Terrorism Act (ATA),1997",
    year := 1997,
    sections := instr_26_sections,
    defs := instr_26_defs,
    internalRefs := instr_26_internalRefs,
    externalRefs := instr_26_externalRefs,
    defRefs := instr_26_defRefs }
theorem instr_26_missing_sec : internalMissingSectionFaults instr_26 = [] := by decide +kernel
theorem instr_26_omitted_sec : internalOmittedSectionFaults instr_26 = [] := by decide +kernel
theorem instr_26_missing_sub : internalMissingSubFaults instr_26 = [] := by decide +kernel
theorem instr_26_omitted_sub : internalOmittedSubFaults instr_26 = [] := by decide +kernel
theorem instr_26_external : externalFaults statuteIndex statuteIndexTree instr_26 = [("body:2", "Arms Ordinance, 1965"), ("body:11EEE", "the Constitution of the Islamic Republic of Pakistan"), ("body:11EEEE", "the Constitution"), ("body:11EEEE", "Anti-Terrorism (Amendment) Act, 2025"), ("body:11EEEE", "Shariah Nizam-e- Adl Regulation, 2009"), ("body:14", "(Second Amendment) Ordinance, 2002"), ("body:16", "the Constitution"), ("body:21E", "Shariah Nizam-e-Adl Regulation, 2009"), ("body:21G", "Shariah Nizam-e- Adl Regulation, 2009"), ("body:39B", "Suppression of Terrorist Activities (Special Courts) Act, 1975"), ("body:39B", "Suppression of Terrorist Activities (Special Courts) Act, 1975"), ("body:39B", "(Amendment) Ordinance, 2001"), ("body:39B", "Suppression of Terrorist Activities (Special Courts) Act, 1975"), ("body:39B", "Suppression of Terrorist Activities (Special Courts) Act 1975"), ("body:39B", "Suppression of Terrorists Activities (Special Courts) Act, 1975"), ("body:39B", "Anti-terrorism (Amendment) Ordinance, 2001"), ("body:39B", "Anti-terrorism (Amendment) Ordinance, 2001")] := by decide +kernel
theorem instr_26_defrefs : defRefFaults instr_26 = [] := by decide +kernel
theorem instr_26_dup_secs : duplicateSectionKeys instr_26 = [] := by decide +kernel
def instr_26_dup_subs_expected_0 : List (String × String) := [("body:2", "a"), ("body:2", "b"), ("body:2", "c"), ("body:2", "d"), ("body:2", "e"), ("body:2", "a"), ("body:2", "b"), ("body:2", "c"), ("body:2", "a"), ("body:2", "b"), ("body:2", "c"), ("body:7", "1/f"), ("body:11D", "1"), ("body:11E", "1")]
theorem instr_26_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_26_sections_0, [], [], [], []⟩ = instr_26_dup_subs_expected_0 := by decide +kernel
def instr_26_dup_subs_expected_1 : List (String × String) := [("body:19", "5")]
theorem instr_26_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_26_sections_1, [], [], [], []⟩ = instr_26_dup_subs_expected_1 := by decide +kernel
def instr_26_dup_subs_expected_2 : List (String × String) := []
theorem instr_26_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_26_sections_2, [], [], [], []⟩ = instr_26_dup_subs_expected_2 := by decide +kernel
theorem instr_26_dup_subs : duplicateSubPaths instr_26 = instr_26_dup_subs_expected_0 ++ (instr_26_dup_subs_expected_1 ++ (instr_26_dup_subs_expected_2)) := ((splitDupSub instr_26_sections_0 (instr_26_sections_1 ++ (instr_26_sections_2))).trans (appEq instr_26_dup_subs_0 ((splitDupSub instr_26_sections_1 (instr_26_sections_2)).trans (appEq instr_26_dup_subs_1 instr_26_dup_subs_2))))
theorem instr_26_body_gaps : bodySectionGaps instr_26 = [] := by decide +kernel

-- ACT-XIV-2015: Anti-Dumping Duties Act, 2015
def instr_27_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Appellate Tribunal", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Country", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Domestic industry", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Domestic like product", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Export price", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Exporting country", .inForce⟩, ⟨"ha", .inForce⟩, ⟨"def:foreign grant-in-aid projects", .inForce⟩, ⟨"ha/i", .inForce⟩, ⟨"def:Injury", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:interested party", .inForce⟩, ⟨"j/i", .inForce⟩, ⟨"j/ii", .inForce⟩, ⟨"j/iii", .inForce⟩, ⟨"j/iv", .inForce⟩, ⟨"j/v", .inForce⟩, ⟨"j/vi", .inForce⟩, ⟨"j/vii", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:investigated product", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:investigation", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:like product", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Normal value", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:WTO", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/prov", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩]
def instr_27_sections_1 : List Section :=
  [⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .omitted⟩, ⟨"1/ea", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"13/prov", .inForce⟩, ⟨"14", .inForce⟩, ⟨"14/prov", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, []⟩,
   ⟨"body", "74", .inForce, []⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "79", .inForce, []⟩,
   ⟨"body", "80", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩]
def instr_27_sections : List Section :=
  instr_27_sections_0 ++ (instr_27_sections_1)
def instr_27_defs : List String :=
  ["Appellate Tribunal", "Commission", "Country", "Domestic industry", "Domestic like product", "Export price", "Exporting country", "foreign grant-in-aid projects", "Injury", "interested party", "investigated product", "investigation", "like product", "Normal value", "prescribed", "WTO"]
def instr_27_internalRefs : List InternalRef :=
  [⟨"body:2", "64", "", 63, 5, "body"⟩, ⟨"body:2", "5", "3", 4, 4, "body"⟩, ⟨"body:5", "6", "", 5, 5, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩, ⟨"body:7", "7", "1/b", 6, 2, "body"⟩, ⟨"body:8", "6", "", 5, 5, "body"⟩, ⟨"body:8", "7", "", 6, 8, "body"⟩, ⟨"body:8", "6", "", 5, 5, "body"⟩, ⟨"body:8", "7", "", 6, 8, "body"⟩, ⟨"body:8", "8", "2", 7, 1, "body"⟩, ⟨"body:9", "9", "1/a", 8, 1, "body"⟩, ⟨"body:9", "9", "1/a", 8, 1, "body"⟩, ⟨"body:9", "9", "1/b", 8, 2, "body"⟩, ⟨"body:9", "9", "1/a", 8, 1, "body"⟩, ⟨"body:9", "9", "1/b", 8, 2, "body"⟩, ⟨"body:9", "9", "1/c", 8, 3, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:10", "5", "2", 4, 1, "body"⟩, ⟨"body:10", "10", "2", 9, 1, "body"⟩, ⟨"body:10", "10", "3", 9, 4, "body"⟩, ⟨"body:11", "10", "2/a", 9, 2, "body"⟩, ⟨"body:12", "11", "", 10, 3, "body"⟩, ⟨"body:13", "11", "", 10, 3, "body"⟩, ⟨"body:13", "12", "", 11, 4, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:13", "13", "2", 12, 1, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "2", 13, 1, "body"⟩, ⟨"body:14", "14", "3", 13, 2, "body"⟩, ⟨"body:14", "14", "2", 13, 1, "body"⟩, ⟨"body:15", "2", "e", 1, 15, "body"⟩, ⟨"body:15", "15", "2", 14, 4, "body"⟩, ⟨"body:15", "15", "3", 14, 5, "body"⟩, ⟨"body:16", "41", "3/a", 40, 3, "body"⟩, ⟨"body:16", "41", "3/b", 40, 4, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:18", "15", "", 14, 11, "body"⟩, ⟨"body:18", "17", "", 16, 8, "body"⟩, ⟨"body:18", "18", "2", 17, 1, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:20", "24", "", 23, 3, "body"⟩, ⟨"body:20", "25", "", 24, 0, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:21", "20", "", 19, 5, "body"⟩, ⟨"body:21", "24", "", 23, 3, "body"⟩, ⟨"body:22", "20", "", 19, 5, "body"⟩, ⟨"body:22", "20", "2/i", 19, 5, "body"⟩, ⟨"body:23", "24", "", 23, 3, "body"⟩, ⟨"body:23", "20", "", 19, 5, "body"⟩, ⟨"body:23", "20", "", 19, 5, "body"⟩, ⟨"body:23", "20", "", 19, 5, "body"⟩, ⟨"body:24", "20", "", 19, 5, "body"⟩, ⟨"body:24", "23", "", 22, 7, "body"⟩, ⟨"body:24", "20", "", 19, 5, "body"⟩, ⟨"body:26", "26", "1", 25, 0, "body"⟩, ⟨"body:26", "26", "1", 25, 0, "body"⟩, ⟨"body:27", "27", "1", 26, 0, "body"⟩, ⟨"body:27", "27", "1/b", 26, 2, "body"⟩, ⟨"body:28", "31", "", 30, 17, "body"⟩, ⟨"body:28", "20", "1", 19, 0, "body"⟩, ⟨"body:28", "20", "1", 19, 0, "body"⟩, ⟨"body:31", "72", "", 71, 3, "body"⟩, ⟨"body:31", "31", "2", 30, 1, "body"⟩, ⟨"body:31", "31", "5", 30, 10, "body"⟩, ⟨"body:31", "31", "9", 30, 15, "body"⟩, ⟨"body:31", "31", "8", 30, 14, "body"⟩, ⟨"body:32", "32", "2", 31, 3, "body"⟩, ⟨"body:32", "32", "1", 31, 0, "body"⟩, ⟨"body:34", "27", "", 26, 4, "body"⟩, ⟨"body:37", "31", "", 30, 17, "body"⟩, ⟨"body:39", "37", "3", 36, 2, "body"⟩, ⟨"body:39", "31", "", 30, 17, "body"⟩, ⟨"body:39", "39", "3", 38, 3, "body"⟩, ⟨"body:39", "39", "3", 38, 3, "body"⟩, ⟨"body:39", "39", "3", 38, 3, "body"⟩, ⟨"body:40", "20", "", 19, 5, "body"⟩, ⟨"body:41", "41", "2", 40, 1, "body"⟩, ⟨"body:42", "31", "", 30, 17, "body"⟩, ⟨"body:42", "40", "", 39, 1, "body"⟩, ⟨"body:42", "41", "", 40, 5, "body"⟩, ⟨"body:42", "42", "1", 41, 0, "body"⟩, ⟨"body:43", "51", "", 50, 15, "body"⟩, ⟨"body:43", "52", "", 51, 6, "body"⟩, ⟨"body:44", "37", "2", 36, 1, "body"⟩, ⟨"body:46", "37", "2", 36, 1, "body"⟩, ⟨"body:47", "34", "", 33, 0, "body"⟩, ⟨"body:47", "31", "", 30, 17, "body"⟩, ⟨"body:47", "48", "1", 47, 0, "body"⟩, ⟨"body:47", "34", "", 33, 0, "body"⟩, ⟨"body:47", "47", "4", 46, 4, "body"⟩, ⟨"body:47", "47", "6", 46, 6, "body"⟩, ⟨"body:47", "47", "6", 46, 6, "body"⟩, ⟨"body:48", "48", "1", 47, 0, "body"⟩, ⟨"body:48", "48", "1", 47, 0, "body"⟩, ⟨"body:51", "14", "2", 13, 1, "body"⟩, ⟨"body:51", "14", "3", 13, 2, "body"⟩, ⟨"body:51", "41", "3", 40, 2, "body"⟩, ⟨"body:51", "32", "", 31, 6, "body"⟩, ⟨"body:51", "14", "4", 13, 4, "body"⟩, ⟨"body:51", "32", "", 31, 6, "body"⟩, ⟨"body:51", "32", "", 31, 6, "body"⟩, ⟨"body:51", "51", "4", 50, 11, "body"⟩, ⟨"body:51", "51", "7", 50, 14, "body"⟩, ⟨"body:51", "51", "3", 50, 10, "body"⟩, ⟨"body:52", "10", "2", 9, 1, "body"⟩, ⟨"body:52", "52", "2", 51, 1, "body"⟩, ⟨"body:52", "52", "2", 51, 1, "body"⟩, ⟨"body:52", "52", "3", 51, 2, "body"⟩, ⟨"body:53", "53", "1", 52, 0, "body"⟩, ⟨"body:53", "53", "1", 52, 0, "body"⟩, ⟨"body:55", "37", "2", 36, 1, "body"⟩, ⟨"body:55", "55", "1", 54, 0, "body"⟩, ⟨"body:55", "55", "1", 54, 0, "body"⟩, ⟨"body:56", "49", "", 48, 0, "body"⟩, ⟨"body:56", "54", "", 53, 2, "body"⟩, ⟨"body:56", "55", "", 54, 4, "body"⟩, ⟨"body:58", "59", "", 58, 4, "body"⟩, ⟨"body:59", "59", "1", 58, 0, "body"⟩, ⟨"body:59", "59", "1", 58, 0, "body"⟩, ⟨"body:60", "51", "5", 50, 12, "body"⟩, ⟨"body:60", "60", "1", 59, 0, "body"⟩, ⟨"body:60", "60", "1", 59, 0, "body"⟩, ⟨"body:60", "60", "1", 59, 0, "body"⟩, ⟨"body:60", "60", "1", 59, 0, "body"⟩, ⟨"body:60", "60", "2", 59, 1, "body"⟩, ⟨"body:61", "57", "", 56, 0, "body"⟩, ⟨"body:61", "58", "", 57, 3, "body"⟩, ⟨"body:61", "59", "", 58, 4, "body"⟩, ⟨"body:62", "27", "", 26, 4, "body"⟩, ⟨"body:62", "31", "", 30, 17, "body"⟩, ⟨"body:62", "32", "", 31, 6, "body"⟩, ⟨"body:62", "33", "", 32, 0, "body"⟩, ⟨"body:62", "35", "", 34, 0, "body"⟩, ⟨"body:62", "39", "", 38, 11, "body"⟩, ⟨"body:62", "46", "", 45, 5, "body"⟩, ⟨"body:62", "58", "", 57, 3, "body"⟩, ⟨"body:62", "59", "", 58, 4, "body"⟩, ⟨"body:63", "39", "", 38, 11, "body"⟩, ⟨"body:63", "63", "1", 62, 0, "body"⟩, ⟨"body:63", "63", "3", 62, 2, "body"⟩, ⟨"body:63", "63", "1", 62, 0, "body"⟩, ⟨"body:63", "63", "2", 62, 1, "body"⟩, ⟨"body:70", "23", "", 22, 7, "body"⟩, ⟨"body:70", "37", "", 36, 4, "body"⟩, ⟨"body:70", "39", "", 38, 11, "body"⟩, ⟨"body:70", "41", "", 40, 5, "body"⟩, ⟨"body:70", "52", "", 51, 6, "body"⟩, ⟨"body:70", "70", "1/i", 69, 1, "body"⟩, ⟨"body:70", "70", "1/i", 69, 1, "body"⟩, ⟨"body:70", "70", "1/ii", 69, 2, "body"⟩, ⟨"body:70", "70", "1/iii", 69, 3, "body"⟩, ⟨"body:70", "70", "1/iv", 69, 4, "body"⟩, ⟨"body:70", "70", "1/v", 69, 5, "body"⟩, ⟨"body:70", "70", "1", 69, 0, "body"⟩, ⟨"body:71", "71", "2", 70, 1, "body"⟩, ⟨"body:75", "75", "1", 74, 0, "body"⟩, ⟨"body:76", "76", "2", 75, 1, "body"⟩, ⟨"body:76", "76", "1", 75, 0, "body"⟩, ⟨"body:80", "79", "", 78, 0, "body"⟩]
def instr_27_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-2019-2", 186), ("body:51", "ACT-IV-1969", 87), ("body:51", "ACT-IV-1969", 87), ("body:51", "Anti-Dumping Duties (Amendment) Act, 2022", 962), ("body:67", "Anti-Dumping Duties Ordinance, 2000", 962), ("body:72", "ACT-V-1908", 165)]
def instr_27_defRefs : List (String × String × Nat) :=
  []
def instr_27 : Instr :=
  { code := "ACT-XIV-2015",
    title := "Anti-Dumping Duties Act, 2015",
    year := 2015,
    sections := instr_27_sections,
    defs := instr_27_defs,
    internalRefs := instr_27_internalRefs,
    externalRefs := instr_27_externalRefs,
    defRefs := instr_27_defRefs }
theorem instr_27_missing_sec : internalMissingSectionFaults instr_27 = [] := by decide +kernel
theorem instr_27_omitted_sec : internalOmittedSectionFaults instr_27 = [] := by decide +kernel
theorem instr_27_missing_sub : internalMissingSubFaults instr_27 = [("body:22", "20", "2/i")] := by decide +kernel
theorem instr_27_omitted_sub : internalOmittedSubFaults instr_27 = [] := by decide +kernel
theorem instr_27_external : externalFaults statuteIndex statuteIndexTree instr_27 = [("body:51", "Anti-Dumping Duties (Amendment) Act, 2022"), ("body:67", "Anti-Dumping Duties Ordinance, 2000")] := by decide +kernel
theorem instr_27_defrefs : defRefFaults instr_27 = [] := by decide +kernel
theorem instr_27_dup_secs : duplicateSectionKeys instr_27 = [] := by decide +kernel
def instr_27_dup_subs_expected_0 : List (String × String) := [("body:2", "d/i"), ("body:2", "d/ii")]
theorem instr_27_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_27_sections_0, [], [], [], []⟩ = instr_27_dup_subs_expected_0 := by decide +kernel
def instr_27_dup_subs_expected_1 : List (String × String) := []
theorem instr_27_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_27_sections_1, [], [], [], []⟩ = instr_27_dup_subs_expected_1 := by decide +kernel
theorem instr_27_dup_subs : duplicateSubPaths instr_27 = instr_27_dup_subs_expected_0 ++ (instr_27_dup_subs_expected_1) := ((splitDupSub instr_27_sections_0 (instr_27_sections_1)).trans (appEq instr_27_dup_subs_0 instr_27_dup_subs_1))
theorem instr_27_body_gaps : bodySectionGaps instr_27 = [] := by decide +kernel

-- ACT-VII-2010: Anti-Money Laundering (AML) Act, 2010
def instr_28_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:AML/CFT", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:AML/CFT regulatory authority", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:attachment", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:beneficial owner", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:business relationship", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:CDD", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:company", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:competent authorities", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:corporate group", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:CTR", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:DNFBPs", .inForce⟩, ⟨"xii/a", .inForce⟩, ⟨"xii/b", .inForce⟩, ⟨"xii/c", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:Director General", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:financial institution", .inForce⟩, ⟨"xiv/a", .inForce⟩, ⟨"xiv/b", .inForce⟩, ⟨"xiv/c", .inForce⟩, ⟨"xiv/d", .inForce⟩, ⟨"xiv/e", .inForce⟩, ⟨"xiv/f", .inForce⟩, ⟨"xiv/g", .inForce⟩, ⟨"xiv/g/i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:FMU", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:foreign serious offence", .inForce⟩, ⟨"xvi/a", .inForce⟩, ⟨"xvi/b", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:investigating officer", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:investigating or prosecuting agency", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:legal arrangements", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:legal person", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:National Executive Committee", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:occasional transactions", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:oversight body for SRP", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:predicate offence", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:proceeds of crime", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"def:proliferation financing", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"def:property", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"def:property involved in money laundering", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"def:record", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"def:regulator", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"def:reporting entity", .inForce⟩, ⟨"xxxv", .inForce⟩, ⟨"def:risk", .inForce⟩, ⟨"xxxvi", .inForce⟩, ⟨"def:SBP", .inForce⟩, ⟨"xxxvii", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"xxxviii", .inForce⟩, ⟨"def:SECP", .inForce⟩, ⟨"xxxix", .inForce⟩, ⟨"def:SRB", .inForce⟩, ⟨"xl", .inForce⟩, ⟨"def:Suspicious Transaction Report", .inForce⟩, ⟨"xli", .inForce⟩, ⟨"def:targeted financial sanctions", .inForce⟩, ⟨"xlii", .inForce⟩, ⟨"def:transfer", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"8/d", .inForce⟩, ⟨"8/e", .inForce⟩, ⟨"8/f", .inForce⟩, ⟨"8/g", .inForce⟩, ⟨"8/h", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/j", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩]⟩,
   ⟨"body", "6B", .inForce, []⟩,
   ⟨"body", "6C", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"2", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .omitted⟩]⟩,
   ⟨"body", "7A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "7B", .inForce, []⟩,
   ⟨"body", "7C", .inForce, []⟩,
   ⟨"body", "7D", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7E", .inForce, []⟩,
   ⟨"body", "7F", .inForce, []⟩,
   ⟨"body", "7G", .inForce, []⟩,
   ⟨"body", "7H", .inForce, []⟩,
   ⟨"body", "7I", .inForce, []⟩,
   ⟨"body", "7J", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def instr_28_sections_1 : List Section :=
  [⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"3A/a", .inForce⟩, ⟨"3A/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "9A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/c/iv", .inForce⟩, ⟨"1/c/v", .inForce⟩, ⟨"1/c/vi", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .omitted⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .omitted⟩]⟩,
   ⟨"body", "16", .omitted, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .omitted⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .omitted⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/d/i", .inForce⟩, ⟨"2/d/ii", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩]
def instr_28_sections_2 : List Section :=
  [⟨"sch1", "sectionI", .inForce, [⟨"109", .inForce⟩, ⟨"111", .inForce⟩, ⟨"112", .inForce⟩, ⟨"113", .inForce⟩, ⟨"115", .inForce⟩, ⟨"116", .inForce⟩, ⟨"117", .inForce⟩, ⟨"118", .inForce⟩, ⟨"119", .inForce⟩, ⟨"120", .inForce⟩, ⟨"120B", .inForce⟩, ⟨"121", .inForce⟩, ⟨"121A", .inForce⟩, ⟨"122", .inForce⟩, ⟨"161", .inForce⟩, ⟨"162", .inForce⟩, ⟨"163", .inForce⟩, ⟨"164", .inForce⟩, ⟨"165", .inForce⟩, ⟨"165A", .inForce⟩, ⟨"302", .inForce⟩, ⟨"316", .inForce⟩, ⟨"327", .inForce⟩, ⟨"336A", .inForce⟩, ⟨"336A/e", .inForce⟩, ⟨"336A/f", .inForce⟩, ⟨"336A/v", .inForce⟩, ⟨"336A/v/vi", .inForce⟩, ⟨"337K", .inForce⟩, ⟨"343", .inForce⟩, ⟨"344", .inForce⟩, ⟨"345", .inForce⟩, ⟨"346", .inForce⟩, ⟨"347", .inForce⟩, ⟨"348", .inForce⟩, ⟨"363", .inForce⟩, ⟨"364", .inForce⟩, ⟨"364A", .inForce⟩, ⟨"365A", .inForce⟩, ⟨"365B", .inForce⟩, ⟨"366", .inForce⟩, ⟨"366A", .inForce⟩, ⟨"366B", .inForce⟩, ⟨"367", .inForce⟩, ⟨"367A", .inForce⟩, ⟨"368", .inForce⟩, ⟨"369", .inForce⟩, ⟨"370", .inForce⟩, ⟨"371", .inForce⟩, ⟨"371A", .inForce⟩, ⟨"371B", .inForce⟩, ⟨"374", .inForce⟩, ⟨"376", .inForce⟩, ⟨"379", .inForce⟩, ⟨"380", .inForce⟩, ⟨"381", .inForce⟩, ⟨"381A", .inForce⟩, ⟨"382", .inForce⟩, ⟨"384", .inForce⟩, ⟨"385", .inForce⟩, ⟨"392", .inForce⟩, ⟨"395", .inForce⟩, ⟨"402", .inForce⟩, ⟨"402B", .inForce⟩, ⟨"406", .inForce⟩, ⟨"411", .inForce⟩, ⟨"412", .inForce⟩, ⟨"413", .inForce⟩, ⟨"414", .inForce⟩, ⟨"417", .inForce⟩, ⟨"421", .inForce⟩, ⟨"422", .inForce⟩, ⟨"423", .inForce⟩, ⟨"424", .inForce⟩, ⟨"465", .inForce⟩, ⟨"467", .inForce⟩, ⟨"468", .inForce⟩, ⟨"471", .inForce⟩, ⟨"474", .inForce⟩, ⟨"475", .inForce⟩, ⟨"476", .inForce⟩, ⟨"477", .inForce⟩, ⟨"477A", .inForce⟩, ⟨"482", .inForce⟩, ⟨"483", .inForce⟩, ⟨"484", .inForce⟩, ⟨"485", .inForce⟩, ⟨"486", .inForce⟩, ⟨"487", .inForce⟩, ⟨"488", .inForce⟩, ⟨"489", .inForce⟩, ⟨"489A", .inForce⟩, ⟨"489B", .inForce⟩, ⟨"489C", .inForce⟩, ⟨"489D", .inForce⟩, ⟨"489E", .inForce⟩, ⟨"493A", .inForce⟩, ⟨"496A", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩]⟩,
   ⟨"sch1", "sectionI/109", .inForce, []⟩,
   ⟨"sch1", "sectionI/111", .inForce, []⟩,
   ⟨"sch1", "sectionI/112", .inForce, []⟩,
   ⟨"sch1", "sectionI/113", .inForce, []⟩,
   ⟨"sch1", "sectionI/115", .inForce, []⟩,
   ⟨"sch1", "sectionI/116", .inForce, []⟩,
   ⟨"sch1", "sectionI/117", .inForce, []⟩,
   ⟨"sch1", "sectionI/118", .inForce, []⟩,
   ⟨"sch1", "sectionI/119", .inForce, []⟩,
   ⟨"sch1", "sectionI/120", .inForce, []⟩,
   ⟨"sch1", "sectionI/120B", .inForce, []⟩,
   ⟨"sch1", "sectionI/121", .inForce, []⟩,
   ⟨"sch1", "sectionI/121A", .inForce, []⟩,
   ⟨"sch1", "sectionI/122", .inForce, []⟩,
   ⟨"sch1", "sectionI/161", .inForce, []⟩,
   ⟨"sch1", "sectionI/162", .inForce, []⟩,
   ⟨"sch1", "sectionI/163", .inForce, []⟩,
   ⟨"sch1", "sectionI/164", .inForce, []⟩,
   ⟨"sch1", "sectionI/165", .inForce, []⟩,
   ⟨"sch1", "sectionI/165A", .inForce, []⟩,
   ⟨"sch1", "sectionI/302", .inForce, []⟩,
   ⟨"sch1", "sectionI/316", .inForce, []⟩,
   ⟨"sch1", "sectionI/327", .inForce, []⟩,
   ⟨"sch1", "sectionI/336A", .inForce, [⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"v", .inForce⟩, ⟨"v/vi", .inForce⟩]⟩,
   ⟨"sch1", "sectionI/337K", .inForce, []⟩,
   ⟨"sch1", "sectionI/343", .inForce, []⟩,
   ⟨"sch1", "sectionI/344", .inForce, []⟩,
   ⟨"sch1", "sectionI/345", .inForce, []⟩,
   ⟨"sch1", "sectionI/346", .inForce, []⟩,
   ⟨"sch1", "sectionI/347", .inForce, []⟩,
   ⟨"sch1", "sectionI/348", .inForce, []⟩,
   ⟨"sch1", "sectionI/363", .inForce, []⟩,
   ⟨"sch1", "sectionI/364", .inForce, []⟩,
   ⟨"sch1", "sectionI/364A", .inForce, []⟩,
   ⟨"sch1", "sectionI/364A", .inForce, []⟩,
   ⟨"sch1", "sectionI/365A", .inForce, []⟩,
   ⟨"sch1", "sectionI/365B", .inForce, []⟩,
   ⟨"sch1", "sectionI/366", .inForce, []⟩,
   ⟨"sch1", "sectionI/366A", .inForce, []⟩,
   ⟨"sch1", "sectionI/366B", .inForce, []⟩,
   ⟨"sch1", "sectionI/367", .inForce, []⟩,
   ⟨"sch1", "sectionI/367A", .inForce, []⟩,
   ⟨"sch1", "sectionI/368", .inForce, []⟩,
   ⟨"sch1", "sectionI/369", .inForce, []⟩,
   ⟨"sch1", "sectionI/370", .inForce, []⟩,
   ⟨"sch1", "sectionI/371", .inForce, []⟩,
   ⟨"sch1", "sectionI/371A", .inForce, []⟩,
   ⟨"sch1", "sectionI/371B", .inForce, []⟩,
   ⟨"sch1", "sectionI/374", .inForce, []⟩,
   ⟨"sch1", "sectionI/376", .inForce, []⟩,
   ⟨"sch1", "sectionI/379", .inForce, []⟩,
   ⟨"sch1", "sectionI/380", .inForce, []⟩,
   ⟨"sch1", "sectionI/381", .inForce, []⟩,
   ⟨"sch1", "sectionI/381A", .inForce, []⟩,
   ⟨"sch1", "sectionI/382", .inForce, []⟩,
   ⟨"sch1", "sectionI/384", .inForce, []⟩,
   ⟨"sch1", "sectionI/385", .inForce, []⟩,
   ⟨"sch1", "sectionI/392", .inForce, []⟩,
   ⟨"sch1", "sectionI/395", .inForce, []⟩,
   ⟨"sch1", "sectionI/402", .inForce, []⟩,
   ⟨"sch1", "sectionI/402B", .inForce, []⟩,
   ⟨"sch1", "sectionI/406", .inForce, []⟩,
   ⟨"sch1", "sectionI/411", .inForce, []⟩,
   ⟨"sch1", "sectionI/412", .inForce, []⟩,
   ⟨"sch1", "sectionI/413", .inForce, []⟩,
   ⟨"sch1", "sectionI/414", .inForce, []⟩,
   ⟨"sch1", "sectionI/417", .inForce, []⟩,
   ⟨"sch1", "sectionI/421", .inForce, []⟩,
   ⟨"sch1", "sectionI/422", .inForce, []⟩,
   ⟨"sch1", "sectionI/423", .inForce, []⟩,
   ⟨"sch1", "sectionI/424", .inForce, []⟩,
   ⟨"sch1", "sectionI/465", .inForce, []⟩,
   ⟨"sch1", "sectionI/467", .inForce, []⟩,
   ⟨"sch1", "sectionI/468", .inForce, []⟩,
   ⟨"sch1", "sectionI/471", .inForce, []⟩,
   ⟨"sch1", "sectionI/474", .inForce, []⟩,
   ⟨"sch1", "sectionI/475", .inForce, []⟩,
   ⟨"sch1", "sectionI/467", .inForce, []⟩,
   ⟨"sch1", "sectionI/476", .inForce, []⟩,
   ⟨"sch1", "sectionI/477", .inForce, []⟩,
   ⟨"sch1", "sectionI/477A", .inForce, []⟩,
   ⟨"sch1", "sectionI/482", .inForce, []⟩,
   ⟨"sch1", "sectionI/483", .inForce, []⟩,
   ⟨"sch1", "sectionI/484", .inForce, []⟩,
   ⟨"sch1", "sectionI/485", .inForce, []⟩,
   ⟨"sch1", "sectionI/486", .inForce, []⟩,
   ⟨"sch1", "sectionI/487", .inForce, []⟩,
   ⟨"sch1", "sectionI/488", .inForce, []⟩,
   ⟨"sch1", "sectionI/489", .inForce, []⟩,
   ⟨"sch1", "sectionI/489A", .inForce, []⟩,
   ⟨"sch1", "sectionI/489B", .inForce, []⟩,
   ⟨"sch1", "sectionI/489C", .inForce, []⟩,
   ⟨"sch1", "sectionI/489D", .inForce, []⟩,
   ⟨"sch1", "sectionI/489E", .inForce, []⟩,
   ⟨"sch1", "sectionI/493A", .inForce, []⟩,
   ⟨"sch1", "sectionI/496A", .inForce, []⟩,
   ⟨"sch1", "sectionI/19", .inForce, []⟩,
   ⟨"sch1", "sectionI/20", .inForce, []⟩,
   ⟨"sch1", "sectionIII", .inForce, [⟨"14", .inForce⟩]⟩,
   ⟨"sch1", "sectionIII/14", .inForce, []⟩,
   ⟨"sch1", "sectionIV", .inForce, [⟨"66", .inForce⟩, ⟨"67", .inForce⟩, ⟨"68", .inForce⟩, ⟨"69", .inForce⟩, ⟨"70", .inForce⟩]⟩,
   ⟨"sch1", "sectionIV/66", .inForce, []⟩,
   ⟨"sch1", "sectionIV/67", .inForce, []⟩,
   ⟨"sch1", "sectionIV/68", .inForce, []⟩,
   ⟨"sch1", "sectionIV/69", .inForce, []⟩,
   ⟨"sch1", "sectionIV/70", .inForce, []⟩,
   ⟨"sch1", "sectionV", .inForce, [⟨"13", .inForce⟩]⟩,
   ⟨"sch1", "sectionV/13", .inForce, []⟩,
   ⟨"sch1", "sectionVI", .inForce, []⟩,
   ⟨"sch1", "sectionVII", .inForce, [⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"22", .inForce⟩]⟩,
   ⟨"sch1", "sectionVII/17", .inForce, []⟩,
   ⟨"sch1", "sectionVII/18", .inForce, []⟩,
   ⟨"sch1", "sectionVII/19", .inForce, []⟩,
   ⟨"sch1", "sectionVII/22", .inForce, []⟩,
   ⟨"sch1", "sectionVIII", .inForce, [⟨"5", .inForce⟩, ⟨"9", .inForce⟩, ⟨"11", .inForce⟩, ⟨"13", .inForce⟩, ⟨"15", .inForce⟩, ⟨"41", .inForce⟩, ⟨"42", .inForce⟩]⟩,
   ⟨"sch1", "sectionVIII/5", .inForce, []⟩,
   ⟨"sch1", "sectionVIII/9", .inForce, []⟩,
   ⟨"sch1", "sectionVIII/11", .inForce, []⟩,
   ⟨"sch1", "sectionVIII/13", .inForce, []⟩,
   ⟨"sch1", "sectionVIII/15", .inForce, []⟩,
   ⟨"sch1", "sectionVIII/41", .inForce, []⟩,
   ⟨"sch1", "sectionVIII/42", .inForce, []⟩,
   ⟨"sch1", "sectionX", .inForce, [⟨"9", .inForce⟩]⟩,
   ⟨"sch1", "sectionX/9", .inForce, []⟩,
   ⟨"sch1", "sectionXI", .inForce, []⟩]
def instr_28_sections_3 : List Section :=
  [⟨"sch2", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"sch2", "2", .inForce, []⟩,
   ⟨"sch3", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩]⟩,
   ⟨"sch3", "2", .inForce, []⟩,
   ⟨"sch4", "1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"sch4", "2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩]
def instr_28_sections : List Section :=
  instr_28_sections_0 ++ (instr_28_sections_1 ++ (instr_28_sections_2 ++ (instr_28_sections_3)))
def instr_28_defs : List String :=
  ["AML/CFT", "AML/CFT regulatory authority", "attachment", "beneficial owner", "business relationship", "CDD", "company", "competent authorities", "corporate group", "Court", "CTR", "DNFBPs", "Director General", "financial institution", "FMU", "foreign serious offence", "investigating officer", "investigating or prosecuting agency", "legal arrangements", "legal person", "National Executive Committee", "occasional transactions", "oversight body for SRP", "person", "predicate offence", "prescribed", "proceeds of crime", "proliferation financing", "property", "property involved in money laundering", "record", "regulator", "reporting entity", "risk", "SBP", "Schedule", "SECP", "SRB", "Suspicious Transaction Report", "targeted financial sanctions", "transfer"]
def instr_28_internalRefs : List InternalRef :=
  [⟨"body:2", "6A", "", 6, 12, "body"⟩, ⟨"body:2", "8", "", 20, 7, "body"⟩, ⟨"body:2", "7A", "", 10, 10, "body"⟩, ⟨"body:2", "20", "", 33, 3, "body"⟩, ⟨"body:2", "6", "3", 5, 2, "body"⟩, ⟨"body:2", "6", "", 5, 16, "body"⟩, ⟨"body:2", "24", "", 37, 4, "body"⟩, ⟨"body:2", "5", "", 4, 25, "body"⟩, ⟨"body:2", "3", "", 2, 5, "body"⟩, ⟨"body:2", "7", "", 9, 13, "body"⟩, ⟨"body:3", "3", "a", 2, 0, "body"⟩, ⟨"body:3", "3", "b", 2, 1, "body"⟩, ⟨"body:3", "3", "c", 2, 2, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "6A", "2/i", 6, 10, "body"⟩, ⟨"body:5", "6C", "", 8, 4, "body"⟩, ⟨"body:5", "6A", "2/i", 6, 10, "body"⟩, ⟨"body:5", "6C", "", 8, 4, "body"⟩, ⟨"body:6", "6", "4/c", 5, 6, "body"⟩, ⟨"body:6A", "7A", "", 10, 10, "body"⟩, ⟨"body:6A", "7H", "", 17, 0, "body"⟩, ⟨"body:6A", "7A", "", 10, 10, "body"⟩, ⟨"body:6A", "7H", "", 17, 0, "body"⟩, ⟨"body:6A", "7", "1", 9, 0, "body"⟩, ⟨"body:6A", "7", "3", 9, 7, "body"⟩, ⟨"body:6A", "7", "6", 9, 11, "body"⟩, ⟨"body:6A", "7A", "", 10, 10, "body"⟩, ⟨"body:6A", "7H", "", 17, 0, "body"⟩, ⟨"body:6A", "7", "1", 9, 0, "body"⟩, ⟨"body:6A", "7", "3", 9, 7, "body"⟩, ⟨"body:6A", "7", "6", 9, 11, "body"⟩, ⟨"body:6A", "7A", "", 10, 10, "body"⟩, ⟨"body:6A", "7H", "", 17, 0, "body"⟩, ⟨"body:6A", "7", "1", 9, 0, "body"⟩, ⟨"body:6A", "7", "3", 9, 7, "body"⟩, ⟨"body:6A", "7", "6", 9, 11, "body"⟩, ⟨"body:6A", "7A", "", 10, 10, "body"⟩, ⟨"body:6A", "7H", "", 17, 0, "body"⟩, ⟨"body:7", "12", "", 25, 0, "body"⟩, ⟨"body:7", "7", "1", 9, 0, "body"⟩, ⟨"body:7", "7", "2", 9, 6, "body"⟩, ⟨"body:7", "7", "3", 9, 7, "body"⟩, ⟨"body:7I", "7", "1", 9, 0, "body"⟩, ⟨"body:7I", "7", "3", 9, 7, "body"⟩, ⟨"body:7I", "7", "6", 9, 11, "body"⟩, ⟨"body:7I", "7A", "", 10, 10, "body"⟩, ⟨"body:7I", "7H", "", 17, 0, "body"⟩, ⟨"body:7I", "6A", "2/h", 6, 9, "body"⟩, ⟨"body:8", "9", "2", 21, 2, "body"⟩, ⟨"body:8", "8", "1", 20, 0, "body"⟩, ⟨"body:8", "8", "1", 20, 0, "body"⟩, ⟨"body:8", "8", "1", 20, 0, "body"⟩, ⟨"body:8", "8", "1", 20, 0, "body"⟩, ⟨"body:9", "8", "1", 20, 0, "body"⟩, ⟨"body:9", "14", "", 27, 15, "body"⟩, ⟨"body:9", "15", "", 28, 6, "body"⟩, ⟨"body:9", "8", "1", 20, 0, "body"⟩, ⟨"body:9", "14", "", 27, 15, "body"⟩, ⟨"body:9", "15", "", 28, 6, "body"⟩, ⟨"body:9", "8", "1", 20, 0, "body"⟩, ⟨"body:9", "14", "", 27, 15, "body"⟩, ⟨"body:9", "15", "", 28, 6, "body"⟩, ⟨"body:9", "8", "1", 20, 0, "body"⟩, ⟨"body:9", "14", "", 27, 15, "body"⟩, ⟨"body:9", "15", "", 28, 6, "body"⟩, ⟨"body:9", "8", "1", 20, 0, "body"⟩, ⟨"body:9", "9", "1", 21, 0, "body"⟩, ⟨"body:9", "9", "1", 21, 0, "body"⟩, ⟨"body:9", "9", "2", 21, 2, "body"⟩, ⟨"body:9", "9", "6", 21, 14, "body"⟩, ⟨"body:10", "9", "6", 21, 14, "body"⟩, ⟨"body:10", "8", "", 20, 7, "body"⟩, ⟨"body:11", "9", "6", 21, 14, "body"⟩, ⟨"body:11", "10", "", 23, 1, "body"⟩, ⟨"body:11", "11", "1", 24, 0, "body"⟩, ⟨"body:12", "7", "", 9, 13, "body"⟩, ⟨"body:13", "13", "1", 26, 0, "body"⟩, ⟨"body:14", "13", "", 26, 13, "body"⟩, ⟨"body:14", "14", "2", 27, 10, "body"⟩, ⟨"body:14", "14", "1/c/i", 27, 4, "body"⟩, ⟨"body:14", "14", "1", 27, 0, "body"⟩, ⟨"body:15", "15", "1", 28, 0, "body"⟩, ⟨"body:17", "14", "", 27, 15, "body"⟩, ⟨"body:17", "15", "", 28, 6, "body"⟩, ⟨"body:17", "9", "", 21, 16, "body"⟩, ⟨"body:17", "9", "", 21, 16, "body"⟩, ⟨"body:17", "17", "1", 30, 0, "body"⟩, ⟨"body:17", "17", "1", 30, 0, "body"⟩, ⟨"body:18", "14", "", 27, 15, "body"⟩, ⟨"body:18", "15", "", 28, 6, "body"⟩, ⟨"body:18", "9", "", 21, 16, "body"⟩, ⟨"body:18", "18", "1", 31, 0, "body"⟩, ⟨"body:18", "18", "1", 31, 0, "body"⟩, ⟨"body:18", "18", "1", 31, 0, "body"⟩, ⟨"body:21", "4", "", 3, 2, "body"⟩, ⟨"body:21", "33", "1", 46, 0, "body"⟩, ⟨"body:21", "21", "1/b", 34, 2, "body"⟩, ⟨"body:25", "25", "1", 38, 0, "body"⟩, ⟨"body:26", "3", "", 2, 5, "body"⟩, ⟨"body:26", "26", "1", 39, 0, "body"⟩, ⟨"body:27", "27", "1", 40, 0, "body"⟩, ⟨"body:29", "4", "", 3, 2, "body"⟩, ⟨"body:29", "16", "", 29, 0, "body"⟩, ⟨"body:29", "14", "", 27, 15, "body"⟩, ⟨"body:29", "15", "", 28, 6, "body"⟩, ⟨"body:29", "29", "2", 42, 5, "body"⟩, ⟨"body:29", "29", "1", 42, 0, "body"⟩, ⟨"body:30", "8", "", 20, 7, "body"⟩, ⟨"body:30", "9", "", 21, 16, "body"⟩, ⟨"body:30", "3", "", 2, 5, "body"⟩, ⟨"body:30", "27", "", 40, 6, "body"⟩, ⟨"body:30", "28", "", 41, 0, "body"⟩, ⟨"body:30", "30", "3", 43, 2, "body"⟩, ⟨"body:30", "30", "4", 43, 3, "body"⟩, ⟨"body:30", "30", "3", 43, 2, "body"⟩, ⟨"body:33", "7", "", 9, 13, "body"⟩, ⟨"body:34", "34", "1", 47, 0, "body"⟩, ⟨"body:37", "37", "1", 50, 0, "body"⟩, ⟨"body:38", "23", "", 36, 4, "body"⟩, ⟨"body:38", "23", "", 36, 4, "body"⟩, ⟨"body:38", "38", "1/a", 51, 1, "body"⟩, ⟨"body:38", "38", "1/b", 51, 2, "body"⟩, ⟨"body:38", "38", "2/a", 51, 7, "body"⟩, ⟨"body:38", "38", "2/b", 51, 8, "body"⟩, ⟨"body:38", "38", "1", 51, 0, "body"⟩, ⟨"body:38", "38", "2", 51, 6, "body"⟩, ⟨"body:39", "39", "2", 52, 1, "body"⟩]
def instr_28_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIII-1956", 617), ("body:2", "ACT-XLII-1997", 389), ("body:2", "ACT-XIV-1948", 341), ("body:2", "ACT-XXVII-1997", 571), ("body:3", "PO-X-1984", 961), ("body:20", "ACT-V-1898", 164), ("body:21", "ACT-V-1898", 164), ("body:21", "ACT-V-1898", 164), ("body:22", "ACT-V-1898", 164), ("body:22", "ACT-V-1898", 164), ("body:27", "ACT-V-1898", 164), ("body:38", "ACT-III-1909", 52), ("body:38", "ACT-V-1920", 169), ("body:39", "Anti- Narcotics Force Act, 1997", 962), ("body:39", "ACT-XXVII-1997", 571), ("body:39", "ORD-XVIII-1999", 848), ("body:40", "ACT-XLV-1860", 399), ("body:41", "ACT-VII-1990", 228), ("body:41", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 950), ("body:41", "ACT-VII-1990", 228), ("body:41", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 950), ("sch1:sectionI", "ACT-XLV-1860", 399), ("sch1:sectionI/496A", "ACT-XI-1878", 280), ("sch1:sectionIII", "ACT-XXXI-1946", 598), ("sch1:sectionIV", "ORD-XXXIV-1962", 923), ("sch1:sectionV", "ORD-XX-1965", 855), ("sch1:sectionVI", "Securities and Exchange Ordinance, 1969", 962), ("sch1:sectionVII", "ORD-XVIII-1979", 846), ("sch1:sectionVIII", "ACT-XXV-1997", 554), ("sch1:sectionVIII/42", "ACT-XXVII-1997", 571), ("sch1:sectionX", "ORD-XVIII-1999", 848), ("sch1:sectionXI", "ORD-XLV-2000", 827), ("sch4:2", "ORD-X-1961", 775), ("sch4:2", "ACT-XIV-1966", 342)]
def instr_28_defRefs : List (String × String × Nat) :=
  []
def instr_28 : Instr :=
  { code := "ACT-VII-2010",
    title := "Anti-Money Laundering (AML) Act, 2010",
    year := 2010,
    sections := instr_28_sections,
    defs := instr_28_defs,
    internalRefs := instr_28_internalRefs,
    externalRefs := instr_28_externalRefs,
    defRefs := instr_28_defRefs }
theorem instr_28_missing_sec : internalMissingSectionFaults instr_28 = [] := by decide +kernel
theorem instr_28_omitted_sec : internalOmittedSectionFaults instr_28 = [("body:29", "16")] := by decide +kernel
theorem instr_28_missing_sub : internalMissingSubFaults instr_28 = [] := by decide +kernel
theorem instr_28_omitted_sub : internalOmittedSubFaults instr_28 = [] := by decide +kernel
theorem instr_28_external : externalFaults statuteIndex statuteIndexTree instr_28 = [("body:39", "Anti- Narcotics Force Act, 1997"), ("sch1:sectionVI", "Securities and Exchange Ordinance, 1969")] := by decide +kernel
theorem instr_28_defrefs : defRefFaults instr_28 = [] := by decide +kernel
theorem instr_28_dup_secs : duplicateSectionKeys instr_28 = ["sch1:sectionI/364A", "sch1:sectionI/467"] := by decide +kernel
def instr_28_dup_subs_expected_0 : List (String × String) := [("body:2", "i"), ("body:2", "ii"), ("body:2", "ii"), ("body:2", "iii"), ("body:2", "iv"), ("body:2", "v"), ("body:2", "vi"), ("body:2", "vii"), ("body:2", "viii"), ("body:2", "ix"), ("body:2", "x"), ("body:2", "xi"), ("body:2", "xii"), ("body:7", "2")]
theorem instr_28_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_28_sections_0, [], [], [], []⟩ = instr_28_dup_subs_expected_0 := by decide +kernel
def instr_28_dup_subs_expected_1 : List (String × String) := []
theorem instr_28_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_28_sections_1, [], [], [], []⟩ = instr_28_dup_subs_expected_1 := by decide +kernel
def instr_28_dup_subs_expected_2 : List (String × String) := []
theorem instr_28_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_28_sections_2, [], [], [], []⟩ = instr_28_dup_subs_expected_2 := by decide +kernel
def instr_28_dup_subs_expected_3 : List (String × String) := []
theorem instr_28_dup_subs_3 : duplicateSubPaths ⟨"", "", 0, instr_28_sections_3, [], [], [], []⟩ = instr_28_dup_subs_expected_3 := by decide +kernel
theorem instr_28_dup_subs : duplicateSubPaths instr_28 = instr_28_dup_subs_expected_0 ++ (instr_28_dup_subs_expected_1 ++ (instr_28_dup_subs_expected_2 ++ (instr_28_dup_subs_expected_3))) := ((splitDupSub instr_28_sections_0 (instr_28_sections_1 ++ (instr_28_sections_2 ++ (instr_28_sections_3)))).trans (appEq instr_28_dup_subs_0 ((splitDupSub instr_28_sections_1 (instr_28_sections_2 ++ (instr_28_sections_3))).trans (appEq instr_28_dup_subs_1 ((splitDupSub instr_28_sections_2 (instr_28_sections_3)).trans (appEq instr_28_dup_subs_2 instr_28_dup_subs_3))))))
theorem instr_28_body_gaps : bodySectionGaps instr_28 = [] := by decide +kernel

-- ACT-XXX-2021: Anti-Rape (Investigation and Trial) Act, 2021
def instr_29_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:child", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:independent support adviser", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:scheduled offences", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:sex offender", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:special committee", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:Special Court", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:victim", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"sch2", "1", .inForce, []⟩,
   ⟨"sch2", "2", .inForce, []⟩,
   ⟨"sch2", "3", .inForce, [⟨"expl", .inForce⟩]⟩]
def instr_29_defs : List String :=
  ["child", "Code", "Government", "independent support adviser", "Schedule", "scheduled offences", "sex offender", "special committee", "Special Court", "victim"]
def instr_29_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 3, "body"⟩, ⟨"body:2", "11", "", 10, 4, "body"⟩, ⟨"body:2", "15", "", 14, 6, "body"⟩, ⟨"body:2", "3", "", 2, 10, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:10", "9", "", 8, 9, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩, ⟨"body:11", "11", "3", 10, 2, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:23", "23", "3", 22, 2, "body"⟩, ⟨"body:23", "23", "2", 22, 1, "body"⟩, ⟨"body:26", "26", "1", 25, 0, "body"⟩]
def instr_29_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-XL-2016", 382), ("body:2", "ACT-XL-2016", 382), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-V-1898", 164), ("body:2", "Qanoon-e-Shahadat Order, 1984", 962), ("body:6", "ACT-XVI-2020", 441), ("body:6", "ACT-XVI-2020", 441), ("body:16", "ACT-XXVII-1997", 571), ("body:26", "ACT-XLV-1860", 399), ("sch1:1", "ACT-XLV-1860", 399), ("sch1:2", "ACT-XLV-1860", 399), ("sch1:3", "ACT-XL-2016", 382), ("sch1:3", "ACT-XL-2016", 382), ("sch1:4", "ACT-XXVII-1997", 571), ("sch1:4", "ACT-XLV-1860", 399), ("sch1:4", "ACT-XLV-1860", 399), ("sch1:4", "ACT-XLV-1860", 399), ("sch1:4", "ACT-XLV-1860", 399), ("sch1:4", "ACT-XLV-1860", 399), ("sch1:4", "ACT-XLV-1860", 399), ("sch1:4", "ACT-XLV-1860", 399), ("sch1:4", "ACT-XLV-1860", 399), ("sch1:4", "ACT-XLV-1860", 399), ("sch1:4", "ACT-XLV-1860", 399), ("sch1:4", "ACT-XLV-1860", 399), ("sch1:4", "ACT-XLV-1860", 399), ("sch1:4", "ACT-XLV-1860", 399), ("sch2:1", "ACT-XLV-1860", 399), ("sch2:1", "ACT-XLV-1860", 399), ("sch2:1", "ACT-XLV-1860", 399), ("sch2:1", "ACT-XLV-1860", 399), ("sch2:1", "ACT-XLV-1860", 399), ("sch2:1", "ACT-XLV-1860", 399), ("sch2:1", "ACT-XLV-1860", 399), ("sch2:1", "ACT-XLV-1860", 399), ("sch2:1", "ACT-XLV-1860", 399), ("sch2:1", "ACT-XLV-1860", 399), ("sch2:1", "ACT-XLV-1860", 399), ("sch2:1", "ACT-XLV-1860", 399), ("sch2:1", "ACT-XLV-1860", 399), ("sch2:1", "ACT-XLV-1860", 399), ("sch2:1", "ACT-XLV-1860", 399), ("sch2:1", "ACT-XLV-1860", 399), ("sch2:1", "ACT-XLV-1860", 399), ("sch2:1", "ACT-XLV-1860", 399), ("sch2:1", "ACT-XLV-1860", 399), ("sch2:2", "ACT-XLV-1860", 399), ("sch2:3", "ACT-XXVII-1997", 571), ("sch2:3", "ACT-XLV-1860", 399), ("sch2:3", "ACT-XLV-1860", 399), ("sch2:3", "ACT-XLV-1860", 399), ("sch2:3", "ACT-XLV-1860", 399), ("sch2:3", "ACT-XLV-1860", 399), ("sch2:3", "ACT-XLV-1860", 399), ("sch2:3", "ACT-XLV-1860", 399), ("sch2:3", "ACT-XLV-1860", 399), ("sch2:3", "ACT-XLV-1860", 399), ("sch2:3", "ACT-XLV-1860", 399), ("sch2:3", "ACT-XLV-1860", 399), ("sch2:3", "ACT-XLV-1860", 399), ("sch2:3", "ACT-XLV-1860", 399), ("sch2:3", "ACT-XLV-1860", 399), ("sch2:3", "ACT-XLV-1860", 399), ("sch2:3", "ACT-XLV-1860", 399), ("sch2:3", "ACT-XLV-1860", 399), ("sch2:3", "ACT-XLV-1860", 399), ("sch2:3", "ACT-XLV-1860", 399)]
def instr_29_defRefs : List (String × String × Nat) :=
  []
def instr_29 : Instr :=
  { code := "ACT-XXX-2021",
    title := "Anti-Rape (Investigation and Trial) Act, 2021",
    year := 2021,
    sections := instr_29_sections,
    defs := instr_29_defs,
    internalRefs := instr_29_internalRefs,
    externalRefs := instr_29_externalRefs,
    defRefs := instr_29_defRefs }
theorem instr_29_missing_sec : internalMissingSectionFaults instr_29 = [] := by decide +kernel
theorem instr_29_omitted_sec : internalOmittedSectionFaults instr_29 = [] := by decide +kernel
theorem instr_29_missing_sub : internalMissingSubFaults instr_29 = [] := by decide +kernel
theorem instr_29_omitted_sub : internalOmittedSubFaults instr_29 = [] := by decide +kernel
theorem instr_29_external : externalFaults statuteIndex statuteIndexTree instr_29 = [("body:2", "Qanoon-e-Shahadat Order, 1984")] := by decide +kernel
theorem instr_29_defrefs : defRefFaults instr_29 = [] := by decide +kernel
theorem instr_29_dup_secs : duplicateSectionKeys instr_29 = [] := by decide +kernel
theorem instr_29_dup_subs : duplicateSubPaths instr_29 = [] := by decide +kernel
theorem instr_29_body_gaps : bodySectionGaps instr_29 = [] := by decide +kernel

-- ACT-VII-1976: Antiquities Act, 1975.
def instr_30_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Advisory Committee", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:antiquity", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"c/iv", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:dealer", .inForce⟩, ⟨"def:deal in antiquities", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:export", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:immovable antiquity", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"g/ii", .inForce⟩, ⟨"g/iii", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/h", .inForce⟩, ⟨"def:national monument", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"def:owner", .inForce⟩, ⟨"6/i/i", .inForce⟩, ⟨"6/i/ii", .inForce⟩, ⟨"6/i/iii", .inForce⟩, ⟨"6/j", .inForce⟩, ⟨"def:protected antiquity", .inForce⟩, ⟨"6/k", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "13A", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "38", .omitted, []⟩]
def instr_30_defs : List String :=
  ["Advisory Committee", "antiquity", "dealer", "deal in antiquities", "export", "immovable antiquity", "national monument", "owner", "protected antiquity", "rules"]
def instr_30_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:2", "10", "", 10, 4, "body"⟩, ⟨"body:5A", "5A", "2", 5, 1, "body"⟩, ⟨"body:5A", "5A", "1", 5, 0, "body"⟩, ⟨"body:5A", "5A", "2", 5, 1, "body"⟩, ⟨"body:6", "6", "1", 6, 0, "body"⟩, ⟨"body:6", "6", "1", 6, 0, "body"⟩, ⟨"body:6", "6", "1", 6, 0, "body"⟩, ⟨"body:9", "9", "2", 9, 1, "body"⟩, ⟨"body:9", "9", "1", 9, 0, "body"⟩, ⟨"body:9", "9", "3", 9, 3, "body"⟩, ⟨"body:10", "10", "1", 10, 0, "body"⟩, ⟨"body:10", "10", "1", 10, 0, "body"⟩, ⟨"body:11", "10", "", 10, 4, "body"⟩, ⟨"body:11", "11", "1", 11, 0, "body"⟩, ⟨"body:12", "12", "1", 12, 0, "body"⟩, ⟨"body:13", "12", "", 12, 13, "body"⟩, ⟨"body:14", "12", "", 12, 13, "body"⟩, ⟨"body:14", "14", "1", 15, 0, "body"⟩, ⟨"body:15", "12", "", 12, 13, "body"⟩, ⟨"body:16", "16", "1", 17, 0, "body"⟩, ⟨"body:17", "12", "", 12, 13, "body"⟩, ⟨"body:17", "17", "3", 18, 2, "body"⟩, ⟨"body:19", "19", "1", 20, 0, "body"⟩, ⟨"body:19", "19", "2", 20, 1, "body"⟩, ⟨"body:20", "20", "1", 21, 0, "body"⟩, ⟨"body:21", "21", "1", 22, 0, "body"⟩, ⟨"body:23", "23", "1", 24, 0, "body"⟩, ⟨"body:23", "23", "2", 24, 1, "body"⟩, ⟨"body:24", "24", "1", 25, 0, "body"⟩, ⟨"body:25", "25", "1", 26, 0, "body"⟩, ⟨"body:25", "25", "5", 26, 7, "body"⟩, ⟨"body:26", "26", "1", 27, 0, "body"⟩, ⟨"body:27", "27", "1", 28, 0, "body"⟩, ⟨"body:27", "27", "2", 28, 1, "body"⟩, ⟨"body:28", "28", "1", 29, 0, "body"⟩, ⟨"body:28", "28", "1", 29, 0, "body"⟩, ⟨"body:29", "29", "1", 30, 0, "body"⟩, ⟨"body:29", "29", "1", 30, 0, "body"⟩, ⟨"body:29", "29", "1", 30, 0, "body"⟩, ⟨"body:29", "29", "4", 30, 6, "body"⟩, ⟨"body:34", "5A", "", 5, 4, "body"⟩, ⟨"body:34", "19", "", 20, 3, "body"⟩, ⟨"body:34", "25", "", 26, 9, "body"⟩, ⟨"body:34", "26", "", 27, 5, "body"⟩, ⟨"body:34", "27", "", 28, 3, "body"⟩, ⟨"body:34", "29", "", 30, 8, "body"⟩, ⟨"body:34", "34", "3", 35, 2, "body"⟩, ⟨"body:34", "34", "1", 35, 0, "body"⟩, ⟨"body:34", "34", "2", 35, 1, "body"⟩, ⟨"body:37", "16", "2", 17, 4, "body"⟩]
def instr_30_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-I-1894", 5), ("body:10", "Antiquities Act, 1968", 962), ("body:15", "ACT-I-1894", 5), ("body:26", "ACT-IV-1969", 87)]
def instr_30_defRefs : List (String × String × Nat) :=
  []
def instr_30 : Instr :=
  { code := "ACT-VII-1976",
    title := "Antiquities Act, 1975.",
    year := 1975,
    sections := instr_30_sections,
    defs := instr_30_defs,
    internalRefs := instr_30_internalRefs,
    externalRefs := instr_30_externalRefs,
    defRefs := instr_30_defRefs }
theorem instr_30_missing_sec : internalMissingSectionFaults instr_30 = [] := by decide +kernel
theorem instr_30_omitted_sec : internalOmittedSectionFaults instr_30 = [] := by decide +kernel
theorem instr_30_missing_sub : internalMissingSubFaults instr_30 = [] := by decide +kernel
theorem instr_30_omitted_sub : internalOmittedSubFaults instr_30 = [] := by decide +kernel
theorem instr_30_external : externalFaults statuteIndex statuteIndexTree instr_30 = [("body:10", "Antiquities Act, 1968")] := by decide +kernel
theorem instr_30_defrefs : defRefFaults instr_30 = [] := by decide +kernel
theorem instr_30_dup_secs : duplicateSectionKeys instr_30 = [] := by decide +kernel
theorem instr_30_dup_subs : duplicateSubPaths instr_30 = [] := by decide +kernel
theorem instr_30_body_gaps : bodySectionGaps instr_30 = [] := by decide +kernel

-- ACT-XXI-2024: Apostille Act, 2024
def instr_31_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:certification", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:competent authority", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Apostille Convention", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Convention State", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:apostille certificate", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩]
def instr_31_defs : List String :=
  ["certification", "competent authority", "Apostille Convention", "Convention State", "apostille certificate"]
def instr_31_internalRefs : List InternalRef :=
  [⟨"body:8", "2", "", 1, 13, "body"⟩, ⟨"body:8", "3", "", 2, 2, "body"⟩]
def instr_31_externalRefs : List (String × String × Nat) :=
  []
def instr_31_defRefs : List (String × String × Nat) :=
  []
def instr_31 : Instr :=
  { code := "ACT-XXI-2024",
    title := "Apostille Act, 2024",
    year := 2024,
    sections := instr_31_sections,
    defs := instr_31_defs,
    internalRefs := instr_31_internalRefs,
    externalRefs := instr_31_externalRefs,
    defRefs := instr_31_defRefs }
theorem instr_31_missing_sec : internalMissingSectionFaults instr_31 = [] := by decide +kernel
theorem instr_31_omitted_sec : internalOmittedSectionFaults instr_31 = [] := by decide +kernel
theorem instr_31_missing_sub : internalMissingSubFaults instr_31 = [] := by decide +kernel
theorem instr_31_omitted_sub : internalOmittedSubFaults instr_31 = [] := by decide +kernel
theorem instr_31_external : externalFaults statuteIndex statuteIndexTree instr_31 = [] := by decide +kernel
theorem instr_31_defrefs : defRefFaults instr_31 = [] := by decide +kernel
theorem instr_31_dup_secs : duplicateSectionKeys instr_31 = [] := by decide +kernel
theorem instr_31_dup_subs : duplicateSubPaths instr_31 = [("body:8", "a"), ("body:8", "b"), ("body:8", "a"), ("body:8", "b"), ("body:8", "a"), ("body:8", "b"), ("body:8", "c"), ("body:8", "d")] := by decide +kernel
theorem instr_31_body_gaps : bodySectionGaps instr_31 = [] := by decide +kernel

-- ACT-I-2018: Apprenticeship Act 2018
def instr_32_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:apprentice", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:apprenticeship", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:apprenticeship fund", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:authority", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:competent authority", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:designated trade", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:employer", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:establishment", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:informal apprenticeship", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:NVQF", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:stipend", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩]
def instr_32_defs : List String :=
  ["apprentice", "apprenticeship", "apprenticeship fund", "authority", "Board", "competent authority", "designated trade", "employer", "establishment", "informal apprenticeship", "NVQF", "prescribed", "rules", "stipend"]
def instr_32_internalRefs : List InternalRef :=
  [⟨"body:2", "6", "", 5, 7, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩]
def instr_32_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XV-2011", 421), ("body:18", "Apprenticeship Ordinance, 1962", 962)]
def instr_32_defRefs : List (String × String × Nat) :=
  []
def instr_32 : Instr :=
  { code := "ACT-I-2018",
    title := "Apprenticeship Act 2018",
    year := 2018,
    sections := instr_32_sections,
    defs := instr_32_defs,
    internalRefs := instr_32_internalRefs,
    externalRefs := instr_32_externalRefs,
    defRefs := instr_32_defRefs }
theorem instr_32_missing_sec : internalMissingSectionFaults instr_32 = [] := by decide +kernel
theorem instr_32_omitted_sec : internalOmittedSectionFaults instr_32 = [] := by decide +kernel
theorem instr_32_missing_sub : internalMissingSubFaults instr_32 = [] := by decide +kernel
theorem instr_32_omitted_sub : internalOmittedSubFaults instr_32 = [] := by decide +kernel
theorem instr_32_external : externalFaults statuteIndex statuteIndexTree instr_32 = [("body:18", "Apprenticeship Ordinance, 1962")] := by decide +kernel
theorem instr_32_defrefs : defRefFaults instr_32 = [] := by decide +kernel
theorem instr_32_dup_secs : duplicateSectionKeys instr_32 = [] := by decide +kernel
theorem instr_32_dup_subs : duplicateSubPaths instr_32 = [] := by decide +kernel
theorem instr_32_body_gaps : bodySectionGaps instr_32 = [] := by decide +kernel

-- ACT-IX-2011: Arbitration (International Investment Disputes) Act, 2011
def instr_33_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:award", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Centre", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Convention", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Schedule", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"sch1", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩]
def instr_33_defs : List String :=
  ["award", "Centre", "Convention", "Government", "Schedule"]
def instr_33_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "", 2, 4, "body"⟩, ⟨"body:5", "3", "", 2, 4, "body"⟩, ⟨"body:5", "4", "", 3, 3, "body"⟩, ⟨"body:5", "3", "", 2, 4, "body"⟩, ⟨"body:5", "4", "", 3, 3, "body"⟩, ⟨"sch1:36", "3", "", 2, 4, "body"⟩, ⟨"sch1:36", "4", "", 3, 3, "body"⟩, ⟨"sch1:36", "5", "", 4, 1, "body"⟩, ⟨"sch1:36", "6", "", 5, 0, "body"⟩]
def instr_33_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-X-1940", 265)]
def instr_33_defRefs : List (String × String × Nat) :=
  []
def instr_33 : Instr :=
  { code := "ACT-IX-2011",
    title := "Arbitration (International Investment Disputes) Act, 2011",
    year := 2011,
    sections := instr_33_sections,
    defs := instr_33_defs,
    internalRefs := instr_33_internalRefs,
    externalRefs := instr_33_externalRefs,
    defRefs := instr_33_defRefs }
theorem instr_33_missing_sec : internalMissingSectionFaults instr_33 = [] := by decide +kernel
theorem instr_33_omitted_sec : internalOmittedSectionFaults instr_33 = [] := by decide +kernel
theorem instr_33_missing_sub : internalMissingSubFaults instr_33 = [] := by decide +kernel
theorem instr_33_omitted_sub : internalOmittedSubFaults instr_33 = [] := by decide +kernel
theorem instr_33_external : externalFaults statuteIndex statuteIndexTree instr_33 = [] := by decide +kernel
theorem instr_33_defrefs : defRefFaults instr_33 = [] := by decide +kernel
theorem instr_33_dup_secs : duplicateSectionKeys instr_33 = [] := by decide +kernel
theorem instr_33_dup_subs : duplicateSubPaths instr_33 = [("sch1:36", "1"), ("sch1:36", "2"), ("sch1:36", "1"), ("sch1:36", "2"), ("sch1:36", "1"), ("sch1:36", "1"), ("sch1:36", "2"), ("sch1:36", "1"), ("sch1:36", "2"), ("sch1:36", "3"), ("sch1:36", "1"), ("sch1:36", "2"), ("sch1:36", "1"), ("sch1:36", "2"), ("sch1:36", "1"), ("sch1:36", "2"), ("sch1:36", "3"), ("sch1:36", "4"), ("sch1:36", "1"), ("sch1:36", "1/a"), ("sch1:36", "1/b"), ("sch1:36", "2"), ("sch1:36", "3"), ("sch1:36", "4"), ("sch1:36", "5"), ("sch1:36", "1"), ("sch1:36", "2"), ("sch1:36", "1"), ("sch1:36", "2"), ("sch1:36", "3"), ("sch1:36", "1"), ("sch1:36", "2"), ("sch1:36", "3"), ("sch1:14", "1"), ("sch1:14", "2"), ("sch1:14", "1"), ("sch1:14", "2"), ("sch1:14", "1"), ("sch1:14", "2"), ("sch1:14", "2/a"), ("sch1:14", "2/b")] := by decide +kernel
theorem instr_33_body_gaps : bodySectionGaps instr_33 = [] := by decide +kernel

-- ACT-X-1940: Arbitration Act, 1940
def instr_34_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:arbitration agreement", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:award", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:legal representative", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:reference", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "26A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .repealed, []⟩,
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
   ⟨"sch2", "4", .inForce, []⟩,
   ⟨"sch2", "5", .repealed, []⟩]
def instr_34_defs : List String :=
  ["arbitration agreement", "award", "Court", "legal representative", "reference"]
def instr_34_internalRefs : List InternalRef :=
  [⟨"body:2", "21", "", 20, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:9", "8", "", 7, 5, "body"⟩, ⟨"body:9", "9", "b", 8, 1, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:14", "13", "b", 12, 1, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:18", "17", "", 16, 0, "body"⟩, ⟨"body:19", "16", "3", 15, 6, "body"⟩, ⟨"body:24", "21", "", 20, 0, "body"⟩, ⟨"body:25", "8", "", 7, 5, "body"⟩, ⟨"body:25", "10", "", 9, 3, "body"⟩, ⟨"body:25", "11", "", 10, 4, "body"⟩, ⟨"body:25", "12", "", 11, 5, "body"⟩, ⟨"body:25", "19", "", 18, 0, "body"⟩, ⟨"body:26A", "26A", "2", 26, 1, "body"⟩, ⟨"body:27", "27", "1", 27, 0, "body"⟩, ⟨"body:30", "35", "", 35, 2, "body"⟩, ⟨"body:35", "34", "", 34, 0, "body"⟩, ⟨"body:38", "38", "1", 38, 0, "body"⟩, ⟨"body:40", "21", "", 20, 0, "body"⟩, ⟨"body:41", "41", "b", 41, 1, "body"⟩, ⟨"body:46", "6", "1", 5, 0, "body"⟩, ⟨"body:46", "7", "", 6, 3, "body"⟩, ⟨"body:46", "12", "", 11, 5, "body"⟩, ⟨"body:47", "46", "", 46, 0, "body"⟩]
def instr_34_externalRefs : List (String × String × Nat) :=
  [("body:37", "ACT-IX-1908", 106), ("body:37", "ACT-IX-1908", 106), ("body:37", "ACT-IX-1908", 106), ("body:42", "Chapter VI of the Post Officer Act, 1898", 962)]
def instr_34_defRefs : List (String × String × Nat) :=
  []
def instr_34 : Instr :=
  { code := "ACT-X-1940",
    title := "Arbitration Act, 1940",
    year := 1940,
    sections := instr_34_sections,
    defs := instr_34_defs,
    internalRefs := instr_34_internalRefs,
    externalRefs := instr_34_externalRefs,
    defRefs := instr_34_defRefs }
theorem instr_34_missing_sec : internalMissingSectionFaults instr_34 = [] := by decide +kernel
theorem instr_34_omitted_sec : internalOmittedSectionFaults instr_34 = [] := by decide +kernel
theorem instr_34_missing_sub : internalMissingSubFaults instr_34 = [] := by decide +kernel
theorem instr_34_omitted_sub : internalOmittedSubFaults instr_34 = [] := by decide +kernel
theorem instr_34_external : externalFaults statuteIndex statuteIndexTree instr_34 = [("body:42", "Chapter VI of the Post Officer Act, 1898")] := by decide +kernel
theorem instr_34_defrefs : defRefFaults instr_34 = [] := by decide +kernel
theorem instr_34_dup_secs : duplicateSectionKeys instr_34 = [] := by decide +kernel
theorem instr_34_dup_subs : duplicateSubPaths instr_34 = [] := by decide +kernel
theorem instr_34_body_gaps : bodySectionGaps instr_34 = [] := by decide +kernel

-- ACT-XLVI-1975: Archival Material (Preservation and Export Control) Act, 1975
def instr_35_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Advisory Committee", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:archival material", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:export", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_35_defs : List String :=
  ["Advisory Committee", "archival material", "Director", "export"]
def instr_35_internalRefs : List InternalRef :=
  [⟨"body:6", "5", "", 4, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩]
def instr_35_externalRefs : List (String × String × Nat) :=
  [("body:6", "ACT-IV-1969", 87)]
def instr_35_defRefs : List (String × String × Nat) :=
  []
def instr_35 : Instr :=
  { code := "ACT-XLVI-1975",
    title := "Archival Material (Preservation and Export Control) Act, 1975",
    year := 1975,
    sections := instr_35_sections,
    defs := instr_35_defs,
    internalRefs := instr_35_internalRefs,
    externalRefs := instr_35_externalRefs,
    defRefs := instr_35_defRefs }
theorem instr_35_missing_sec : internalMissingSectionFaults instr_35 = [] := by decide +kernel
theorem instr_35_omitted_sec : internalOmittedSectionFaults instr_35 = [] := by decide +kernel
theorem instr_35_missing_sub : internalMissingSubFaults instr_35 = [] := by decide +kernel
theorem instr_35_omitted_sub : internalOmittedSubFaults instr_35 = [] := by decide +kernel
theorem instr_35_external : externalFaults statuteIndex statuteIndexTree instr_35 = [] := by decide +kernel
theorem instr_35_defrefs : defRefFaults instr_35 = [] := by decide +kernel
theorem instr_35_dup_secs : duplicateSectionKeys instr_35 = [] := by decide +kernel
theorem instr_35_dup_subs : duplicateSubPaths instr_35 = [] := by decide +kernel
theorem instr_35_body_gaps : bodySectionGaps instr_35 = [] := by decide +kernel

-- ACT-XLV-1975: Area Study centres Act, 1975
def instr_36_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Centre", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩]
def instr_36_defs : List String :=
  ["Board", "Centre", "Commission", "Director", "regulations", "rules"]
def instr_36_internalRefs : List InternalRef :=
  [⟨"body:2", "5", "1", 4, 0, "body"⟩, ⟨"body:2", "3", "", 2, 0, "body"⟩, ⟨"body:2", "11", "", 10, 0, "body"⟩, ⟨"body:2", "10", "", 9, 0, "body"⟩, ⟨"body:5", "5", "1/g", 4, 7, "body"⟩]
def instr_36_externalRefs : List (String × String × Nat) :=
  []
def instr_36_defRefs : List (String × String × Nat) :=
  []
def instr_36 : Instr :=
  { code := "ACT-XLV-1975",
    title := "Area Study centres Act, 1975",
    year := 1975,
    sections := instr_36_sections,
    defs := instr_36_defs,
    internalRefs := instr_36_internalRefs,
    externalRefs := instr_36_externalRefs,
    defRefs := instr_36_defRefs }
theorem instr_36_missing_sec : internalMissingSectionFaults instr_36 = [] := by decide +kernel
theorem instr_36_omitted_sec : internalOmittedSectionFaults instr_36 = [] := by decide +kernel
theorem instr_36_missing_sub : internalMissingSubFaults instr_36 = [] := by decide +kernel
theorem instr_36_omitted_sub : internalOmittedSubFaults instr_36 = [] := by decide +kernel
theorem instr_36_external : externalFaults statuteIndex statuteIndexTree instr_36 = [] := by decide +kernel
theorem instr_36_defrefs : defRefFaults instr_36 = [] := by decide +kernel
theorem instr_36_dup_secs : duplicateSectionKeys instr_36 = [] := by decide +kernel
theorem instr_36_dup_subs : duplicateSubPaths instr_36 = [] := by decide +kernel
theorem instr_36_body_gaps : bodySectionGaps instr_36 = [] := by decide +kernel

-- ACT-XV-1947: Armed Forces (Emergency Duties) Act, 1947
def instr_37_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .repealed, []⟩]
def instr_37_defs : List String :=
  []
def instr_37_internalRefs : List InternalRef :=
  [⟨"body:2", "2", "1", 1, 0, "body"⟩]
def instr_37_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIX-1952", 632), ("body:2", "ACT-VI-1953", 199), ("body:2", "ORD-XXXV-1961", 933)]
def instr_37_defRefs : List (String × String × Nat) :=
  []
def instr_37 : Instr :=
  { code := "ACT-XV-1947",
    title := "Armed Forces (Emergency Duties) Act, 1947",
    year := 1947,
    sections := instr_37_sections,
    defs := instr_37_defs,
    internalRefs := instr_37_internalRefs,
    externalRefs := instr_37_externalRefs,
    defRefs := instr_37_defRefs }
theorem instr_37_missing_sec : internalMissingSectionFaults instr_37 = [] := by decide +kernel
theorem instr_37_omitted_sec : internalOmittedSectionFaults instr_37 = [] := by decide +kernel
theorem instr_37_missing_sub : internalMissingSubFaults instr_37 = [] := by decide +kernel
theorem instr_37_omitted_sub : internalOmittedSubFaults instr_37 = [] := by decide +kernel
theorem instr_37_external : externalFaults statuteIndex statuteIndexTree instr_37 = [] := by decide +kernel
theorem instr_37_defrefs : defRefFaults instr_37 = [] := by decide +kernel
theorem instr_37_dup_secs : duplicateSectionKeys instr_37 = [] := by decide +kernel
theorem instr_37_dup_subs : duplicateSubPaths instr_37 = [] := by decide +kernel
theorem instr_37_body_gaps : bodySectionGaps instr_37 = [] := by decide +kernel

-- ORD-CXXII-2002: Armed Forces Civil General Transport Companies and Requisition of Civil Transport Ordinance, 2002
def instr_38_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Armed Forces", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Civil transport", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Prescribed Authority", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩]
def instr_38_defs : List String :=
  ["Armed Forces", "Civil transport", "Prescribed Authority"]
def instr_38_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩]
def instr_38_externalRefs : List (String × String × Nat) :=
  []
def instr_38_defRefs : List (String × String × Nat) :=
  []
def instr_38 : Instr :=
  { code := "ORD-CXXII-2002",
    title := "Armed Forces Civil General Transport Companies and Requisition of Civil Transport Ordinance, 2002",
    year := 2002,
    sections := instr_38_sections,
    defs := instr_38_defs,
    internalRefs := instr_38_internalRefs,
    externalRefs := instr_38_externalRefs,
    defRefs := instr_38_defRefs }
theorem instr_38_missing_sec : internalMissingSectionFaults instr_38 = [] := by decide +kernel
theorem instr_38_omitted_sec : internalOmittedSectionFaults instr_38 = [] := by decide +kernel
theorem instr_38_missing_sub : internalMissingSubFaults instr_38 = [] := by decide +kernel
theorem instr_38_omitted_sub : internalOmittedSubFaults instr_38 = [] := by decide +kernel
theorem instr_38_external : externalFaults statuteIndex statuteIndexTree instr_38 = [] := by decide +kernel
theorem instr_38_defrefs : defRefFaults instr_38 = [] := by decide +kernel
theorem instr_38_dup_secs : duplicateSectionKeys instr_38 = [] := by decide +kernel
theorem instr_38_dup_subs : duplicateSubPaths instr_38 = [] := by decide +kernel
theorem instr_38_body_gaps : bodySectionGaps instr_38 = [] := by decide +kernel

-- ACT-XI-1878: Arms Act, 1878
def instr_39_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .repealed, []⟩,
   ⟨"body", "4", .inForce, [⟨"def:cannon", .inForce⟩, ⟨"def:appropriate Government", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:arms", .inForce⟩, ⟨"def:ammunition", .inForce⟩, ⟨"def:license", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .repealed, []⟩,
   ⟨"body", "9", .repealed, []⟩,
   ⟨"body", "10", .omitted, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .omitted, []⟩,
   ⟨"body", "13", .omitted, []⟩,
   ⟨"body", "14", .omitted, []⟩,
   ⟨"body", "15", .omitted, []⟩,
   ⟨"body", "16", .omitted, []⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"namely", .inForce⟩, ⟨"a", .inForce⟩, ⟨"c", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .omitted, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .omitted, []⟩,
   ⟨"body", "26", .omitted, []⟩,
   ⟨"body", "27", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .omitted, []⟩,
   ⟨"body", "30", .omitted, []⟩,
   ⟨"body", "31", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "32", .omitted, []⟩,
   ⟨"body", "33", .inForce, []⟩]
def instr_39_defs : List String :=
  ["cannon", "appropriate Government", "arms", "ammunition", "license"]
def instr_39_internalRefs : List InternalRef :=
  [⟨"body:17", "5", "", 4, 0, "body"⟩, ⟨"body:17", "6", "", 5, 1, "body"⟩, ⟨"body:19", "5", "", 4, 0, "body"⟩, ⟨"body:19", "6", "", 5, 1, "body"⟩, ⟨"body:19", "17", "c", 16, 2, "body"⟩, ⟨"body:19", "17", "e", 16, 4, "body"⟩, ⟨"body:20", "19", "a", 18, 1, "body"⟩, ⟨"body:20", "19", "c", 18, 2, "body"⟩, ⟨"body:21", "19", "", 18, 5, "body"⟩, ⟨"body:21", "20", "", 19, 0, "body"⟩]
def instr_39_externalRefs : List (String × String × Nat) :=
  [("body:1", "ACT-L-1950", 121), ("body:7", "ACT-IV-1969", 87), ("body:20", "ACT-XLV-1860", 399)]
def instr_39_defRefs : List (String × String × Nat) :=
  []
def instr_39 : Instr :=
  { code := "ACT-XI-1878",
    title := "Arms Act, 1878",
    year := 1878,
    sections := instr_39_sections,
    defs := instr_39_defs,
    internalRefs := instr_39_internalRefs,
    externalRefs := instr_39_externalRefs,
    defRefs := instr_39_defRefs }
theorem instr_39_missing_sec : internalMissingSectionFaults instr_39 = [] := by decide +kernel
theorem instr_39_omitted_sec : internalOmittedSectionFaults instr_39 = [] := by decide +kernel
theorem instr_39_missing_sub : internalMissingSubFaults instr_39 = [] := by decide +kernel
theorem instr_39_omitted_sub : internalOmittedSubFaults instr_39 = [] := by decide +kernel
theorem instr_39_external : externalFaults statuteIndex statuteIndexTree instr_39 = [] := by decide +kernel
theorem instr_39_defrefs : defRefFaults instr_39 = [] := by decide +kernel
theorem instr_39_dup_secs : duplicateSectionKeys instr_39 = [] := by decide +kernel
theorem instr_39_dup_subs : duplicateSubPaths instr_39 = [] := by decide +kernel
theorem instr_39_body_gaps : bodySectionGaps instr_39 = [] := by decide +kernel

-- ACT-XIX-1937: Arya Marriage Validation Act, 1937
def instr_40_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩]
def instr_40_defs : List String :=
  []
def instr_40_internalRefs : List InternalRef :=
  []
def instr_40_externalRefs : List (String × String × Nat) :=
  []
def instr_40_defRefs : List (String × String × Nat) :=
  []
def instr_40 : Instr :=
  { code := "ACT-XIX-1937",
    title := "Arya Marriage Validation Act, 1937",
    year := 1937,
    sections := instr_40_sections,
    defs := instr_40_defs,
    internalRefs := instr_40_internalRefs,
    externalRefs := instr_40_externalRefs,
    defRefs := instr_40_defRefs }
theorem instr_40_missing_sec : internalMissingSectionFaults instr_40 = [] := by decide +kernel
theorem instr_40_omitted_sec : internalOmittedSectionFaults instr_40 = [] := by decide +kernel
theorem instr_40_missing_sub : internalMissingSubFaults instr_40 = [] := by decide +kernel
theorem instr_40_omitted_sub : internalOmittedSubFaults instr_40 = [] := by decide +kernel
theorem instr_40_external : externalFaults statuteIndex statuteIndexTree instr_40 = [] := by decide +kernel
theorem instr_40_defrefs : defRefFaults instr_40 = [] := by decide +kernel
theorem instr_40_dup_secs : duplicateSectionKeys instr_40 = [] := by decide +kernel
theorem instr_40_dup_subs : duplicateSubPaths instr_40 = [] := by decide +kernel
theorem instr_40_body_gaps : bodySectionGaps instr_40 = [] := by decide +kernel

-- ACT-XXXVIII-2025: Asaan Karobar Act, 2025
def instr_41_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:BOI", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:burden", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:business", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Cabinet Committee", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:electronic document", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Government Agency", .inForce⟩, ⟨"f/i", .inForce⟩, ⟨"f/ii", .inForce⟩, ⟨"f/iii", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Portal", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Registry", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:RIA", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:RMS", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:RLCO", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:Secretary", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:System", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:Unit", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩]
def instr_41_defs : List String :=
  ["BOI", "burden", "business", "Cabinet Committee", "electronic document", "Government Agency", "Portal", "prescribed", "Registry", "RIA", "RMS", "RLCO", "Schedule", "Secretary", "System", "Unit"]
def instr_41_internalRefs : List InternalRef :=
  [⟨"body:2", "13", "", 12, 3, "body"⟩, ⟨"body:2", "7", "", 6, 2, "body"⟩, ⟨"body:2", "5", "", 4, 3, "body"⟩, ⟨"body:6", "8", "", 7, 5, "body"⟩, ⟨"body:6", "5", "3", 4, 2, "body"⟩, ⟨"body:6", "6", "2", 5, 16, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "3", 8, 2, "body"⟩, ⟨"body:11", "10", "", 9, 0, "body"⟩, ⟨"body:11", "8", "", 7, 5, "body"⟩, ⟨"body:12", "9", "", 8, 4, "body"⟩, ⟨"body:12", "10", "", 9, 0, "body"⟩, ⟨"body:12", "11", "", 10, 0, "body"⟩, ⟨"body:14", "13", "3", 12, 2, "body"⟩, ⟨"body:14", "13", "3", 12, 2, "body"⟩, ⟨"body:15", "9", "", 8, 4, "body"⟩, ⟨"body:15", "10", "", 9, 0, "body"⟩, ⟨"body:15", "11", "", 10, 0, "body"⟩, ⟨"body:15", "12", "", 11, 3, "body"⟩, ⟨"body:15", "13", "", 12, 3, "body"⟩, ⟨"body:15", "14", "", 13, 2, "body"⟩, ⟨"body:15", "12", "3", 11, 2, "body"⟩, ⟨"body:15", "8", "", 7, 5, "body"⟩, ⟨"body:15", "15", "3", 14, 2, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:21", "4", "", 3, 7, "body"⟩]
def instr_41_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XV-2001", 836), ("body:4", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:4", "the Constitution", 962), ("body:16", "ORD-LI-2002", 712), ("body:16", "ACT-XL-2016", 382), ("body:18", "ACT-V-2019-2", 186)]
def instr_41_defRefs : List (String × String × Nat) :=
  []
def instr_41 : Instr :=
  { code := "ACT-XXXVIII-2025",
    title := "Asaan Karobar Act, 2025",
    year := 2025,
    sections := instr_41_sections,
    defs := instr_41_defs,
    internalRefs := instr_41_internalRefs,
    externalRefs := instr_41_externalRefs,
    defRefs := instr_41_defRefs }
theorem instr_41_missing_sec : internalMissingSectionFaults instr_41 = [] := by decide +kernel
theorem instr_41_omitted_sec : internalOmittedSectionFaults instr_41 = [] := by decide +kernel
theorem instr_41_missing_sub : internalMissingSubFaults instr_41 = [] := by decide +kernel
theorem instr_41_omitted_sub : internalOmittedSubFaults instr_41 = [] := by decide +kernel
theorem instr_41_external : externalFaults statuteIndex statuteIndexTree instr_41 = [("body:4", "the Constitution of the Islamic Republic of Pakistan"), ("body:4", "the Constitution")] := by decide +kernel
theorem instr_41_defrefs : defRefFaults instr_41 = [] := by decide +kernel
theorem instr_41_dup_secs : duplicateSectionKeys instr_41 = [] := by decide +kernel
theorem instr_41_dup_subs : duplicateSubPaths instr_41 = [] := by decide +kernel
theorem instr_41_body_gaps : bodySectionGaps instr_41 = [] := by decide +kernel

-- ORD-IX-1971: Asian Development Bank Ordinance, 1971
def instr_42_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Agreement", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Bank", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩]
def instr_42_defs : List String :=
  ["Agreement", "Bank"]
def instr_42_internalRefs : List InternalRef :=
  []
def instr_42_externalRefs : List (String × String × Nat) :=
  []
def instr_42_defRefs : List (String × String × Nat) :=
  []
def instr_42 : Instr :=
  { code := "ORD-IX-1971",
    title := "Asian Development Bank Ordinance, 1971",
    year := 1971,
    sections := instr_42_sections,
    defs := instr_42_defs,
    internalRefs := instr_42_internalRefs,
    externalRefs := instr_42_externalRefs,
    defRefs := instr_42_defRefs }
theorem instr_42_missing_sec : internalMissingSectionFaults instr_42 = [] := by decide +kernel
theorem instr_42_omitted_sec : internalOmittedSectionFaults instr_42 = [] := by decide +kernel
theorem instr_42_missing_sub : internalMissingSubFaults instr_42 = [] := by decide +kernel
theorem instr_42_omitted_sub : internalOmittedSubFaults instr_42 = [] := by decide +kernel
theorem instr_42_external : externalFaults statuteIndex statuteIndexTree instr_42 = [] := by decide +kernel
theorem instr_42_defrefs : defRefFaults instr_42 = [] := by decide +kernel
theorem instr_42_dup_secs : duplicateSectionKeys instr_42 = ["sch1:1", "sch1:2", "sch1:3"] := by decide +kernel
theorem instr_42_dup_subs : duplicateSubPaths instr_42 = [] := by decide +kernel
theorem instr_42_body_gaps : bodySectionGaps instr_42 = [] := by decide +kernel

-- ACT-V-2019: Assets Declaration Act, 2019
def instr_43_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:court of law", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:declarant", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:holder of public office", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:undisclosed assets", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:undisclosed expenditure", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:undisclosed sales", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, [⟨"2", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩]
def instr_43_defs : List String :=
  ["court of law", "declarant", "holder of public office", "undisclosed assets", "undisclosed expenditure", "undisclosed sales"]
def instr_43_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 7, "body"⟩, ⟨"body:4", "5", "", 4, 9, "body"⟩, ⟨"body:6", "9", "", 8, 3, "body"⟩, ⟨"body:6", "11", "g", 10, 6, "body"⟩, ⟨"body:7", "6", "", 5, 8, "body"⟩, ⟨"body:8", "3", "", 2, 7, "body"⟩, ⟨"body:18", "3", "", 2, 7, "body"⟩]
def instr_43_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XLIX-2001", 824), ("body:2", "ACT-XXX-2018-2", 594), ("body:2", "ACT-V-2017", 183), ("body:2", "ACT-V-2017", 183), ("body:2", "ORD-XLIX-2001", 824), ("body:2", "ACT-VII-1990", 228), ("body:2", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 950), ("body:2", "ORD-XLIX-2001", 824), ("body:2", "ACT-VII-1990", 228), ("body:2", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 950), ("body:2", "ACT-V-2017", 183), ("body:3", "ORD-XLIX-2001", 824), ("body:3", "ACT-VII-1990", 228), ("body:3", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 950), ("body:5", "ORD-XLIX-2001", 824), ("body:5", "ORD-XLIX-2001", 824), ("body:5", "ORD-XLIX-2001", 824), ("body:5", "ACT-XXX-2018-2", 594), ("body:5", "ORD-XLIX-2001", 824), ("body:5", "ACT-XXX-2018-2", 594), ("body:6", "ACT-VII-1990", 228), ("body:6", "ORD-XLIX-2001", 824), ("body:6", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 950), ("body:6", "ORD-XLIX-2001", 824), ("body:6", "ACT-VII-1990", 228), ("body:6", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 950), ("body:11", "ORD-XLIX-2001", 824), ("body:13", "ACT-XXX-2018", 593), ("body:13", "ACT-XXX-2018-2", 594), ("body:14", "ACT-XXXIV-2017", 625), ("body:14", "ORD-XLIX-2001", 824), ("body:14", "ORD-XLIX-2001", 824), ("body:14", "ORD-XLIX-2001", 824), ("body:19", "Assets Declaration Ordinance, 2019", 962)]
def instr_43_defRefs : List (String × String × Nat) :=
  []
def instr_43 : Instr :=
  { code := "ACT-V-2019",
    title := "Assets Declaration Act, 2019",
    year := 2019,
    sections := instr_43_sections,
    defs := instr_43_defs,
    internalRefs := instr_43_internalRefs,
    externalRefs := instr_43_externalRefs,
    defRefs := instr_43_defRefs }
theorem instr_43_missing_sec : internalMissingSectionFaults instr_43 = [] := by decide +kernel
theorem instr_43_omitted_sec : internalOmittedSectionFaults instr_43 = [] := by decide +kernel
theorem instr_43_missing_sub : internalMissingSubFaults instr_43 = [] := by decide +kernel
theorem instr_43_omitted_sub : internalOmittedSubFaults instr_43 = [] := by decide +kernel
theorem instr_43_external : externalFaults statuteIndex statuteIndexTree instr_43 = [("body:19", "Assets Declaration Ordinance, 2019")] := by decide +kernel
theorem instr_43_defrefs : defRefFaults instr_43 = [] := by decide +kernel
theorem instr_43_dup_secs : duplicateSectionKeys instr_43 = ["sch1:1", "sch1:2", "sch1:3", "sch1:4"] := by decide +kernel
theorem instr_43_dup_subs : duplicateSubPaths instr_43 = [("body:3", "a"), ("body:3", "b"), ("body:5", "a"), ("body:5", "b")] := by decide +kernel
theorem instr_43_body_gaps : bodySectionGaps instr_43 = [] := by decide +kernel

-- ACT-VII-1975: Associated Cement (Vesting) Act, 1974
def instr_44_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Associated Cement", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:commencing day", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Corporation", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "12", .omitted, []⟩]
def instr_44_defs : List String :=
  ["Associated Cement", "commencing day", "Corporation"]
def instr_44_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "2", 3, 2, "body"⟩, ⟨"body:6", "4", "1", 3, 0, "body"⟩, ⟨"body:6", "4", "1", 3, 0, "body"⟩, ⟨"body:6", "4", "1", 3, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩]
def instr_44_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Act, 1913", 962), ("body:5", "Companies Act, 1913", 962)]
def instr_44_defRefs : List (String × String × Nat) :=
  []
def instr_44 : Instr :=
  { code := "ACT-VII-1975",
    title := "Associated Cement (Vesting) Act, 1974",
    year := 1974,
    sections := instr_44_sections,
    defs := instr_44_defs,
    internalRefs := instr_44_internalRefs,
    externalRefs := instr_44_externalRefs,
    defRefs := instr_44_defRefs }
theorem instr_44_missing_sec : internalMissingSectionFaults instr_44 = [] := by decide +kernel
theorem instr_44_omitted_sec : internalOmittedSectionFaults instr_44 = [] := by decide +kernel
theorem instr_44_missing_sub : internalMissingSubFaults instr_44 = [] := by decide +kernel
theorem instr_44_omitted_sub : internalOmittedSubFaults instr_44 = [] := by decide +kernel
theorem instr_44_external : externalFaults statuteIndex statuteIndexTree instr_44 = [("body:2", "Companies Act, 1913"), ("body:5", "Companies Act, 1913")] := by decide +kernel
theorem instr_44_defrefs : defRefFaults instr_44 = [] := by decide +kernel
theorem instr_44_dup_secs : duplicateSectionKeys instr_44 = [] := by decide +kernel
theorem instr_44_dup_subs : duplicateSubPaths instr_44 = [] := by decide +kernel
theorem instr_44_body_gaps : bodySectionGaps instr_44 = [] := by decide +kernel

-- ORD-LXXX-2002: Associated Press of Pakistan Corporation Ordinance, 2002
def instr_45_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Bureau", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Corporation", .inForce⟩, ⟨"da", .inForce⟩, ⟨"def:division concerned", .inForce⟩, ⟨"e", .omitted⟩, ⟨"f", .inForce⟩, ⟨"def:Managing Director", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"ga", .inForce⟩, ⟨"def:Minister", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:subscriber", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩]
def instr_45_defs : List String :=
  ["Board", "Bureau", "Chairman", "Corporation", "division concerned", "Managing Director", "member", "Minister", "prescribed", "regulations", "rules", "subscriber"]
def instr_45_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 0, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩]
def instr_45_externalRefs : List (String × String × Nat) :=
  [("body:12", "ACT-XLV-1860", 399), ("body:16", "ORD-X-1961", 775), ("body:23", "Associated Press of Pakistan (Taking over) Ordinance, 1961", 962)]
def instr_45_defRefs : List (String × String × Nat) :=
  []
def instr_45 : Instr :=
  { code := "ORD-LXXX-2002",
    title := "Associated Press of Pakistan Corporation Ordinance, 2002",
    year := 2002,
    sections := instr_45_sections,
    defs := instr_45_defs,
    internalRefs := instr_45_internalRefs,
    externalRefs := instr_45_externalRefs,
    defRefs := instr_45_defRefs }
theorem instr_45_missing_sec : internalMissingSectionFaults instr_45 = [] := by decide +kernel
theorem instr_45_omitted_sec : internalOmittedSectionFaults instr_45 = [] := by decide +kernel
theorem instr_45_missing_sub : internalMissingSubFaults instr_45 = [] := by decide +kernel
theorem instr_45_omitted_sub : internalOmittedSubFaults instr_45 = [] := by decide +kernel
theorem instr_45_external : externalFaults statuteIndex statuteIndexTree instr_45 = [("body:23", "Associated Press of Pakistan (Taking over) Ordinance, 1961")] := by decide +kernel
theorem instr_45_defrefs : defRefFaults instr_45 = [] := by decide +kernel
theorem instr_45_dup_secs : duplicateSectionKeys instr_45 = [] := by decide +kernel
theorem instr_45_dup_subs : duplicateSubPaths instr_45 = [] := by decide +kernel
theorem instr_45_body_gaps : bodySectionGaps instr_45 = [] := by decide +kernel

-- ORD-XXIII-2001: Auditor General´s (Functions, Powers, Terms and Conditions of Service) Ordinance, 2001
def instr_46_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Auditor-General", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Controller General of Accounts", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "19A", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩]
def instr_46_defs : List String :=
  ["Auditor-General", "Controller General of Accounts", "regulations", "rules"]
def instr_46_internalRefs : List InternalRef :=
  [⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:16", "11", "", 10, 3, "body"⟩]
def instr_46_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2", "ORD-XXIV-2001", 878), ("body:4", "the Constitution", 962), ("body:15", "Companies Ordinance, 1984", 962), ("body:23", "Pakistan (Audit and Accounts) Order, 1973", 962)]
def instr_46_defRefs : List (String × String × Nat) :=
  []
def instr_46 : Instr :=
  { code := "ORD-XXIII-2001",
    title := "Auditor General´s (Functions, Powers, Terms and Conditions of Service) Ordinance, 2001",
    year := 2001,
    sections := instr_46_sections,
    defs := instr_46_defs,
    internalRefs := instr_46_internalRefs,
    externalRefs := instr_46_externalRefs,
    defRefs := instr_46_defRefs }
theorem instr_46_missing_sec : internalMissingSectionFaults instr_46 = [] := by decide +kernel
theorem instr_46_omitted_sec : internalOmittedSectionFaults instr_46 = [] := by decide +kernel
theorem instr_46_missing_sub : internalMissingSubFaults instr_46 = [] := by decide +kernel
theorem instr_46_omitted_sub : internalOmittedSubFaults instr_46 = [] := by decide +kernel
theorem instr_46_external : externalFaults statuteIndex statuteIndexTree instr_46 = [("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:4", "the Constitution"), ("body:15", "Companies Ordinance, 1984"), ("body:23", "Pakistan (Audit and Accounts) Order, 1973")] := by decide +kernel
theorem instr_46_defrefs : defRefFaults instr_46 = [] := by decide +kernel
theorem instr_46_dup_secs : duplicateSectionKeys instr_46 = [] := by decide +kernel
theorem instr_46_dup_subs : duplicateSubPaths instr_46 = [] := by decide +kernel
theorem instr_46_body_gaps : bodySectionGaps instr_46 = [] := by decide +kernel

-- ORD-XXII-1979: Auqaf (Federal Control) (Repeal) Ordinance, 1979
def instr_47_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_47_defs : List String :=
  []
def instr_47_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩]
def instr_47_externalRefs : List (String × String × Nat) :=
  [("body:2", "Auqaf (Federal Control) Act, 1976", 962)]
def instr_47_defRefs : List (String × String × Nat) :=
  []
def instr_47 : Instr :=
  { code := "ORD-XXII-1979",
    title := "Auqaf (Federal Control) (Repeal) Ordinance, 1979",
    year := 1979,
    sections := instr_47_sections,
    defs := instr_47_defs,
    internalRefs := instr_47_internalRefs,
    externalRefs := instr_47_externalRefs,
    defRefs := instr_47_defRefs }
theorem instr_47_missing_sec : internalMissingSectionFaults instr_47 = [] := by decide +kernel
theorem instr_47_omitted_sec : internalOmittedSectionFaults instr_47 = [] := by decide +kernel
theorem instr_47_missing_sub : internalMissingSubFaults instr_47 = [] := by decide +kernel
theorem instr_47_omitted_sub : internalOmittedSubFaults instr_47 = [] := by decide +kernel
theorem instr_47_external : externalFaults statuteIndex statuteIndexTree instr_47 = [("body:2", "Auqaf (Federal Control) Act, 1976")] := by decide +kernel
theorem instr_47_defrefs : defRefFaults instr_47 = [] := by decide +kernel
theorem instr_47_dup_secs : duplicateSectionKeys instr_47 = [] := by decide +kernel
theorem instr_47_dup_subs : duplicateSubPaths instr_47 = [] := by decide +kernel
theorem instr_47_body_gaps : bodySectionGaps instr_47 = [] := by decide +kernel

-- ORD-V-2000: Bahria University Ordinance, 2000
def instr_48_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:affiliated institution", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:authority", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Constituent Units", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:head", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:institute", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Pro-Chancellor", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Rector", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:University", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/k", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"1/xii", .inForce⟩, ⟨"1/xiii", .inForce⟩, ⟨"1/xiv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"5/g", .inForce⟩, ⟨"5/h", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/j", .inForce⟩, ⟨"5/k", .inForce⟩, ⟨"5/l", .inForce⟩, ⟨"5/m", .inForce⟩, ⟨"5/n", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩]
def instr_48_sections_1 : List Section :=
  [⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩]
def instr_48_sections : List Section :=
  instr_48_sections_0 ++ (instr_48_sections_1)
def instr_48_defs : List String :=
  ["Academic Council", "affiliated institution", "authority", "Board", "Chancellor", "Constituent Units", "Committee", "head", "institute", "prescribed", "Pro-Chancellor", "Rector", "Registrar", "University"]
def instr_48_internalRefs : List InternalRef :=
  [⟨"body:2", "19", "", 18, 4, "body"⟩, ⟨"body:2", "15", "", 14, 8, "body"⟩, ⟨"body:2", "16", "", 15, 35, "body"⟩, ⟨"body:2", "18", "", 17, 22, "body"⟩, ⟨"body:2", "8", "", 7, 3, "body"⟩, ⟨"body:2", "9", "", 8, 12, "body"⟩, ⟨"body:4", "4", "3", 3, 24, "body"⟩, ⟨"body:9", "4", "", 3, 27, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩]
def instr_48_externalRefs : List (String × String × Nat) :=
  [("body:31", "ACT-XIX-1925", 359)]
def instr_48_defRefs : List (String × String × Nat) :=
  []
def instr_48 : Instr :=
  { code := "ORD-V-2000",
    title := "Bahria University Ordinance, 2000",
    year := 2000,
    sections := instr_48_sections,
    defs := instr_48_defs,
    internalRefs := instr_48_internalRefs,
    externalRefs := instr_48_externalRefs,
    defRefs := instr_48_defRefs }
theorem instr_48_missing_sec : internalMissingSectionFaults instr_48 = [] := by decide +kernel
theorem instr_48_omitted_sec : internalOmittedSectionFaults instr_48 = [] := by decide +kernel
theorem instr_48_missing_sub : internalMissingSubFaults instr_48 = [] := by decide +kernel
theorem instr_48_omitted_sub : internalOmittedSubFaults instr_48 = [] := by decide +kernel
theorem instr_48_external : externalFaults statuteIndex statuteIndexTree instr_48 = [] := by decide +kernel
theorem instr_48_defrefs : defRefFaults instr_48 = [] := by decide +kernel
theorem instr_48_dup_secs : duplicateSectionKeys instr_48 = [] := by decide +kernel
def instr_48_dup_subs_expected_0 : List (String × String) := []
theorem instr_48_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_48_sections_0, [], [], [], []⟩ = instr_48_dup_subs_expected_0 := by decide +kernel
def instr_48_dup_subs_expected_1 : List (String × String) := []
theorem instr_48_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_48_sections_1, [], [], [], []⟩ = instr_48_dup_subs_expected_1 := by decide +kernel
theorem instr_48_dup_subs : duplicateSubPaths instr_48 = instr_48_dup_subs_expected_0 ++ (instr_48_dup_subs_expected_1) := ((splitDupSub instr_48_sections_0 (instr_48_sections_1)).trans (appEq instr_48_dup_subs_0 instr_48_dup_subs_1))
theorem instr_48_body_gaps : bodySectionGaps instr_48 = [] := by decide +kernel

-- ACT-XVIII-1891: Bankers' Books Evidence Act, 1891
def instr_49_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:company", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:banker", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:bankers' books", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:legal proceeding", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:the Court", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:Judge", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:trial", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:certified copy", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩]
def instr_49_defs : List String :=
  ["company", "banker", "bankers' books", "legal proceeding", "the Court", "Judge", "trial", "certified copy"]
def instr_49_internalRefs : List InternalRef :=
  []
def instr_49_externalRefs : List (String × String × Nat) :=
  []
def instr_49_defRefs : List (String × String × Nat) :=
  []
def instr_49 : Instr :=
  { code := "ACT-XVIII-1891",
    title := "Bankers' Books Evidence Act, 1891",
    year := 1891,
    sections := instr_49_sections,
    defs := instr_49_defs,
    internalRefs := instr_49_internalRefs,
    externalRefs := instr_49_externalRefs,
    defRefs := instr_49_defRefs }
theorem instr_49_missing_sec : internalMissingSectionFaults instr_49 = [] := by decide +kernel
theorem instr_49_omitted_sec : internalOmittedSectionFaults instr_49 = [] := by decide +kernel
theorem instr_49_missing_sub : internalMissingSubFaults instr_49 = [] := by decide +kernel
theorem instr_49_omitted_sub : internalOmittedSubFaults instr_49 = [] := by decide +kernel
theorem instr_49_external : externalFaults statuteIndex statuteIndexTree instr_49 = [] := by decide +kernel
theorem instr_49_defrefs : defRefFaults instr_49 = [] := by decide +kernel
theorem instr_49_dup_secs : duplicateSectionKeys instr_49 = [] := by decide +kernel
theorem instr_49_dup_subs : duplicateSubPaths instr_49 = [] := by decide +kernel
theorem instr_49_body_gaps : bodySectionGaps instr_49 = [] := by decide +kernel

end PkLaw.Gen
