-- shard-weight: 76809 heavy=false
-- Generated shard pk-acts-16 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-XI-2013, ACT-XLIX-2021, ACT-III-2023, ORD-VI-2026, ACT-IX-2021, ORD-XXX-2000, ACT-XXV-2020, ACT-XXIX-2020, ORD-XXXIII-1978, ACT-III-1995, ACT-XXIII-2018, ACT-XVII-2010, ACT-XVI-2024, ACT-I-2021, ORD-XIII-1984, ORD-IV-2001, ACT-V-2016, ORD-LXXIII-2002, ACT-I-2024, ORD-CII-2002, ORD-VI-1978, ORD-III-1961, ACT-XVIII-1850, ORD-XXXI-1983, ACT-XXII-2018, ACT-XXVII-2023, ORD-XVII-1999, ACT-LVII-1952, ACT-XXVII-1953, ACT-LXV-1950, ORD-LXXXIV-2002, ACT-VI-1886-2, ACT-VIII-1953, ACT-XII-1880, ACT-XXXIX-2025, ORD-XVI-1982, ACT-XXIV-1930, ACT-XVIII-1885, ACT-I-1894, ACT-XI-1952, ACT-XIX-1883, ACT-II-1977, ORD-XXIX-1978, ACT-VIII-1892, ORD-XIV-1979, ORD-XIV-1979-2, ORD-XII-1972, ACT-XVIII-1875, ACT-XV-1874, ACT-XII-2023, ACT-XVI-2020, ACT-XXI-1926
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

-- ACT-XI-2013: Islamabad Capital Territory Private Education Institution (Registration and Regulation) Act, 2013
def instr_372_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:college", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:institution", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:privately managed", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:school", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩]
def instr_372_defs : List String :=
  ["Authority", "Board", "Chairman", "college", "Government", "institution", "member", "prescribed", "privately managed", "school"]
def instr_372_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 2, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:14", "13", "", 12, 4, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:19", "13", "", 12, 4, "body"⟩]
def instr_372_externalRefs : List (String × String × Nat) :=
  []
def instr_372_defRefs : List (String × String × Nat) :=
  []
def instr_372 : Instr :=
  { code := "ACT-XI-2013",
    title := "Islamabad Capital Territory Private Education Institution (Registration and Regulation) Act, 2013",
    year := 2013,
    sections := instr_372_sections,
    defs := instr_372_defs,
    internalRefs := instr_372_internalRefs,
    externalRefs := instr_372_externalRefs,
    defRefs := instr_372_defRefs }
theorem instr_372_missing_sec : internalMissingSectionFaults instr_372 = [] := by decide +kernel
theorem instr_372_omitted_sec : internalOmittedSectionFaults instr_372 = [] := by decide +kernel
theorem instr_372_missing_sub : internalMissingSubFaults instr_372 = [] := by decide +kernel
theorem instr_372_omitted_sub : internalOmittedSubFaults instr_372 = [] := by decide +kernel
theorem instr_372_external : externalFaults statuteIndex statuteIndexTree instr_372 = [] := by decide +kernel
theorem instr_372_defrefs : defRefFaults instr_372 = [] := by decide +kernel
theorem instr_372_dup_secs : duplicateSectionKeys instr_372 = [] := by decide +kernel
theorem instr_372_dup_subs : duplicateSubPaths instr_372 = [] := by decide +kernel
theorem instr_372_body_gaps : bodySectionGaps instr_372 = [] := by decide +kernel

-- ACT-XLIX-2021: Islamabad Capital Territory Prohibition of Corporal Punishment Act, 2021
def instr_373_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:care institutions", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:child", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:physical", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/c/iv", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:educational institution", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:work place", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/a/iv", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩, ⟨"2/b/iv", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_373_defs : List String :=
  ["care institutions", "child", "physical", "educational institution", "work place"]
def instr_373_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "", 2, 3, "body"⟩, ⟨"body:4", "3", "", 2, 3, "body"⟩]
def instr_373_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 399), ("body:3", "ACT-XLV-1860", 399), ("body:4", "ACT-XLV-1860", 399)]
def instr_373_defRefs : List (String × String × Nat) :=
  []
def instr_373 : Instr :=
  { code := "ACT-XLIX-2021",
    title := "Islamabad Capital Territory Prohibition of Corporal Punishment Act, 2021",
    year := 2021,
    sections := instr_373_sections,
    defs := instr_373_defs,
    internalRefs := instr_373_internalRefs,
    externalRefs := instr_373_externalRefs,
    defRefs := instr_373_defRefs }
theorem instr_373_missing_sec : internalMissingSectionFaults instr_373 = [] := by decide +kernel
theorem instr_373_omitted_sec : internalOmittedSectionFaults instr_373 = [] := by decide +kernel
theorem instr_373_missing_sub : internalMissingSubFaults instr_373 = [] := by decide +kernel
theorem instr_373_omitted_sub : internalOmittedSubFaults instr_373 = [] := by decide +kernel
theorem instr_373_external : externalFaults statuteIndex statuteIndexTree instr_373 = [] := by decide +kernel
theorem instr_373_defrefs : defRefFaults instr_373 = [] := by decide +kernel
theorem instr_373_dup_secs : duplicateSectionKeys instr_373 = [] := by decide +kernel
theorem instr_373_dup_subs : duplicateSubPaths instr_373 = [] := by decide +kernel
theorem instr_373_body_gaps : bodySectionGaps instr_373 = [] := by decide +kernel

-- ACT-III-2023: Islamabad Capital Territory Prohibition of Interest of Private Loans Act, 2023
def instr_374_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:debtor", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:financial institution", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Interest", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Interest based transactions", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"g/ii", .inForce⟩, ⟨"g/iii", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:loan or debt", .inForce⟩, ⟨"i", .inForce⟩, ⟨"i/i", .inForce⟩, ⟨"i/ii", .inForce⟩, ⟨"i/iii", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:money lender", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩]
def instr_374_defs : List String :=
  ["debtor", "Code", "financial institution", "Government", "Interest", "Interest based transactions", "loan or debt", "money lender", "Prescribed", "Rules"]
def instr_374_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "3", "2", 2, 1, "body"⟩, ⟨"body:13", "13", "2", 12, 1, "body"⟩]
def instr_374_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-V-1898", 164), ("body:2", "ORD-XLVI-2001", 832), ("body:13", "ACT-V-1908", 165), ("body:13", "ACT-V-1908", 165), ("body:18", "West Pakistan Private Money Lenders Ordinance, 1960", 962)]
def instr_374_defRefs : List (String × String × Nat) :=
  []
def instr_374 : Instr :=
  { code := "ACT-III-2023",
    title := "Islamabad Capital Territory Prohibition of Interest of Private Loans Act, 2023",
    year := 2023,
    sections := instr_374_sections,
    defs := instr_374_defs,
    internalRefs := instr_374_internalRefs,
    externalRefs := instr_374_externalRefs,
    defRefs := instr_374_defRefs }
theorem instr_374_missing_sec : internalMissingSectionFaults instr_374 = [] := by decide +kernel
theorem instr_374_omitted_sec : internalOmittedSectionFaults instr_374 = [] := by decide +kernel
theorem instr_374_missing_sub : internalMissingSubFaults instr_374 = [] := by decide +kernel
theorem instr_374_omitted_sub : internalOmittedSubFaults instr_374 = [] := by decide +kernel
theorem instr_374_external : externalFaults statuteIndex statuteIndexTree instr_374 = [("body:18", "West Pakistan Private Money Lenders Ordinance, 1960")] := by decide +kernel
theorem instr_374_defrefs : defRefFaults instr_374 = [] := by decide +kernel
theorem instr_374_dup_secs : duplicateSectionKeys instr_374 = [] := by decide +kernel
theorem instr_374_dup_subs : duplicateSubPaths instr_374 = [] := by decide +kernel
theorem instr_374_body_gaps : bodySectionGaps instr_374 = [] := by decide +kernel

-- ORD-VI-2026: Islamabad Capital Territory Safe City Camera and Surveillance Infrastructure (Protection and Recovery of Penalty) Ordinance, 2026
def instr_375_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩]⟩]
def instr_375_defs : List String :=
  []
def instr_375_internalRefs : List InternalRef :=
  [⟨"body:3", "2", "", 1, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "3", "", 2, 3, "body"⟩, ⟨"body:5", "3", "", 2, 3, "body"⟩, ⟨"body:5", "4", "", 3, 5, "body"⟩, ⟨"body:5", "3", "", 2, 3, "body"⟩, ⟨"body:5", "4", "", 3, 5, "body"⟩, ⟨"body:5", "5", "", 4, 4, "body"⟩]
def instr_375_externalRefs : List (String × String × Nat) :=
  []
def instr_375_defRefs : List (String × String × Nat) :=
  []
def instr_375 : Instr :=
  { code := "ORD-VI-2026",
    title := "Islamabad Capital Territory Safe City Camera and Surveillance Infrastructure (Protection and Recovery of Penalty) Ordinance, 2026",
    year := 2026,
    sections := instr_375_sections,
    defs := instr_375_defs,
    internalRefs := instr_375_internalRefs,
    externalRefs := instr_375_externalRefs,
    defRefs := instr_375_defRefs }
theorem instr_375_missing_sec : internalMissingSectionFaults instr_375 = [] := by decide +kernel
theorem instr_375_omitted_sec : internalOmittedSectionFaults instr_375 = [] := by decide +kernel
theorem instr_375_missing_sub : internalMissingSubFaults instr_375 = [] := by decide +kernel
theorem instr_375_omitted_sub : internalOmittedSubFaults instr_375 = [] := by decide +kernel
theorem instr_375_external : externalFaults statuteIndex statuteIndexTree instr_375 = [] := by decide +kernel
theorem instr_375_defrefs : defRefFaults instr_375 = [] := by decide +kernel
theorem instr_375_dup_secs : duplicateSectionKeys instr_375 = ["body:5"] := by decide +kernel
theorem instr_375_dup_subs : duplicateSubPaths instr_375 = [] := by decide +kernel
theorem instr_375_body_gaps : bodySectionGaps instr_375 = [] := by decide +kernel

-- ACT-IX-2021: Islamabad Capital Territory Senior Citizens Act, 2021
def instr_376_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Act", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:Controlling Ministry", .inForce⟩, ⟨"1/fa", .inForce⟩, ⟨"def:division concerned", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:Indigent", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:Regulations", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:Senior Citizen", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:Welfare", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:Welfare Packages or Grants", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/d/i", .inForce⟩, ⟨"3/d/ii", .inForce⟩, ⟨"3/d/iii", .inForce⟩, ⟨"3/d/iv", .inForce⟩, ⟨"3/d/v", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/e/i", .inForce⟩, ⟨"3/e/ii", .inForce⟩, ⟨"3/e/iii", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_376_defs : List String :=
  ["Act", "Code", "Council", "Court", "Chairperson", "Controlling Ministry", "division concerned", "Fund", "Government", "Indigent", "Prescribed", "Regulations", "Rules", "Senior Citizen", "Welfare", "Welfare Packages or Grants"]
def instr_376_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 5, "body"⟩, ⟨"body:2", "15", "", 14, 12, "body"⟩, ⟨"body:2", "26", "", 25, 0, "body"⟩, ⟨"body:2", "25", "", 24, 0, "body"⟩, ⟨"body:15", "8", "", 7, 21, "body"⟩, ⟨"body:15", "10", "", 9, 3, "body"⟩, ⟨"body:15", "11", "", 10, 18, "body"⟩, ⟨"body:21", "19", "", 18, 2, "body"⟩, ⟨"body:21", "20", "", 19, 0, "body"⟩]
def instr_376_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:14", "ACT-XX-2017", 491), ("body:18", "ACT-V-1908", 165), ("body:21", "Land Revenue Act, 1967", 962), ("body:23", "ACT-XLV-1860", 399)]
def instr_376_defRefs : List (String × String × Nat) :=
  []
def instr_376 : Instr :=
  { code := "ACT-IX-2021",
    title := "Islamabad Capital Territory Senior Citizens Act, 2021",
    year := 2021,
    sections := instr_376_sections,
    defs := instr_376_defs,
    internalRefs := instr_376_internalRefs,
    externalRefs := instr_376_externalRefs,
    defRefs := instr_376_defRefs }
theorem instr_376_missing_sec : internalMissingSectionFaults instr_376 = [] := by decide +kernel
theorem instr_376_omitted_sec : internalOmittedSectionFaults instr_376 = [] := by decide +kernel
theorem instr_376_missing_sub : internalMissingSubFaults instr_376 = [] := by decide +kernel
theorem instr_376_omitted_sub : internalOmittedSubFaults instr_376 = [] := by decide +kernel
theorem instr_376_external : externalFaults statuteIndex statuteIndexTree instr_376 = [("body:21", "Land Revenue Act, 1967")] := by decide +kernel
theorem instr_376_defrefs : defRefFaults instr_376 = [] := by decide +kernel
theorem instr_376_dup_secs : duplicateSectionKeys instr_376 = [] := by decide +kernel
theorem instr_376_dup_subs : duplicateSubPaths instr_376 = [] := by decide +kernel
theorem instr_376_body_gaps : bodySectionGaps instr_376 = [] := by decide +kernel

-- ORD-XXX-2000: Islamabad Capital Territory Shops, Business and Industrial Establishments (Security) Ordinance, 2000
def instr_377_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:establishment", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Government", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩]
def instr_377_defs : List String :=
  ["establishment", "Government"]
def instr_377_internalRefs : List InternalRef :=
  []
def instr_377_externalRefs : List (String × String × Nat) :=
  []
def instr_377_defRefs : List (String × String × Nat) :=
  []
def instr_377 : Instr :=
  { code := "ORD-XXX-2000",
    title := "Islamabad Capital Territory Shops, Business and Industrial Establishments (Security) Ordinance, 2000",
    year := 2000,
    sections := instr_377_sections,
    defs := instr_377_defs,
    internalRefs := instr_377_internalRefs,
    externalRefs := instr_377_externalRefs,
    defRefs := instr_377_defRefs }
theorem instr_377_missing_sec : internalMissingSectionFaults instr_377 = [] := by decide +kernel
theorem instr_377_omitted_sec : internalOmittedSectionFaults instr_377 = [] := by decide +kernel
theorem instr_377_missing_sub : internalMissingSubFaults instr_377 = [] := by decide +kernel
theorem instr_377_omitted_sub : internalOmittedSubFaults instr_377 = [] := by decide +kernel
theorem instr_377_external : externalFaults statuteIndex statuteIndexTree instr_377 = [] := by decide +kernel
theorem instr_377_defrefs : defRefFaults instr_377 = [] := by decide +kernel
theorem instr_377_dup_secs : duplicateSectionKeys instr_377 = [] := by decide +kernel
theorem instr_377_dup_subs : duplicateSubPaths instr_377 = [] := by decide +kernel
theorem instr_377_body_gaps : bodySectionGaps instr_377 = [] := by decide +kernel

-- ACT-XXV-2020: Islamabad Capital Territory Trust Act, 2020.
def instr_378_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:author of the trust", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:beneficiary", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:breach of trust", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:competent authorities", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:department", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:director", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:district intelligence coordination committee", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:financial monitoring unit", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:home department", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:instrument of the trust", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:interest", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:investigating or prosecuting agency", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:law department", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:notice", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:provincial government", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:purpose", .inForce⟩, ⟨"q/i", .inForce⟩, ⟨"q/ii", .inForce⟩, ⟨"q/iii", .inForce⟩, ⟨"q/iv", .inForce⟩, ⟨"q/v", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:registered", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:reporting entity", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:revenue department", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:trust", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:trustee", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:trust property", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, []⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, []⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, []⟩]
def instr_378_sections_1 : List Section :=
  [⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, []⟩,
   ⟨"body", "74", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, []⟩,
   ⟨"body", "78", .inForce, []⟩,
   ⟨"body", "79", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "81", .inForce, []⟩,
   ⟨"body", "82", .inForce, []⟩,
   ⟨"body", "83", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"f/i", .inForce⟩, ⟨"f/ii", .inForce⟩, ⟨"f/iii", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, []⟩,
   ⟨"body", "85", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "86", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "87", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "88", .inForce, []⟩,
   ⟨"body", "89", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "90", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, []⟩,
   ⟨"body", "92", .inForce, []⟩,
   ⟨"body", "93", .inForce, []⟩,
   ⟨"body", "94", .inForce, []⟩,
   ⟨"body", "95", .inForce, []⟩,
   ⟨"body", "96", .inForce, []⟩,
   ⟨"body", "97", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "98", .inForce, []⟩,
   ⟨"body", "99", .inForce, []⟩,
   ⟨"body", "100", .inForce, []⟩,
   ⟨"body", "101", .inForce, []⟩,
   ⟨"body", "102", .inForce, []⟩,
   ⟨"body", "103", .inForce, []⟩,
   ⟨"body", "104", .inForce, []⟩,
   ⟨"body", "105", .inForce, []⟩,
   ⟨"body", "106", .inForce, []⟩,
   ⟨"body", "107", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "108", .inForce, []⟩,
   ⟨"body", "109", .inForce, []⟩,
   ⟨"body", "110", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "111", .inForce, []⟩,
   ⟨"body", "112", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩]
def instr_378_sections : List Section :=
  instr_378_sections_0 ++ (instr_378_sections_1)
def instr_378_defs : List String :=
  ["author of the trust", "beneficiary", "breach of trust", "competent authorities", "department", "director", "district intelligence coordination committee", "financial monitoring unit", "home department", "instrument of the trust", "interest", "investigating or prosecuting agency", "law department", "notice", "prescribed", "provincial government", "purpose", "registered", "reporting entity", "revenue department", "trust", "trustee", "trust property"]
def instr_378_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "", 2, 2, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:16", "13", "", 12, 3, "body"⟩, ⟨"body:16", "15", "", 14, 2, "body"⟩, ⟨"body:16", "14", "", 13, 0, "body"⟩, ⟨"body:16", "13", "", 12, 3, "body"⟩, ⟨"body:17", "20", "", 19, 4, "body"⟩, ⟨"body:17", "22", "", 21, 7, "body"⟩, ⟨"body:17", "23", "", 22, 5, "body"⟩, ⟨"body:17", "20", "", 19, 4, "body"⟩, ⟨"body:17", "20", "", 19, 4, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "4", 16, 4, "body"⟩, ⟨"body:17", "17", "4", 16, 4, "body"⟩, ⟨"body:17", "17", "2", 16, 2, "body"⟩, ⟨"body:17", "17", "3", 16, 3, "body"⟩, ⟨"body:17", "17", "4", 16, 4, "body"⟩, ⟨"body:17", "17", "5", 16, 5, "body"⟩, ⟨"body:17", "17", "6", 16, 6, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:19", "19", "2", 18, 1, "body"⟩, ⟨"body:19", "19", "3", 18, 2, "body"⟩, ⟨"body:23", "22", "", 21, 7, "body"⟩, ⟨"body:23", "23", "1", 22, 0, "body"⟩, ⟨"body:23", "23", "2", 22, 1, "body"⟩, ⟨"body:23", "23", "3", 22, 2, "body"⟩, ⟨"body:31", "23", "", 22, 5, "body"⟩, ⟨"body:33", "32", "", 31, 4, "body"⟩, ⟨"body:38", "25", "", 24, 0, "body"⟩, ⟨"body:38", "27", "", 26, 0, "body"⟩, ⟨"body:42", "35", "", 34, 8, "body"⟩, ⟨"body:42", "38", "", 37, 6, "body"⟩, ⟨"body:48", "29", "", 28, 2, "body"⟩, ⟨"body:52", "32", "", 31, 4, "body"⟩, ⟨"body:53", "32", "", 31, 4, "body"⟩, ⟨"body:68", "68", "2", 67, 1, "body"⟩, ⟨"body:76", "75", "", 74, 2, "body"⟩, ⟨"body:76", "75", "", 74, 2, "body"⟩, ⟨"body:83", "17", "c", 16, 9, "body"⟩, ⟨"body:84", "22", "", 21, 7, "body"⟩, ⟨"body:86", "85", "", 84, 7, "body"⟩, ⟨"body:87", "85", "", 84, 7, "body"⟩, ⟨"body:87", "86", "", 85, 6, "body"⟩, ⟨"body:89", "16", "2/b", 15, 3, "body"⟩, ⟨"body:92", "93", "", 92, 0, "body"⟩, ⟨"body:112", "111", "", 110, 0, "body"⟩]
def instr_378_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-VII-2010", 231), ("body:2", "ACT-VII-2010", 231), ("body:2", "ACT-VII-2010", 231), ("body:2", "ACT-VII-2010", 231), ("body:5", "ACT-IX-1872", 102), ("body:9", "ACT-IX-1872", 102), ("body:15", "ACT-XVI-1908", 433), ("body:15", "ACT-XVI-1908", 433), ("body:16", "ACT-XXVII-1997", 571), ("body:16", "ACT-XIV-1948", 341), ("body:76", "ACT-IX-1872", 102), ("body:94", "ACT-V-1908", 165), ("body:110", "ACT-II-1882", 23), ("body:111", "ACT-II-1882", 23)]
def instr_378_defRefs : List (String × String × Nat) :=
  []
def instr_378 : Instr :=
  { code := "ACT-XXV-2020",
    title := "Islamabad Capital Territory Trust Act, 2020.",
    year := 2020,
    sections := instr_378_sections,
    defs := instr_378_defs,
    internalRefs := instr_378_internalRefs,
    externalRefs := instr_378_externalRefs,
    defRefs := instr_378_defRefs }
theorem instr_378_missing_sec : internalMissingSectionFaults instr_378 = [] := by decide +kernel
theorem instr_378_omitted_sec : internalOmittedSectionFaults instr_378 = [] := by decide +kernel
theorem instr_378_missing_sub : internalMissingSubFaults instr_378 = [("body:83", "17", "c")] := by decide +kernel
theorem instr_378_omitted_sub : internalOmittedSubFaults instr_378 = [] := by decide +kernel
theorem instr_378_external : externalFaults statuteIndex statuteIndexTree instr_378 = [] := by decide +kernel
theorem instr_378_defrefs : defRefFaults instr_378 = [] := by decide +kernel
theorem instr_378_dup_secs : duplicateSectionKeys instr_378 = [] := by decide +kernel
def instr_378_dup_subs_expected_0 : List (String × String) := []
theorem instr_378_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_378_sections_0, [], [], [], []⟩ = instr_378_dup_subs_expected_0 := by decide +kernel
def instr_378_dup_subs_expected_1 : List (String × String) := []
theorem instr_378_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_378_sections_1, [], [], [], []⟩ = instr_378_dup_subs_expected_1 := by decide +kernel
theorem instr_378_dup_subs : duplicateSubPaths instr_378 = instr_378_dup_subs_expected_0 ++ (instr_378_dup_subs_expected_1) := ((splitDupSub instr_378_sections_0 (instr_378_sections_1)).trans (appEq instr_378_dup_subs_0 instr_378_dup_subs_1))
theorem instr_378_body_gaps : bodySectionGaps instr_378 = [] := by decide +kernel

-- ACT-XXIX-2020: Islamabad Capital Territory Waqf Properties Act, 2020
def instr_379_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:administrator", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:beneficiary", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:beneficial owner", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:chief administrator", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:competent authorities", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:district courts", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:High Court", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:investigation or prosecuting agency", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:legal person", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:natural person", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:reporting entity", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:waqf property", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:waqf", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:waqf manager", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩]
def instr_379_defs : List String :=
  ["administrator", "beneficiary", "beneficial owner", "chief administrator", "competent authorities", "district courts", "High Court", "investigation or prosecuting agency", "legal person", "natural person", "person", "prescribed", "reporting entity", "waqf property", "waqf", "waqf manager"]
def instr_379_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 2, "body"⟩, ⟨"body:2", "3", "", 2, 4, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:6", "8", "", 7, 6, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "6", "2", 5, 1, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:8", "6", "", 5, 5, "body"⟩, ⟨"body:8", "6", "", 5, 5, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:12", "10", "", 9, 0, "body"⟩, ⟨"body:12", "11", "", 10, 3, "body"⟩, ⟨"body:12", "10", "", 9, 0, "body"⟩, ⟨"body:12", "11", "", 10, 3, "body"⟩, ⟨"body:12", "10", "", 9, 0, "body"⟩, ⟨"body:12", "11", "", 10, 3, "body"⟩, ⟨"body:13", "8", "", 7, 6, "body"⟩, ⟨"body:16", "8", "", 7, 6, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "2", 16, 8, "body"⟩, ⟨"body:21", "8", "", 7, 6, "body"⟩, ⟨"body:21", "8", "", 7, 6, "body"⟩, ⟨"body:21", "6", "", 5, 5, "body"⟩, ⟨"body:21", "8", "", 7, 6, "body"⟩, ⟨"body:25", "21", "", 20, 7, "body"⟩, ⟨"body:25", "7", "", 6, 2, "body"⟩]
def instr_379_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-VII-2010", 231), ("body:2", "ACT-VII-2010", 231), ("body:2", "ACT-VII-2010", 231), ("body:2", "ACT-VI-1913", 196), ("body:5", "ACT-XLV-1860", 399), ("body:6", "ACT-XVI-1908", 433), ("body:8", "Religious Endowments Act, 1863", 962), ("body:9", "ACT-VII-2010", 231), ("body:20", "ACT-XVII-1967", 452), ("body:22", "ACT-VII-2010", 231), ("body:28", "Auqaf (Federal Control) Act, 1976", 962), ("body:29", "Auqaf (Federal Control) Act, 1976", 962)]
def instr_379_defRefs : List (String × String × Nat) :=
  []
def instr_379 : Instr :=
  { code := "ACT-XXIX-2020",
    title := "Islamabad Capital Territory Waqf Properties Act, 2020",
    year := 2020,
    sections := instr_379_sections,
    defs := instr_379_defs,
    internalRefs := instr_379_internalRefs,
    externalRefs := instr_379_externalRefs,
    defRefs := instr_379_defRefs }
theorem instr_379_missing_sec : internalMissingSectionFaults instr_379 = [] := by decide +kernel
theorem instr_379_omitted_sec : internalOmittedSectionFaults instr_379 = [] := by decide +kernel
theorem instr_379_missing_sub : internalMissingSubFaults instr_379 = [] := by decide +kernel
theorem instr_379_omitted_sub : internalOmittedSubFaults instr_379 = [] := by decide +kernel
theorem instr_379_external : externalFaults statuteIndex statuteIndexTree instr_379 = [("body:8", "Religious Endowments Act, 1863"), ("body:28", "Auqaf (Federal Control) Act, 1976"), ("body:29", "Auqaf (Federal Control) Act, 1976")] := by decide +kernel
theorem instr_379_defrefs : defRefFaults instr_379 = [] := by decide +kernel
theorem instr_379_dup_secs : duplicateSectionKeys instr_379 = [] := by decide +kernel
theorem instr_379_dup_subs : duplicateSubPaths instr_379 = [] := by decide +kernel
theorem instr_379_body_gaps : bodySectionGaps instr_379 = [] := by decide +kernel

-- ORD-XXXIII-1978: Islamabad Club (Administration) Ordinance, 1978
def instr_380_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Administrator", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Company", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Islamabad Club", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Managing Committee", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩]
def instr_380_defs : List String :=
  ["Administrator", "Company", "Islamabad Club", "Managing Committee"]
def instr_380_internalRefs : List InternalRef :=
  [⟨"body:2", "5", "", 4, 0, "body"⟩, ⟨"body:2", "5", "", 4, 0, "body"⟩, ⟨"body:6A", "6A", "1/a", 6, 1, "body"⟩, ⟨"body:6A", "6A", "1/b", 6, 2, "body"⟩]
def instr_380_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Act, 1913", 962), ("body:3", "Companies Act, 1913", 962)]
def instr_380_defRefs : List (String × String × Nat) :=
  []
def instr_380 : Instr :=
  { code := "ORD-XXXIII-1978",
    title := "Islamabad Club (Administration) Ordinance, 1978",
    year := 1978,
    sections := instr_380_sections,
    defs := instr_380_defs,
    internalRefs := instr_380_internalRefs,
    externalRefs := instr_380_externalRefs,
    defRefs := instr_380_defRefs }
theorem instr_380_missing_sec : internalMissingSectionFaults instr_380 = [] := by decide +kernel
theorem instr_380_omitted_sec : internalOmittedSectionFaults instr_380 = [] := by decide +kernel
theorem instr_380_missing_sub : internalMissingSubFaults instr_380 = [] := by decide +kernel
theorem instr_380_omitted_sub : internalOmittedSubFaults instr_380 = [] := by decide +kernel
theorem instr_380_external : externalFaults statuteIndex statuteIndexTree instr_380 = [("body:2", "Companies Act, 1913"), ("body:3", "Companies Act, 1913")] := by decide +kernel
theorem instr_380_defrefs : defRefFaults instr_380 = [] := by decide +kernel
theorem instr_380_dup_secs : duplicateSectionKeys instr_380 = [] := by decide +kernel
theorem instr_380_dup_subs : duplicateSubPaths instr_380 = [] := by decide +kernel
theorem instr_380_body_gaps : bodySectionGaps instr_380 = [] := by decide +kernel

-- ACT-III-1995: Islamabad Consumers Protection Act, 1995
def instr_381_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:complaint", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:consumer", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Services", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:unfair trade practice", .inForce⟩, ⟨"f/i", .inForce⟩, ⟨"f/ii", .inForce⟩, ⟨"f/iii", .inForce⟩, ⟨"f/iv", .inForce⟩, ⟨"f/v", .inForce⟩, ⟨"f/vi", .inForce⟩, ⟨"f/vii", .inForce⟩, ⟨"f/viii", .inForce⟩, ⟨"f/ix", .inForce⟩, ⟨"f/x", .inForce⟩, ⟨"f/xi", .inForce⟩, ⟨"f/xii", .inForce⟩, ⟨"f/xiii", .inForce⟩, ⟨"f/xiv", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8A", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩]
def instr_381_defs : List String :=
  ["Authority", "complaint", "consumer", "Council", "Services", "unfair trade practice"]
def instr_381_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 15, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "2", 7, 1, "body"⟩, ⟨"body:9", "7", "", 6, 2, "body"⟩]
def instr_381_externalRefs : List (String × String × Nat) :=
  [("body:8A", "ACT-V-1898", 164), ("body:10", "ACT-V-1898", 164)]
def instr_381_defRefs : List (String × String × Nat) :=
  []
def instr_381 : Instr :=
  { code := "ACT-III-1995",
    title := "Islamabad Consumers Protection Act, 1995",
    year := 1995,
    sections := instr_381_sections,
    defs := instr_381_defs,
    internalRefs := instr_381_internalRefs,
    externalRefs := instr_381_externalRefs,
    defRefs := instr_381_defRefs }
theorem instr_381_missing_sec : internalMissingSectionFaults instr_381 = [] := by decide +kernel
theorem instr_381_omitted_sec : internalOmittedSectionFaults instr_381 = [] := by decide +kernel
theorem instr_381_missing_sub : internalMissingSubFaults instr_381 = [] := by decide +kernel
theorem instr_381_omitted_sub : internalOmittedSubFaults instr_381 = [] := by decide +kernel
theorem instr_381_external : externalFaults statuteIndex statuteIndexTree instr_381 = [] := by decide +kernel
theorem instr_381_defrefs : defRefFaults instr_381 = [] := by decide +kernel
theorem instr_381_dup_secs : duplicateSectionKeys instr_381 = [] := by decide +kernel
theorem instr_381_dup_subs : duplicateSubPaths instr_381 = [] := by decide +kernel
theorem instr_381_body_gaps : bodySectionGaps instr_381 = [] := by decide +kernel

-- ACT-XXIII-2018: Islamabad Healthcare Regulation Act, 2018 (Act No_ XXIII of 2018)
def instr_382_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:accreditation", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:assessor", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:allied health professional", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:allopathic", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:alternative medicine system", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:chief executive officer", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:council", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:Council for Homeopathy", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:Council for Tibb", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:equipment", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:healthcare establishment", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:healthcare professional", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:healthcare services", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:in-charge of a healthcare establishment", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:inspection", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:inspection team", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:licence", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:licensee", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:Medical and Dental Council", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:medical negligence", .inForce⟩, ⟨"xxiv/a", .inForce⟩, ⟨"xxiv/b", .inForce⟩, ⟨"xxiv/c", .inForce⟩, ⟨"xxiv/d", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:Nursing Council", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:notified practices", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:patient data", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"def:quack", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"def:registration", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"def:Registration Board", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"def:standards", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/w", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/y", .inForce⟩, ⟨"1/z", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_382_sections_1 : List Section :=
  [⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, []⟩]
def instr_382_sections : List Section :=
  instr_382_sections_0 ++ (instr_382_sections_1)
def instr_382_defs : List String :=
  ["accreditation", "assessor", "allied health professional", "allopathic", "alternative medicine system", "Authority", "Board", "Chairperson", "chief executive officer", "council", "Council for Homeopathy", "Council for Tibb", "equipment", "Fund", "healthcare establishment", "healthcare professional", "healthcare services", "in-charge of a healthcare establishment", "inspection", "inspection team", "licence", "licensee", "Medical and Dental Council", "medical negligence", "Nursing Council", "notified practices", "patient data", "prescribed", "quack", "registration", "regulations", "rules", "Registration Board", "standards"]
def instr_382_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:2", "5", "", 4, 4, "body"⟩, ⟨"body:2", "37", "", 36, 7, "body"⟩, ⟨"body:2", "14", "", 13, 4, "body"⟩, ⟨"body:6", "6", "1/j", 5, 10, "body"⟩, ⟨"body:6", "6", "1/k", 5, 11, "body"⟩, ⟨"body:24", "23", "", 22, 0, "body"⟩, ⟨"body:29", "29", "1", 28, 0, "body"⟩, ⟨"body:41", "41", "2", 40, 1, "body"⟩, ⟨"body:47", "34", "", 33, 3, "body"⟩]
def instr_382_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-II-1965", 36), ("body:2", "ACT-II-1965", 36), ("body:2", "Pharmacy Council of Pakistan Act, 1967", 962), ("body:2", "Medical and Dental Council Ordinance, 1962", 962), ("body:2", "Pakistan Nursing Council Act, 1973", 962), ("body:4", "ACT-V-1908", 165), ("body:43", "ACT-XLV-1860", 399)]
def instr_382_defRefs : List (String × String × Nat) :=
  []
def instr_382 : Instr :=
  { code := "ACT-XXIII-2018",
    title := "Islamabad Healthcare Regulation Act, 2018 (Act No_ XXIII of 2018)",
    year := 2018,
    sections := instr_382_sections,
    defs := instr_382_defs,
    internalRefs := instr_382_internalRefs,
    externalRefs := instr_382_externalRefs,
    defRefs := instr_382_defRefs }
theorem instr_382_missing_sec : internalMissingSectionFaults instr_382 = [] := by decide +kernel
theorem instr_382_omitted_sec : internalOmittedSectionFaults instr_382 = [] := by decide +kernel
theorem instr_382_missing_sub : internalMissingSubFaults instr_382 = [] := by decide +kernel
theorem instr_382_omitted_sub : internalOmittedSubFaults instr_382 = [] := by decide +kernel
theorem instr_382_external : externalFaults statuteIndex statuteIndexTree instr_382 = [("body:2", "Pharmacy Council of Pakistan Act, 1967"), ("body:2", "Medical and Dental Council Ordinance, 1962"), ("body:2", "Pakistan Nursing Council Act, 1973")] := by decide +kernel
theorem instr_382_defrefs : defRefFaults instr_382 = [] := by decide +kernel
theorem instr_382_dup_secs : duplicateSectionKeys instr_382 = [] := by decide +kernel
def instr_382_dup_subs_expected_0 : List (String × String) := [("body:12", "2")]
theorem instr_382_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_382_sections_0, [], [], [], []⟩ = instr_382_dup_subs_expected_0 := by decide +kernel
def instr_382_dup_subs_expected_1 : List (String × String) := []
theorem instr_382_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_382_sections_1, [], [], [], []⟩ = instr_382_dup_subs_expected_1 := by decide +kernel
theorem instr_382_dup_subs : duplicateSubPaths instr_382 = instr_382_dup_subs_expected_0 ++ (instr_382_dup_subs_expected_1) := ((splitDupSub instr_382_sections_0 (instr_382_sections_1)).trans (appEq instr_382_dup_subs_0 instr_382_dup_subs_1))
theorem instr_382_body_gaps : bodySectionGaps instr_382 = [] := by decide +kernel

-- ACT-XVII-2010: Islamabad High Court Act, 2010
def instr_383_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:appointed date", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩]
def instr_383_defs : List String :=
  ["appointed date"]
def instr_383_internalRefs : List InternalRef :=
  [⟨"body:10", "10", "2", 9, 1, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩]
def instr_383_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:3", "the Constitution", 962), ("body:4", "the Constitution", 962), ("body:14", "ACT-V-1898", 164), ("body:15", "Province of West Pakistan (Dissolution) Order, 1970", 962), ("body:16", "High Courts (Establishment) Order, 1970", 962)]
def instr_383_defRefs : List (String × String × Nat) :=
  []
def instr_383 : Instr :=
  { code := "ACT-XVII-2010",
    title := "Islamabad High Court Act, 2010",
    year := 2010,
    sections := instr_383_sections,
    defs := instr_383_defs,
    internalRefs := instr_383_internalRefs,
    externalRefs := instr_383_externalRefs,
    defRefs := instr_383_defRefs }
theorem instr_383_missing_sec : internalMissingSectionFaults instr_383 = [] := by decide +kernel
theorem instr_383_omitted_sec : internalOmittedSectionFaults instr_383 = [] := by decide +kernel
theorem instr_383_missing_sub : internalMissingSubFaults instr_383 = [] := by decide +kernel
theorem instr_383_omitted_sub : internalOmittedSubFaults instr_383 = [] := by decide +kernel
theorem instr_383_external : externalFaults statuteIndex statuteIndexTree instr_383 = [("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:3", "the Constitution"), ("body:4", "the Constitution"), ("body:15", "Province of West Pakistan (Dissolution) Order, 1970"), ("body:16", "High Courts (Establishment) Order, 1970")] := by decide +kernel
theorem instr_383_defrefs : defRefFaults instr_383 = [] := by decide +kernel
theorem instr_383_dup_secs : duplicateSectionKeys instr_383 = [] := by decide +kernel
theorem instr_383_dup_subs : duplicateSubPaths instr_383 = [] := by decide +kernel
theorem instr_383_body_gaps : bodySectionGaps instr_383 = [] := by decide +kernel

-- ACT-XVI-2024: Islamabad Nature Conservation and Wildlife Management Act, 2024
def instr_384_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Animals", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authorised officer", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Beard Member", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Capture", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Exotic Species", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Habitat", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Hunting", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Humus", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:indigenous", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Invasive species", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:ICT", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:National Park", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Nature", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Plant", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:Protected Animals", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Protected Area", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Trophy", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:Wild Animal", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Wildlife", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/i/j", .inForce⟩, ⟨"1/i/k", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/j", .inForce⟩, ⟨"4/k", .inForce⟩, ⟨"4/l", .inForce⟩, ⟨"4/m", .inForce⟩, ⟨"4/n", .inForce⟩, ⟨"4/o", .inForce⟩, ⟨"4/p", .inForce⟩, ⟨"4/q", .inForce⟩, ⟨"4/r", .inForce⟩, ⟨"4/s", .inForce⟩, ⟨"4/t", .inForce⟩, ⟨"4/u", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_384_defs : List String :=
  ["Animals", "Authorised officer", "Board", "Beard Member", "Capture", "Court", "Exotic Species", "Fund", "Habitat", "Hunting", "Humus", "indigenous", "Invasive species", "ICT", "National Park", "Nature", "Plant", "Protected Animals", "Protected Area", "Trophy", "Wild Animal", "Wildlife"]
def instr_384_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 16, "body"⟩, ⟨"body:2", "3", "", 2, 16, "body"⟩, ⟨"body:2", "34", "", 33, 2, "body"⟩, ⟨"body:2", "11", "", 10, 0, "body"⟩, ⟨"body:2", "12", "", 11, 25, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:9", "9", "2", 8, 1, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:18", "18", "3", 17, 3, "body"⟩, ⟨"body:25", "16", "", 15, 6, "body"⟩, ⟨"body:25", "16", "", 15, 6, "body"⟩, ⟨"body:25", "16", "", 15, 6, "body"⟩, ⟨"body:25", "16", "", 15, 6, "body"⟩, ⟨"body:25", "17", "", 16, 9, "body"⟩, ⟨"body:25", "18", "", 17, 6, "body"⟩, ⟨"body:25", "19", "", 18, 3, "body"⟩, ⟨"body:25", "20", "", 19, 4, "body"⟩, ⟨"body:25", "21", "", 20, 0, "body"⟩, ⟨"body:26", "27", "", 26, 3, "body"⟩, ⟨"body:26", "26", "2/b", 25, 4, "body"⟩, ⟨"body:27", "27", "1", 26, 0, "body"⟩]
def instr_384_externalRefs : List (String × String × Nat) :=
  [("body:32", "ACT-V-1898", 164)]
def instr_384_defRefs : List (String × String × Nat) :=
  []
def instr_384 : Instr :=
  { code := "ACT-XVI-2024",
    title := "Islamabad Nature Conservation and Wildlife Management Act, 2024",
    year := 2024,
    sections := instr_384_sections,
    defs := instr_384_defs,
    internalRefs := instr_384_internalRefs,
    externalRefs := instr_384_externalRefs,
    defRefs := instr_384_defRefs }
theorem instr_384_missing_sec : internalMissingSectionFaults instr_384 = [] := by decide +kernel
theorem instr_384_omitted_sec : internalOmittedSectionFaults instr_384 = [] := by decide +kernel
theorem instr_384_missing_sub : internalMissingSubFaults instr_384 = [] := by decide +kernel
theorem instr_384_omitted_sub : internalOmittedSubFaults instr_384 = [] := by decide +kernel
theorem instr_384_external : externalFaults statuteIndex statuteIndexTree instr_384 = [] := by decide +kernel
theorem instr_384_defrefs : defRefFaults instr_384 = [] := by decide +kernel
theorem instr_384_dup_secs : duplicateSectionKeys instr_384 = [] := by decide +kernel
theorem instr_384_dup_subs : duplicateSubPaths instr_384 = [("body:6", "1")] := by decide +kernel
theorem instr_384_body_gaps : bodySectionGaps instr_384 = [] := by decide +kernel

-- ACT-I-2021: Islamabad Real Estate (Regulation and Development) Act, 2020.
def instr_385_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Appraisal or inquiry officer", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Advertisement", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:Agreement for sale", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:Appellate Tribunal", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:architect", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:building", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:carpet area", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"def:exclusive balcony or verandah area", .inForce⟩, ⟨"def:exclusive open terrace area", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:commencement certificate", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:common areas", .inForce⟩, ⟨"1/n/i", .inForce⟩, ⟨"1/n/ii", .inForce⟩, ⟨"1/n/iii", .inForce⟩, ⟨"1/n/iv", .inForce⟩, ⟨"1/n/v", .inForce⟩, ⟨"1/n/vi", .inForce⟩, ⟨"1/n/vii", .inForce⟩, ⟨"1/n/viii", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:company", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:corporation", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:development authority", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:completion certificate", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:day", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"def:Land owner", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:development works", .inForce⟩, ⟨"1/w", .inForce⟩, ⟨"def:engineer", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"def:estimated cost of real estate project", .inForce⟩, ⟨"1/y", .inForce⟩, ⟨"def:external development works", .inForce⟩, ⟨"1/z", .inForce⟩, ⟨"def:family", .inForce⟩, ⟨"1/za", .inForce⟩, ⟨"def:garage", .inForce⟩, ⟨"1/zb", .inForce⟩, ⟨"def:immovable property", .inForce⟩, ⟨"1/zc", .inForce⟩, ⟨"def:interest", .inForce⟩, ⟨"1/zc/i", .inForce⟩, ⟨"1/zc/ii", .inForce⟩, ⟨"1/zd", .inForce⟩, ⟨"1/ze", .inForce⟩, ⟨"def:local authority", .inForce⟩, ⟨"1/zf", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"1/zg", .inForce⟩, ⟨"def:Ministry", .inForce⟩, ⟨"1/zh", .inForce⟩, ⟨"def:notification", .inForce⟩, ⟨"1/zi", .inForce⟩, ⟨"def:occupancy certificate", .inForce⟩, ⟨"1/zj", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"1/zj/i", .inForce⟩, ⟨"1/zj/ii", .inForce⟩, ⟨"1/zj/iii", .inForce⟩, ⟨"1/zj/iv", .inForce⟩, ⟨"1/zj/v", .inForce⟩, ⟨"1/zj/vi", .inForce⟩, ⟨"1/zj/vii", .inForce⟩, ⟨"1/zj/viii", .inForce⟩, ⟨"1/zk", .inForce⟩, ⟨"def:planning area", .inForce⟩, ⟨"1/zl", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/zm", .inForce⟩, ⟨"def:project", .inForce⟩, ⟨"1/zn", .inForce⟩, ⟨"def:developer", .inForce⟩, ⟨"1/zn/i", .inForce⟩, ⟨"1/zn/ii", .inForce⟩, ⟨"1/zn/iii", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/zo", .inForce⟩, ⟨"def:prospectus", .inForce⟩, ⟨"1/zp", .inForce⟩, ⟨"def:real estate agent", .inForce⟩, ⟨"1/zq", .inForce⟩, ⟨"def:real estate project", .inForce⟩, ⟨"1/zr", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"1/zs", .inForce⟩, ⟨"def:rule", .inForce⟩, ⟨"1/zt", .inForce⟩, ⟨"def:sanctioned plan", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/m/i", .inForce⟩, ⟨"2/m/ii", .inForce⟩, ⟨"2/m/iii", .inForce⟩, ⟨"2/m/iv", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/m/v", .inForce⟩, ⟨"2/m/vi", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩]
def instr_385_sections_1 : List Section :=
  [⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_385_sections_2 : List Section :=
  [⟨"body", "64", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, []⟩,
   ⟨"body", "66", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, []⟩,
   ⟨"body", "72", .inForce, []⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, []⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, []⟩,
   ⟨"body", "77", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "79", .inForce, []⟩,
   ⟨"body", "80", .inForce, []⟩,
   ⟨"body", "81", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "82", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩,
   ⟨"body", "85", .inForce, []⟩,
   ⟨"body", "86", .inForce, []⟩,
   ⟨"body", "87", .inForce, []⟩,
   ⟨"body", "88", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_385_sections : List Section :=
  instr_385_sections_0 ++ (instr_385_sections_1 ++ (instr_385_sections_2))
def instr_385_defs : List String :=
  ["Authority", "Appraisal or inquiry officer", "Advertisement", "Agreement for sale", "Appellate Tribunal", "Government", "architect", "building", "carpet area", "exclusive balcony or verandah area", "exclusive open terrace area", "Chairperson", "commencement certificate", "common areas", "company", "corporation", "development authority", "completion certificate", "day", "Land owner", "development works", "engineer", "estimated cost of real estate project", "external development works", "family", "garage", "immovable property", "interest", "local authority", "Member", "Ministry", "notification", "occupancy certificate", "person", "planning area", "prescribed", "project", "developer", "prospectus", "real estate agent", "real estate project", "regulations", "rule", "sanctioned plan"]
def instr_385_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "5", "", 4, 6, "body"⟩, ⟨"body:7", "5", "", 4, 6, "body"⟩, ⟨"body:7", "5", "", 4, 6, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:9", "3", "", 2, 3, "body"⟩, ⟨"body:9", "9", "3", 8, 2, "body"⟩, ⟨"body:10", "9", "", 8, 12, "body"⟩, ⟨"body:11", "5", "2", 4, 4, "body"⟩, ⟨"body:11", "4", "2", 3, 1, "body"⟩, ⟨"body:11", "14", "3", 13, 6, "body"⟩, ⟨"body:11", "11", "1/a", 10, 1, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:25", "23", "1", 22, 0, "body"⟩, ⟨"body:25", "27", "", 26, 8, "body"⟩, ⟨"body:27", "27", "1", 26, 0, "body"⟩, ⟨"body:27", "27", "1", 26, 0, "body"⟩, ⟨"body:32", "32", "1", 31, 0, "body"⟩, ⟨"body:34", "34", "1", 33, 0, "body"⟩, ⟨"body:37", "37", "1", 36, 0, "body"⟩, ⟨"body:44", "4", "", 3, 24, "body"⟩, ⟨"body:48", "48", "1", 47, 0, "body"⟩, ⟨"body:55", "52", "", 51, 6, "body"⟩, ⟨"body:55", "53", "", 52, 3, "body"⟩, ⟨"body:55", "57", "", 56, 9, "body"⟩, ⟨"body:57", "57", "2", 56, 6, "body"⟩, ⟨"body:57", "57", "2", 56, 6, "body"⟩, ⟨"body:60", "60", "1", 59, 0, "body"⟩, ⟨"body:60", "60", "1", 59, 0, "body"⟩, ⟨"body:60", "60", "1", 59, 0, "body"⟩, ⟨"body:61", "61", "1", 60, 0, "body"⟩, ⟨"body:61", "61", "1", 60, 0, "body"⟩, ⟨"body:62", "61", "", 60, 17, "body"⟩, ⟨"body:68", "68", "1", 67, 0, "body"⟩, ⟨"body:75", "75", "1/a", 74, 1, "body"⟩, ⟨"body:75", "75", "1/b", 74, 2, "body"⟩, ⟨"body:75", "75", "3", 74, 7, "body"⟩, ⟨"body:78", "78", "1", 77, 0, "body"⟩, ⟨"body:81", "81", "1", 80, 0, "body"⟩, ⟨"body:81", "81", "3", 80, 9, "body"⟩, ⟨"body:81", "81", "1", 80, 0, "body"⟩, ⟨"body:81", "81", "3", 80, 9, "body"⟩, ⟨"body:81", "81", "1", 80, 0, "body"⟩, ⟨"body:81", "81", "2/a", 80, 6, "body"⟩, ⟨"body:81", "81", "1", 80, 0, "body"⟩, ⟨"body:83", "77", "1", 76, 0, "body"⟩, ⟨"body:83", "78", "1", 77, 0, "body"⟩, ⟨"body:83", "10", "e", 9, 6, "body"⟩, ⟨"body:84", "4", "1", 3, 0, "body"⟩, ⟨"body:84", "6", "", 5, 2, "body"⟩, ⟨"body:84", "11", "1/f", 10, 6, "body"⟩, ⟨"body:84", "11", "3/a", 10, 9, "body"⟩, ⟨"body:84", "11", "6", 10, 23, "body"⟩, ⟨"body:84", "30", "1", 29, 0, "body"⟩, ⟨"body:84", "32", "2", 31, 2, "body"⟩]
def instr_385_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XIX-2017", 374), ("body:2", "Pakistani Partnership Act, 1932", 962), ("body:2", "ACT-XIX-2017", 374), ("body:9", "Islamabad Real Estate Agents and Motor Vehicle Ordinance, 1984", 962), ("body:37", "ACT-V-1908", 165), ("body:38", "ACT-XLV-1860", 399), ("body:38", "ACT-XLV-1860", 399), ("body:38", "ACT-V-1898", 164), ("body:38", "ACT-V-1898", 164), ("body:48", "ACT-XIX-2017", 374), ("body:48", "ACT-XXI-1860", 494), ("body:48", "ACT-VII-1925", 220), ("body:49", "ACT-V-1898", 164), ("body:61", "ACT-V-1908", 165), ("body:61", "PO-X-1984", 961), ("body:61", "ACT-V-1908", 165), ("body:64", "ACT-V-1908", 165), ("body:64", "ACT-V-1908", 165), ("body:64", "ACT-XLV-1860", 399), ("body:64", "ACT-XLV-1860", 399), ("body:64", "ACT-V-1898", 164), ("body:64", "ACT-V-1898", 164), ("body:73", "ACT-V-1908", 165), ("body:85", "ACT-XLV-1860", 399)]
def instr_385_defRefs : List (String × String × Nat) :=
  []
def instr_385 : Instr :=
  { code := "ACT-I-2021",
    title := "Islamabad Real Estate (Regulation and Development) Act, 2020.",
    year := 2020,
    sections := instr_385_sections,
    defs := instr_385_defs,
    internalRefs := instr_385_internalRefs,
    externalRefs := instr_385_externalRefs,
    defRefs := instr_385_defRefs }
theorem instr_385_missing_sec : internalMissingSectionFaults instr_385 = [] := by decide +kernel
theorem instr_385_omitted_sec : internalOmittedSectionFaults instr_385 = [] := by decide +kernel
theorem instr_385_missing_sub : internalMissingSubFaults instr_385 = [] := by decide +kernel
theorem instr_385_omitted_sub : internalOmittedSubFaults instr_385 = [] := by decide +kernel
theorem instr_385_external : externalFaults statuteIndex statuteIndexTree instr_385 = [("body:2", "Pakistani Partnership Act, 1932"), ("body:9", "Islamabad Real Estate Agents and Motor Vehicle Ordinance, 1984")] := by decide +kernel
theorem instr_385_defrefs : defRefFaults instr_385 = [] := by decide +kernel
theorem instr_385_dup_secs : duplicateSectionKeys instr_385 = [] := by decide +kernel
def instr_385_dup_subs_expected_0 : List (String × String) := [("body:2", "1/a"), ("body:2", "1/b")]
theorem instr_385_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_385_sections_0, [], [], [], []⟩ = instr_385_dup_subs_expected_0 := by decide +kernel
def instr_385_dup_subs_expected_1 : List (String × String) := []
theorem instr_385_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_385_sections_1, [], [], [], []⟩ = instr_385_dup_subs_expected_1 := by decide +kernel
def instr_385_dup_subs_expected_2 : List (String × String) := []
theorem instr_385_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_385_sections_2, [], [], [], []⟩ = instr_385_dup_subs_expected_2 := by decide +kernel
theorem instr_385_dup_subs : duplicateSubPaths instr_385 = instr_385_dup_subs_expected_0 ++ (instr_385_dup_subs_expected_1 ++ (instr_385_dup_subs_expected_2)) := ((splitDupSub instr_385_sections_0 (instr_385_sections_1 ++ (instr_385_sections_2))).trans (appEq instr_385_dup_subs_0 ((splitDupSub instr_385_sections_1 (instr_385_sections_2)).trans (appEq instr_385_dup_subs_1 instr_385_dup_subs_2))))
theorem instr_385_body_gaps : bodySectionGaps instr_385 = [] := by decide +kernel

-- ORD-XIII-1984: Islamabad Real Estate Agents and Motor Vehicles Dealers (Regulation of Business) Ordinance, 1984
def instr_386_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:motor vehicle", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:motor vehicles dealer", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:real estate", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:real estate agent", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:registering authority", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_386_defs : List String :=
  ["motor vehicle", "motor vehicles dealer", "prescribed", "real estate", "real estate agent", "registering authority", "rules"]
def instr_386_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "2", 2, 2, "body"⟩, ⟨"body:5", "4", "", 3, 4, "body"⟩, ⟨"body:6", "5", "", 4, 2, "body"⟩, ⟨"body:6", "4", "", 3, 4, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩]
def instr_386_externalRefs : List (String × String × Nat) :=
  []
def instr_386_defRefs : List (String × String × Nat) :=
  []
def instr_386 : Instr :=
  { code := "ORD-XIII-1984",
    title := "Islamabad Real Estate Agents and Motor Vehicles Dealers (Regulation of Business) Ordinance, 1984",
    year := 1984,
    sections := instr_386_sections,
    defs := instr_386_defs,
    internalRefs := instr_386_internalRefs,
    externalRefs := instr_386_externalRefs,
    defRefs := instr_386_defRefs }
theorem instr_386_missing_sec : internalMissingSectionFaults instr_386 = [] := by decide +kernel
theorem instr_386_omitted_sec : internalOmittedSectionFaults instr_386 = [] := by decide +kernel
theorem instr_386_missing_sub : internalMissingSubFaults instr_386 = [] := by decide +kernel
theorem instr_386_omitted_sub : internalOmittedSubFaults instr_386 = [] := by decide +kernel
theorem instr_386_external : externalFaults statuteIndex statuteIndexTree instr_386 = [] := by decide +kernel
theorem instr_386_defrefs : defRefFaults instr_386 = [] := by decide +kernel
theorem instr_386_dup_secs : duplicateSectionKeys instr_386 = [] := by decide +kernel
theorem instr_386_dup_subs : duplicateSubPaths instr_386 = [] := by decide +kernel
theorem instr_386_body_gaps : bodySectionGaps instr_386 = [] := by decide +kernel

-- ORD-IV-2001: Islamabad Rent Restriction Ordinance, 2001
def instr_387_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:building", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:commercial building", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Controller", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:fair rent", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:family", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:landlord", .inForce⟩, ⟨"ga", .inForce⟩, ⟨"def:Mediation Council", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:rented land", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:residential building", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:tenant", .inForce⟩, ⟨"j/i", .inForce⟩, ⟨"j/ii", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Urban area", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16A", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/ii/a", .inForce⟩, ⟨"2/ii/b", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_387_defs : List String :=
  ["Authority", "building", "commercial building", "Controller", "fair rent", "family", "landlord", "Mediation Council", "rented land", "residential building", "tenant", "Urban area"]
def instr_387_internalRefs : List InternalRef :=
  [⟨"body:2", "16A", "", 16, 12, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩, ⟨"body:6", "17", "", 17, 24, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:17", "17", "2", 17, 1, "body"⟩, ⟨"body:17", "17", "4/a", 17, 15, "body"⟩, ⟨"body:17", "17", "4/b", 17, 17, "body"⟩, ⟨"body:17", "17", "4", 17, 14, "body"⟩, ⟨"body:17", "17", "5", 17, 18, "body"⟩, ⟨"body:17", "17", "2/v", 17, 8, "body"⟩, ⟨"body:18", "18", "1", 18, 0, "body"⟩, ⟨"body:18", "18", "1", 18, 0, "body"⟩, ⟨"body:18", "18", "1", 18, 0, "body"⟩, ⟨"body:18", "18", "1", 18, 0, "body"⟩, ⟨"body:18", "18", "2", 18, 5, "body"⟩, ⟨"body:18", "18", "1/b", 18, 2, "body"⟩, ⟨"body:18", "18", "2", 18, 5, "body"⟩, ⟨"body:18", "18", "1", 18, 0, "body"⟩, ⟨"body:18", "18", "5", 18, 9, "body"⟩, ⟨"body:18", "18", "1", 18, 0, "body"⟩, ⟨"body:18", "18", "2", 18, 5, "body"⟩, ⟨"body:18", "18", "6", 18, 10, "body"⟩, ⟨"body:18", "18", "1", 18, 0, "body"⟩, ⟨"body:18", "18", "2", 18, 5, "body"⟩, ⟨"body:19", "17", "2/i", 17, 2, "body"⟩, ⟨"body:20", "17", "2", 17, 1, "body"⟩, ⟨"body:20", "17", "4", 17, 14, "body"⟩, ⟨"body:23", "14", "", 13, 3, "body"⟩, ⟨"body:23", "17", "", 17, 24, "body"⟩, ⟨"body:23", "18", "", 18, 14, "body"⟩, ⟨"body:23", "21", "", 21, 8, "body"⟩, ⟨"body:24", "9", "", 8, 3, "body"⟩, ⟨"body:24", "14", "", 13, 3, "body"⟩, ⟨"body:24", "15", "", 14, 7, "body"⟩, ⟨"body:24", "17", "", 17, 24, "body"⟩, ⟨"body:24", "18", "", 18, 14, "body"⟩]
def instr_387_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XXIII-1960", 874), ("body:23", "ACT-V-1908", 165), ("body:24", "ACT-V-1908", 165), ("body:25", "ACT-XLV-1860", 399), ("body:25", "ACT-XLV-1860", 399), ("body:25", "ACT-V-1898", 164), ("body:25", "ACT-V-1898", 164), ("body:32", "West Pakistan Urban Rent Restriction Ordinance, 1959", 962)]
def instr_387_defRefs : List (String × String × Nat) :=
  []
def instr_387 : Instr :=
  { code := "ORD-IV-2001",
    title := "Islamabad Rent Restriction Ordinance, 2001",
    year := 2001,
    sections := instr_387_sections,
    defs := instr_387_defs,
    internalRefs := instr_387_internalRefs,
    externalRefs := instr_387_externalRefs,
    defRefs := instr_387_defRefs }
theorem instr_387_missing_sec : internalMissingSectionFaults instr_387 = [] := by decide +kernel
theorem instr_387_omitted_sec : internalOmittedSectionFaults instr_387 = [] := by decide +kernel
theorem instr_387_missing_sub : internalMissingSubFaults instr_387 = [] := by decide +kernel
theorem instr_387_omitted_sub : internalOmittedSubFaults instr_387 = [] := by decide +kernel
theorem instr_387_external : externalFaults statuteIndex statuteIndexTree instr_387 = [("body:32", "West Pakistan Urban Rent Restriction Ordinance, 1959")] := by decide +kernel
theorem instr_387_defrefs : defRefFaults instr_387 = [] := by decide +kernel
theorem instr_387_dup_secs : duplicateSectionKeys instr_387 = [] := by decide +kernel
theorem instr_387_dup_subs : duplicateSubPaths instr_387 = [("body:17", "2/i"), ("body:17", "2/ii")] := by decide +kernel
theorem instr_387_body_gaps : bodySectionGaps instr_387 = [] := by decide +kernel

-- ACT-V-2016: Islamabad Subordinate Judiciary Service Tribunal Act, 2016
def instr_388_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Member of subordinate judiciary", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Tribunal", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩]
def instr_388_defs : List String :=
  ["Chairman", "Government", "Member", "Member of subordinate judiciary", "Tribunal"]
def instr_388_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "3", 2, 2, "body"⟩, ⟨"body:4", "3", "", 2, 4, "body"⟩]
def instr_388_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-LXXI-1973", 151), ("body:6", "ACT-V-1908", 165), ("body:8", "ACT-IX-1908", 106), ("body:8", "ACT-IX-1908", 106), ("body:9", "ACT-LXX-1973", 150)]
def instr_388_defRefs : List (String × String × Nat) :=
  []
def instr_388 : Instr :=
  { code := "ACT-V-2016",
    title := "Islamabad Subordinate Judiciary Service Tribunal Act, 2016",
    year := 2016,
    sections := instr_388_sections,
    defs := instr_388_defs,
    internalRefs := instr_388_internalRefs,
    externalRefs := instr_388_externalRefs,
    defRefs := instr_388_defRefs }
theorem instr_388_missing_sec : internalMissingSectionFaults instr_388 = [] := by decide +kernel
theorem instr_388_omitted_sec : internalOmittedSectionFaults instr_388 = [] := by decide +kernel
theorem instr_388_missing_sub : internalMissingSubFaults instr_388 = [] := by decide +kernel
theorem instr_388_omitted_sub : internalOmittedSubFaults instr_388 = [] := by decide +kernel
theorem instr_388_external : externalFaults statuteIndex statuteIndexTree instr_388 = [] := by decide +kernel
theorem instr_388_defrefs : defRefFaults instr_388 = [] := by decide +kernel
theorem instr_388_dup_secs : duplicateSectionKeys instr_388 = [] := by decide +kernel
theorem instr_388_dup_subs : duplicateSubPaths instr_388 = [] := by decide +kernel
theorem instr_388_body_gaps : bodySectionGaps instr_388 = [] := by decide +kernel

-- ORD-LXXIII-2002: Islamabad Transfusion of Safe Blood Ordinance, 2002
def instr_389_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:blood bank", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:incharge", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:safe blood", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Schedule", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩]
def instr_389_defs : List String :=
  ["Authority", "blood bank", "incharge", "prescribed", "safe blood", "Schedule"]
def instr_389_internalRefs : List InternalRef :=
  [⟨"body:2", "5", "", 4, 0, "body"⟩, ⟨"body:3", "2", "e", 1, 8, "body"⟩]
def instr_389_externalRefs : List (String × String × Nat) :=
  [("body:6", "Medical and Dental Council Ordinance, 1962", 962), ("body:12", "ACT-V-1898", 164)]
def instr_389_defRefs : List (String × String × Nat) :=
  []
def instr_389 : Instr :=
  { code := "ORD-LXXIII-2002",
    title := "Islamabad Transfusion of Safe Blood Ordinance, 2002",
    year := 2002,
    sections := instr_389_sections,
    defs := instr_389_defs,
    internalRefs := instr_389_internalRefs,
    externalRefs := instr_389_externalRefs,
    defRefs := instr_389_defRefs }
theorem instr_389_missing_sec : internalMissingSectionFaults instr_389 = [] := by decide +kernel
theorem instr_389_omitted_sec : internalOmittedSectionFaults instr_389 = [] := by decide +kernel
theorem instr_389_missing_sub : internalMissingSubFaults instr_389 = [] := by decide +kernel
theorem instr_389_omitted_sub : internalOmittedSubFaults instr_389 = [] := by decide +kernel
theorem instr_389_external : externalFaults statuteIndex statuteIndexTree instr_389 = [("body:6", "Medical and Dental Council Ordinance, 1962")] := by decide +kernel
theorem instr_389_defrefs : defRefFaults instr_389 = [] := by decide +kernel
theorem instr_389_dup_secs : duplicateSectionKeys instr_389 = [] := by decide +kernel
theorem instr_389_dup_subs : duplicateSubPaths instr_389 = [] := by decide +kernel
theorem instr_389_body_gaps : bodySectionGaps instr_389 = [] := by decide +kernel

-- ACT-I-2024: Islamabad University of Health Sciences and Emerging Technologies, Islamabad Act, 2024
def instr_390_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Company", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Constituent Unit", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:IUHT", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Patron", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:Pro Vice Chancellor", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:Teacher", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:Vice Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/w", .inForce⟩, ⟨"1/x", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"7/e", .inForce⟩, ⟨"7/f", .inForce⟩, ⟨"7/g", .inForce⟩, ⟨"7/h", .inForce⟩, ⟨"7/i", .inForce⟩, ⟨"7/j", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/i", .inForce⟩, ⟨"9/ii", .inForce⟩, ⟨"9/iii", .inForce⟩, ⟨"9/iv", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"3/vi", .inForce⟩, ⟨"3/vii", .inForce⟩, ⟨"3/viii", .inForce⟩, ⟨"3/viii/a", .inForce⟩, ⟨"3/viii/b", .inForce⟩, ⟨"3/viii/c", .inForce⟩, ⟨"3/viii/d", .inForce⟩, ⟨"3/viii/e", .inForce⟩, ⟨"3/viii/f", .inForce⟩, ⟨"3/viii/g", .inForce⟩, ⟨"3/viii/h", .inForce⟩, ⟨"3/viii/i", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def instr_390_sections_1 : List Section :=
  [⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"3/vi", .inForce⟩, ⟨"3/vii", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"i", .inForce⟩, ⟨"i/a", .inForce⟩, ⟨"i/b", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"ii/a", .inForce⟩, ⟨"ii/b", .inForce⟩, ⟨"ii/c", .inForce⟩, ⟨"ii/d", .inForce⟩, ⟨"ii/e", .inForce⟩, ⟨"ii/f", .inForce⟩, ⟨"ii/g", .inForce⟩, ⟨"ii/h", .inForce⟩, ⟨"ii/i", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/o/i", .inForce⟩, ⟨"2/o/ii", .inForce⟩, ⟨"2/o/iii", .inForce⟩, ⟨"2/o/iv", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩]⟩]
def instr_390_sections_2 : List Section :=
  [⟨"sch1", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/ii", .inForce⟩, ⟨"5/iii", .inForce⟩, ⟨"5/iv", .inForce⟩]⟩,
   ⟨"sch1", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"sch1", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩]
def instr_390_sections : List Section :=
  instr_390_sections_0 ++ (instr_390_sections_1 ++ (instr_390_sections_2))
def instr_390_defs : List String :=
  ["Academic Council", "Authority", "Board", "Chancellor", "Chairperson", "Commission", "Company", "Constituent Unit", "Dean", "Department", "Director", "Faculty", "Government", "IUHT", "Patron", "Prescribed", "Principal", "Pro Vice Chancellor", "Search Committee", "Rules", "Teacher", "University", "Vice Chancellor"]
def instr_390_internalRefs : List InternalRef :=
  [⟨"body:2", "24", "", 23, 13, "body"⟩, ⟨"body:25", "25", "1", 24, 0, "body"⟩]
def instr_390_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717)]
def instr_390_defRefs : List (String × String × Nat) :=
  []
def instr_390 : Instr :=
  { code := "ACT-I-2024",
    title := "Islamabad University of Health Sciences and Emerging Technologies, Islamabad Act, 2024",
    year := 2024,
    sections := instr_390_sections,
    defs := instr_390_defs,
    internalRefs := instr_390_internalRefs,
    externalRefs := instr_390_externalRefs,
    defRefs := instr_390_defRefs }
theorem instr_390_missing_sec : internalMissingSectionFaults instr_390 = [] := by decide +kernel
theorem instr_390_omitted_sec : internalOmittedSectionFaults instr_390 = [] := by decide +kernel
theorem instr_390_missing_sub : internalMissingSubFaults instr_390 = [] := by decide +kernel
theorem instr_390_omitted_sub : internalOmittedSubFaults instr_390 = [] := by decide +kernel
theorem instr_390_external : externalFaults statuteIndex statuteIndexTree instr_390 = [] := by decide +kernel
theorem instr_390_defrefs : defRefFaults instr_390 = [] := by decide +kernel
theorem instr_390_dup_secs : duplicateSectionKeys instr_390 = [] := by decide +kernel
def instr_390_dup_subs_expected_0 : List (String × String) := []
theorem instr_390_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_390_sections_0, [], [], [], []⟩ = instr_390_dup_subs_expected_0 := by decide +kernel
def instr_390_dup_subs_expected_1 : List (String × String) := []
theorem instr_390_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_390_sections_1, [], [], [], []⟩ = instr_390_dup_subs_expected_1 := by decide +kernel
def instr_390_dup_subs_expected_2 : List (String × String) := []
theorem instr_390_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_390_sections_2, [], [], [], []⟩ = instr_390_dup_subs_expected_2 := by decide +kernel
theorem instr_390_dup_subs : duplicateSubPaths instr_390 = instr_390_dup_subs_expected_0 ++ (instr_390_dup_subs_expected_1 ++ (instr_390_dup_subs_expected_2)) := ((splitDupSub instr_390_sections_0 (instr_390_sections_1 ++ (instr_390_sections_2))).trans (appEq instr_390_dup_subs_0 ((splitDupSub instr_390_sections_1 (instr_390_sections_2)).trans (appEq instr_390_dup_subs_1 instr_390_dup_subs_2))))
theorem instr_390_body_gaps : bodySectionGaps instr_390 = [] := by decide +kernel

-- ORD-CII-2002: Islambad Capital Territory Local Government Elections Ordinance, 2002
def instr_391_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"e", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩]
def instr_391_defs : List String :=
  []
def instr_391_internalRefs : List InternalRef :=
  []
def instr_391_externalRefs : List (String × String × Nat) :=
  [("body:2", "Islamabad Capital Territory Local Government Elections Ordinance, 2002", 962)]
def instr_391_defRefs : List (String × String × Nat) :=
  []
def instr_391 : Instr :=
  { code := "ORD-CII-2002",
    title := "Islambad Capital Territory Local Government Elections Ordinance, 2002",
    year := 2002,
    sections := instr_391_sections,
    defs := instr_391_defs,
    internalRefs := instr_391_internalRefs,
    externalRefs := instr_391_externalRefs,
    defRefs := instr_391_defRefs }
theorem instr_391_missing_sec : internalMissingSectionFaults instr_391 = [] := by decide +kernel
theorem instr_391_omitted_sec : internalOmittedSectionFaults instr_391 = [] := by decide +kernel
theorem instr_391_missing_sub : internalMissingSubFaults instr_391 = [] := by decide +kernel
theorem instr_391_omitted_sub : internalOmittedSubFaults instr_391 = [] := by decide +kernel
theorem instr_391_external : externalFaults statuteIndex statuteIndexTree instr_391 = [("body:2", "Islamabad Capital Territory Local Government Elections Ordinance, 2002")] := by decide +kernel
theorem instr_391_defrefs : defRefFaults instr_391 = [] := by decide +kernel
theorem instr_391_dup_secs : duplicateSectionKeys instr_391 = [] := by decide +kernel
theorem instr_391_dup_subs : duplicateSubPaths instr_391 = [] := by decide +kernel
theorem instr_391_body_gaps : bodySectionGaps instr_391 = [] := by decide +kernel

-- ORD-VI-1978: Islamic Development Bank Ordinance, 1978
def instr_392_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Agreement", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Article", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Bank", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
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
def instr_392_defs : List String :=
  ["Agreement", "Article", "Bank"]
def instr_392_internalRefs : List InternalRef :=
  []
def instr_392_externalRefs : List (String × String × Nat) :=
  []
def instr_392_defRefs : List (String × String × Nat) :=
  []
def instr_392 : Instr :=
  { code := "ORD-VI-1978",
    title := "Islamic Development Bank Ordinance, 1978",
    year := 1978,
    sections := instr_392_sections,
    defs := instr_392_defs,
    internalRefs := instr_392_internalRefs,
    externalRefs := instr_392_externalRefs,
    defRefs := instr_392_defRefs }
theorem instr_392_missing_sec : internalMissingSectionFaults instr_392 = [] := by decide +kernel
theorem instr_392_omitted_sec : internalOmittedSectionFaults instr_392 = [] := by decide +kernel
theorem instr_392_missing_sub : internalMissingSubFaults instr_392 = [] := by decide +kernel
theorem instr_392_omitted_sub : internalOmittedSubFaults instr_392 = [] := by decide +kernel
theorem instr_392_external : externalFaults statuteIndex statuteIndexTree instr_392 = [] := by decide +kernel
theorem instr_392_defrefs : defRefFaults instr_392 = [] := by decide +kernel
theorem instr_392_dup_secs : duplicateSectionKeys instr_392 = ["sch1:1", "sch1:2", "sch1:3"] := by decide +kernel
theorem instr_392_dup_subs : duplicateSubPaths instr_392 = [] := by decide +kernel
theorem instr_392_body_gaps : bodySectionGaps instr_392 = [] := by decide +kernel

-- ORD-III-1961: Jammu and Kashmir (Administration of property) Ordinance, 1961
def instr_393_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/aa", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "3A", .inForce, []⟩,
   ⟨"body", "3B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "3C", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5A", .inForce, []⟩,
   ⟨"body", "5B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5C", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/aa", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩]
def instr_393_defs : List String :=
  []
def instr_393_internalRefs : List InternalRef :=
  [⟨"body:3", "2", "", 1, 0, "body"⟩, ⟨"body:3", "6", "", 11, 11, "body"⟩, ⟨"body:3", "3", "2", 2, 2, "body"⟩, ⟨"body:3A", "3", "3", 2, 3, "body"⟩, ⟨"body:3B", "3A", "", 3, 0, "body"⟩, ⟨"body:3B", "3B", "1", 4, 0, "body"⟩, ⟨"body:3B", "3B", "1", 4, 0, "body"⟩, ⟨"body:3C", "3B", "", 4, 6, "body"⟩, ⟨"body:4", "3", "", 2, 8, "body"⟩, ⟨"body:4", "6", "", 11, 11, "body"⟩, ⟨"body:4", "4", "1", 6, 0, "body"⟩, ⟨"body:5", "6", "", 11, 11, "body"⟩, ⟨"body:5", "5", "1", 7, 0, "body"⟩, ⟨"body:5B", "2", "", 1, 0, "body"⟩, ⟨"body:6", "3", "1A", 2, 1, "body"⟩, ⟨"body:6", "4", "1", 6, 0, "body"⟩, ⟨"body:6", "6", "1", 11, 0, "body"⟩, ⟨"body:6", "6", "2/e", 11, 7, "body"⟩, ⟨"body:7", "4", "1", 6, 0, "body"⟩]
def instr_393_externalRefs : List (String × String × Nat) :=
  [("body:3B", "ACT-V-1908", 165), ("body:5A", "ACT-XLV-1860", 399)]
def instr_393_defRefs : List (String × String × Nat) :=
  []
def instr_393 : Instr :=
  { code := "ORD-III-1961",
    title := "Jammu and Kashmir (Administration of property) Ordinance, 1961",
    year := 1961,
    sections := instr_393_sections,
    defs := instr_393_defs,
    internalRefs := instr_393_internalRefs,
    externalRefs := instr_393_externalRefs,
    defRefs := instr_393_defRefs }
theorem instr_393_missing_sec : internalMissingSectionFaults instr_393 = [] := by decide +kernel
theorem instr_393_omitted_sec : internalOmittedSectionFaults instr_393 = [] := by decide +kernel
theorem instr_393_missing_sub : internalMissingSubFaults instr_393 = [] := by decide +kernel
theorem instr_393_omitted_sub : internalOmittedSubFaults instr_393 = [] := by decide +kernel
theorem instr_393_external : externalFaults statuteIndex statuteIndexTree instr_393 = [] := by decide +kernel
theorem instr_393_defrefs : defRefFaults instr_393 = [] := by decide +kernel
theorem instr_393_dup_secs : duplicateSectionKeys instr_393 = [] := by decide +kernel
theorem instr_393_dup_subs : duplicateSubPaths instr_393 = [] := by decide +kernel
theorem instr_393_body_gaps : bodySectionGaps instr_393 = [] := by decide +kernel

-- ACT-XVIII-1850: Judicial Officers´ Protection Act, 1850
def instr_394_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_394_defs : List String :=
  []
def instr_394_internalRefs : List InternalRef :=
  []
def instr_394_externalRefs : List (String × String × Nat) :=
  []
def instr_394_defRefs : List (String × String × Nat) :=
  []
def instr_394 : Instr :=
  { code := "ACT-XVIII-1850",
    title := "Judicial Officers´ Protection Act, 1850",
    year := 1850,
    sections := instr_394_sections,
    defs := instr_394_defs,
    internalRefs := instr_394_internalRefs,
    externalRefs := instr_394_externalRefs,
    defRefs := instr_394_defRefs }
theorem instr_394_missing_sec : internalMissingSectionFaults instr_394 = [] := by decide +kernel
theorem instr_394_omitted_sec : internalOmittedSectionFaults instr_394 = [] := by decide +kernel
theorem instr_394_missing_sub : internalMissingSubFaults instr_394 = [] := by decide +kernel
theorem instr_394_omitted_sub : internalOmittedSubFaults instr_394 = [] := by decide +kernel
theorem instr_394_external : externalFaults statuteIndex statuteIndexTree instr_394 = [] := by decide +kernel
theorem instr_394_defrefs : defRefFaults instr_394 = [] := by decide +kernel
theorem instr_394_dup_secs : duplicateSectionKeys instr_394 = [] := by decide +kernel
theorem instr_394_dup_subs : duplicateSubPaths instr_394 = [] := by decide +kernel
theorem instr_394_body_gaps : bodySectionGaps instr_394 = [] := by decide +kernel

-- ORD-XXXI-1983: Jute (Repeal) Ordinance, 1983
def instr_395_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩]
def instr_395_defs : List String :=
  []
def instr_395_internalRefs : List InternalRef :=
  []
def instr_395_externalRefs : List (String × String × Nat) :=
  [("body:2", "Jute Ordinance, 1962", 962)]
def instr_395_defRefs : List (String × String × Nat) :=
  []
def instr_395 : Instr :=
  { code := "ORD-XXXI-1983",
    title := "Jute (Repeal) Ordinance, 1983",
    year := 1983,
    sections := instr_395_sections,
    defs := instr_395_defs,
    internalRefs := instr_395_internalRefs,
    externalRefs := instr_395_externalRefs,
    defRefs := instr_395_defRefs }
theorem instr_395_missing_sec : internalMissingSectionFaults instr_395 = [] := by decide +kernel
theorem instr_395_omitted_sec : internalOmittedSectionFaults instr_395 = [] := by decide +kernel
theorem instr_395_missing_sub : internalMissingSubFaults instr_395 = [] := by decide +kernel
theorem instr_395_omitted_sub : internalOmittedSubFaults instr_395 = [] := by decide +kernel
theorem instr_395_external : externalFaults statuteIndex statuteIndexTree instr_395 = [("body:2", "Jute Ordinance, 1962")] := by decide +kernel
theorem instr_395_defrefs : defRefFaults instr_395 = [] := by decide +kernel
theorem instr_395_dup_secs : duplicateSectionKeys instr_395 = [] := by decide +kernel
theorem instr_395_dup_subs : duplicateSubPaths instr_395 = [] := by decide +kernel
theorem instr_395_body_gaps : bodySectionGaps instr_395 = [] := by decide +kernel

-- ACT-XXII-2018: Juvenile Justice System Act, 2018
def instr_396_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:best interest of the child", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:child", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:diversion", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:heinous offence", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:juvenile", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Juvenile Court", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Juvenile Justice Committee", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Juvenile Rehabilitation Centre", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Juvenile offender", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:major offence", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:medical officer", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:minor offence", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:observation home", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:probation officer", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:suitable person", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩]
def instr_396_defs : List String :=
  ["best interest of the child", "child", "Code", "diversion", "Government", "heinous offence", "juvenile", "Juvenile Court", "Juvenile Justice Committee", "Juvenile Rehabilitation Centre", "Juvenile offender", "major offence", "medical officer", "minor offence", "observation home", "prescribed", "probation officer", "suitable person"]
def instr_396_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 10, "body"⟩, ⟨"body:2", "10", "", 9, 12, "body"⟩, ⟨"body:4", "4", "4", 3, 3, "body"⟩, ⟨"body:4", "4", "5", 3, 4, "body"⟩, ⟨"body:4", "4", "8", 3, 7, "body"⟩, ⟨"body:5", "9", "", 8, 16, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:9", "9", "6", 8, 13, "body"⟩, ⟨"body:12", "12", "2", 11, 1, "body"⟩, ⟨"body:12", "12", "3", 11, 2, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:14", "14", "3", 13, 8, "body"⟩, ⟨"body:15", "14", "", 13, 9, "body"⟩, ⟨"body:21", "20", "", 19, 3, "body"⟩]
def instr_396_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ORD-XLV-1960", 825), ("body:25", "Juvenile Justice System Ordinance, 2000", 962)]
def instr_396_defRefs : List (String × String × Nat) :=
  []
def instr_396 : Instr :=
  { code := "ACT-XXII-2018",
    title := "Juvenile Justice System Act, 2018",
    year := 2018,
    sections := instr_396_sections,
    defs := instr_396_defs,
    internalRefs := instr_396_internalRefs,
    externalRefs := instr_396_externalRefs,
    defRefs := instr_396_defRefs }
theorem instr_396_missing_sec : internalMissingSectionFaults instr_396 = [] := by decide +kernel
theorem instr_396_omitted_sec : internalOmittedSectionFaults instr_396 = [] := by decide +kernel
theorem instr_396_missing_sub : internalMissingSubFaults instr_396 = [] := by decide +kernel
theorem instr_396_omitted_sub : internalOmittedSubFaults instr_396 = [] := by decide +kernel
theorem instr_396_external : externalFaults statuteIndex statuteIndexTree instr_396 = [("body:25", "Juvenile Justice System Ordinance, 2000")] := by decide +kernel
theorem instr_396_defrefs : defRefFaults instr_396 = [] := by decide +kernel
theorem instr_396_dup_secs : duplicateSectionKeys instr_396 = [] := by decide +kernel
theorem instr_396_dup_subs : duplicateSubPaths instr_396 = [] := by decide +kernel
theorem instr_396_body_gaps : bodySectionGaps instr_396 = [] := by decide +kernel

-- ACT-XXVII-2023: Kalam Bibi International Women Institute Bannu Act, 2023
def instr_397_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:affiliated college", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Controller of Examinations", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:constituent institution", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:department", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:Institute teacher", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:Pro-Chancellor", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:registered Graduate", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:Representation Committees", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:Secretariat", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:Senate", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:teachers", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"def:Treasurer", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"xxxii", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/j", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/i/ii", .inForce⟩, ⟨"3/i/iii", .inForce⟩, ⟨"3/i/iv", .inForce⟩, ⟨"3/i/v", .inForce⟩, ⟨"3/i/vi", .inForce⟩, ⟨"3/i/vii", .inForce⟩, ⟨"3/i/viii", .inForce⟩, ⟨"3/i/ix", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def instr_397_sections_1 : List Section :=
  [⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"1/b/viii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/n/i", .inForce⟩, ⟨"2/n/ii", .inForce⟩, ⟨"2/n/iii", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_397_sections : List Section :=
  instr_397_sections_0 ++ (instr_397_sections_1)
def instr_397_defs : List String :=
  ["Academic Council", "affiliated college", "Authority", "Chairman", "Chairperson", "Chancellor", "Commission", "Controller of Examinations", "constituent institution", "Dean", "department", "Director", "Faculty", "Government", "Institute", "Institute teacher", "prescribed", "Pro-Chancellor", "registered Graduate", "Registrar", "Representation Committees", "Review Panel", "Search Committee", "Secretariat", "Senate", "Rules", "Syndicate", "teachers", "Treasurer", "Vice-Chancellor"]
def instr_397_internalRefs : List InternalRef :=
  [⟨"body:2", "20", "", 19, 15, "body"⟩, ⟨"body:2", "28", "", 27, 13, "body"⟩, ⟨"body:2", "13", "", 12, 10, "body"⟩, ⟨"body:2", "12", "", 11, 18, "body"⟩, ⟨"body:4", "20", "", 19, 15, "body"⟩, ⟨"body:10", "28", "1", 27, 0, "body"⟩, ⟨"body:10", "18", "", 17, 22, "body"⟩, ⟨"body:13", "13", "2", 12, 1, "body"⟩, ⟨"body:21", "28", "", 27, 13, "body"⟩, ⟨"body:21", "21", "1/h", 20, 9, "body"⟩, ⟨"body:21", "21", "1/i", 20, 10, "body"⟩, ⟨"body:21", "21", "1/j", 20, 11, "body"⟩, ⟨"body:21", "21", "1/k", 20, 12, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:21", "21", "1/h", 20, 9, "body"⟩, ⟨"body:21", "21", "1/i", 20, 10, "body"⟩, ⟨"body:21", "21", "1/i", 20, 10, "body"⟩, ⟨"body:21", "21", "1/e", 20, 5, "body"⟩, ⟨"body:21", "21", "1/f", 20, 6, "body"⟩, ⟨"body:24", "28", "", 27, 13, "body"⟩, ⟨"body:24", "24", "1/c", 23, 3, "body"⟩, ⟨"body:26", "28", "", 27, 13, "body"⟩, ⟨"body:28", "21", "", 20, 25, "body"⟩, ⟨"body:28", "24", "", 23, 16, "body"⟩, ⟨"body:28", "26", "", 25, 15, "body"⟩, ⟨"body:30", "30", "1", 29, 0, "body"⟩, ⟨"body:31", "8", "1", 7, 0, "body"⟩, ⟨"body:31", "31", "1", 30, 0, "body"⟩, ⟨"body:33", "33", "2", 32, 1, "body"⟩, ⟨"body:44", "26", "", 25, 15, "body"⟩]
def instr_397_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:3", "ORD-LIII-2002", 717), ("body:25", "ACT-II-1882", 23), ("body:38", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:39", "ACT-XIX-1925", 359)]
def instr_397_defRefs : List (String × String × Nat) :=
  []
def instr_397 : Instr :=
  { code := "ACT-XXVII-2023",
    title := "Kalam Bibi International Women Institute Bannu Act, 2023",
    year := 2023,
    sections := instr_397_sections,
    defs := instr_397_defs,
    internalRefs := instr_397_internalRefs,
    externalRefs := instr_397_externalRefs,
    defRefs := instr_397_defRefs }
theorem instr_397_missing_sec : internalMissingSectionFaults instr_397 = [] := by decide +kernel
theorem instr_397_omitted_sec : internalOmittedSectionFaults instr_397 = [] := by decide +kernel
theorem instr_397_missing_sub : internalMissingSubFaults instr_397 = [] := by decide +kernel
theorem instr_397_omitted_sub : internalOmittedSubFaults instr_397 = [] := by decide +kernel
theorem instr_397_external : externalFaults statuteIndex statuteIndexTree instr_397 = [("body:38", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_397_defrefs : defRefFaults instr_397 = [] := by decide +kernel
theorem instr_397_dup_secs : duplicateSectionKeys instr_397 = ["body:45"] := by decide +kernel
def instr_397_dup_subs_expected_0 : List (String × String) := [("body:9", "e")]
theorem instr_397_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_397_sections_0, [], [], [], []⟩ = instr_397_dup_subs_expected_0 := by decide +kernel
def instr_397_dup_subs_expected_1 : List (String × String) := [("body:26", "1/e")]
theorem instr_397_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_397_sections_1, [], [], [], []⟩ = instr_397_dup_subs_expected_1 := by decide +kernel
theorem instr_397_dup_subs : duplicateSubPaths instr_397 = instr_397_dup_subs_expected_0 ++ (instr_397_dup_subs_expected_1) := ((splitDupSub instr_397_sections_0 (instr_397_sections_1)).trans (appEq instr_397_dup_subs_0 instr_397_dup_subs_1))
theorem instr_397_body_gaps : bodySectionGaps instr_397 = [] := by decide +kernel

-- ORD-XVII-1999: Karachi Electric Supply Corporation (Removal from Service) Ordinance, 1999
def instr_398_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_398_defs : List String :=
  []
def instr_398_internalRefs : List InternalRef :=
  [⟨"body:2", "2", "1", 1, 0, "body"⟩]
def instr_398_externalRefs : List (String × String × Nat) :=
  []
def instr_398_defRefs : List (String × String × Nat) :=
  []
def instr_398 : Instr :=
  { code := "ORD-XVII-1999",
    title := "Karachi Electric Supply Corporation (Removal from Service) Ordinance, 1999",
    year := 1999,
    sections := instr_398_sections,
    defs := instr_398_defs,
    internalRefs := instr_398_internalRefs,
    externalRefs := instr_398_externalRefs,
    defRefs := instr_398_defRefs }
theorem instr_398_missing_sec : internalMissingSectionFaults instr_398 = [] := by decide +kernel
theorem instr_398_omitted_sec : internalOmittedSectionFaults instr_398 = [] := by decide +kernel
theorem instr_398_missing_sub : internalMissingSubFaults instr_398 = [] := by decide +kernel
theorem instr_398_omitted_sub : internalOmittedSubFaults instr_398 = [] := by decide +kernel
theorem instr_398_external : externalFaults statuteIndex statuteIndexTree instr_398 = [] := by decide +kernel
theorem instr_398_defrefs : defRefFaults instr_398 = [] := by decide +kernel
theorem instr_398_dup_secs : duplicateSectionKeys instr_398 = [] := by decide +kernel
theorem instr_398_dup_subs : duplicateSubPaths instr_398 = [] := by decide +kernel
theorem instr_398_body_gaps : bodySectionGaps instr_398 = [] := by decide +kernel

-- ACT-LVII-1952: Karachi Electricity Control Act, 1952
def instr_399_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/e/i", .inForce⟩, ⟨"1/e/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩]
def instr_399_defs : List String :=
  []
def instr_399_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "3", "", 2, 9, "body"⟩, ⟨"body:4", "3", "", 2, 9, "body"⟩, ⟨"body:4", "3", "", 2, 9, "body"⟩, ⟨"body:6", "3", "", 2, 9, "body"⟩, ⟨"body:7", "3", "", 2, 9, "body"⟩]
def instr_399_externalRefs : List (String × String × Nat) :=
  [("body:1", "Sind Electricity Control Act, 1947", 962), ("body:2", "ACT-IX-1910", 107), ("body:5", "Sind Electricity Control Act, 1947", 962), ("body:7", "Sind Electricity Control Act, 1947", 962), ("body:11", "ACT-IX-1910", 107), ("body:12", "Sind Electricity Control Act, 1947", 962)]
def instr_399_defRefs : List (String × String × Nat) :=
  []
def instr_399 : Instr :=
  { code := "ACT-LVII-1952",
    title := "Karachi Electricity Control Act, 1952",
    year := 1952,
    sections := instr_399_sections,
    defs := instr_399_defs,
    internalRefs := instr_399_internalRefs,
    externalRefs := instr_399_externalRefs,
    defRefs := instr_399_defRefs }
theorem instr_399_missing_sec : internalMissingSectionFaults instr_399 = [] := by decide +kernel
theorem instr_399_omitted_sec : internalOmittedSectionFaults instr_399 = [] := by decide +kernel
theorem instr_399_missing_sub : internalMissingSubFaults instr_399 = [] := by decide +kernel
theorem instr_399_omitted_sub : internalOmittedSubFaults instr_399 = [] := by decide +kernel
theorem instr_399_external : externalFaults statuteIndex statuteIndexTree instr_399 = [("body:1", "Sind Electricity Control Act, 1947"), ("body:5", "Sind Electricity Control Act, 1947"), ("body:7", "Sind Electricity Control Act, 1947"), ("body:12", "Sind Electricity Control Act, 1947")] := by decide +kernel
theorem instr_399_defrefs : defRefFaults instr_399 = [] := by decide +kernel
theorem instr_399_dup_secs : duplicateSectionKeys instr_399 = [] := by decide +kernel
theorem instr_399_dup_subs : duplicateSubPaths instr_399 = [] := by decide +kernel
theorem instr_399_body_gaps : bodySectionGaps instr_399 = [] := by decide +kernel

-- ACT-XXVII-1953: Karachi Essential Articles (Price Control and Antl-Hoarding) Act, 1953
def instr_400_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Commissioner", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:essential article", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:notification", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:retailer", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:trader", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:wholesaler", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_400_defs : List String :=
  ["Commissioner", "essential article", "notification", "prescribed", "retailer", "trader", "wholesaler"]
def instr_400_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "3", "2", 2, 1, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:7", "3", "1", 2, 0, "body"⟩, ⟨"body:9", "9", "1/c", 8, 3, "body"⟩]
def instr_400_externalRefs : List (String × String × Nat) :=
  [("body:2", "Essential Supplies (Temporary Powers) Act, 1946", 962), ("body:13", "Hoarding and Black Market Act, 1948", 962), ("body:15", "ACT-XLV-1860", 399), ("body:18", "Karachi Essential Articles (Price Control and Anti-Hoarding) Ordinance, 1953", 962)]
def instr_400_defRefs : List (String × String × Nat) :=
  []
def instr_400 : Instr :=
  { code := "ACT-XXVII-1953",
    title := "Karachi Essential Articles (Price Control and Antl-Hoarding) Act, 1953",
    year := 1953,
    sections := instr_400_sections,
    defs := instr_400_defs,
    internalRefs := instr_400_internalRefs,
    externalRefs := instr_400_externalRefs,
    defRefs := instr_400_defRefs }
theorem instr_400_missing_sec : internalMissingSectionFaults instr_400 = [] := by decide +kernel
theorem instr_400_omitted_sec : internalOmittedSectionFaults instr_400 = [] := by decide +kernel
theorem instr_400_missing_sub : internalMissingSubFaults instr_400 = [] := by decide +kernel
theorem instr_400_omitted_sub : internalOmittedSubFaults instr_400 = [] := by decide +kernel
theorem instr_400_external : externalFaults statuteIndex statuteIndexTree instr_400 = [("body:2", "Essential Supplies (Temporary Powers) Act, 1946"), ("body:13", "Hoarding and Black Market Act, 1948"), ("body:18", "Karachi Essential Articles (Price Control and Anti-Hoarding) Ordinance, 1953")] := by decide +kernel
theorem instr_400_defrefs : defRefFaults instr_400 = [] := by decide +kernel
theorem instr_400_dup_secs : duplicateSectionKeys instr_400 = [] := by decide +kernel
theorem instr_400_dup_subs : duplicateSubPaths instr_400 = [] := by decide +kernel
theorem instr_400_body_gaps : bodySectionGaps instr_400 = [] := by decide +kernel

-- ACT-LXV-1950: Karachi Hotels and Lodging-houses (Control) Act, 1950
def instr_401_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:fair rate", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:guest", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:Hotel or Lodging-house", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:manager of a hotel", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:owner of a lodging-house", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:public rooms", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:service", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩]
def instr_401_defs : List String :=
  ["fair rate", "guest", "Hotel or Lodging-house", "manager of a hotel", "owner of a lodging-house", "prescribed", "public rooms", "service"]
def instr_401_internalRefs : List InternalRef :=
  [⟨"body:2", "6", "", 5, 10, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "2", 6, 1, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "3", 8, 2, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩, ⟨"body:12", "5", "", 4, 2, "body"⟩, ⟨"body:12", "6", "", 5, 10, "body"⟩, ⟨"body:12", "7", "", 6, 4, "body"⟩, ⟨"body:12", "11", "", 10, 6, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:13", "11", "2", 10, 1, "body"⟩, ⟨"body:13", "9", "1", 8, 0, "body"⟩, ⟨"body:13", "9", "3", 8, 2, "body"⟩, ⟨"body:14", "5", "", 4, 2, "body"⟩, ⟨"body:14", "6", "", 5, 10, "body"⟩, ⟨"body:14", "7", "", 6, 4, "body"⟩, ⟨"body:14", "9", "", 8, 4, "body"⟩, ⟨"body:15", "4", "", 3, 0, "body"⟩, ⟨"body:16", "8", "", 7, 0, "body"⟩, ⟨"body:17", "9", "3", 8, 2, "body"⟩, ⟨"body:18", "6", "", 5, 10, "body"⟩, ⟨"body:18", "7", "", 6, 4, "body"⟩, ⟨"body:19", "16", "", 15, 0, "body"⟩, ⟨"body:19", "17", "", 16, 0, "body"⟩, ⟨"body:19", "18", "", 17, 2, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:22", "8", "", 7, 0, "body"⟩, ⟨"body:22", "9", "1", 8, 0, "body"⟩, ⟨"body:22", "7", "2", 6, 1, "body"⟩, ⟨"body:22", "9", "3", 8, 2, "body"⟩]
def instr_401_externalRefs : List (String × String × Nat) :=
  [("body:12", "ACT-XLV-1860", 399), ("body:12", "ACT-XLV-1860", 399)]
def instr_401_defRefs : List (String × String × Nat) :=
  []
def instr_401 : Instr :=
  { code := "ACT-LXV-1950",
    title := "Karachi Hotels and Lodging-houses (Control) Act, 1950",
    year := 1950,
    sections := instr_401_sections,
    defs := instr_401_defs,
    internalRefs := instr_401_internalRefs,
    externalRefs := instr_401_externalRefs,
    defRefs := instr_401_defRefs }
theorem instr_401_missing_sec : internalMissingSectionFaults instr_401 = [] := by decide +kernel
theorem instr_401_omitted_sec : internalOmittedSectionFaults instr_401 = [] := by decide +kernel
theorem instr_401_missing_sub : internalMissingSubFaults instr_401 = [] := by decide +kernel
theorem instr_401_omitted_sub : internalOmittedSubFaults instr_401 = [] := by decide +kernel
theorem instr_401_external : externalFaults statuteIndex statuteIndexTree instr_401 = [] := by decide +kernel
theorem instr_401_defrefs : defRefFaults instr_401 = [] := by decide +kernel
theorem instr_401_dup_secs : duplicateSectionKeys instr_401 = [] := by decide +kernel
theorem instr_401_dup_subs : duplicateSubPaths instr_401 = [] := by decide +kernel
theorem instr_401_body_gaps : bodySectionGaps instr_401 = [] := by decide +kernel

-- ORD-LXXXIV-2002: Karachi Port Security Force Ordinance, 2002
def instr_402_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Commandant", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:custody", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Deputy Commandant", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Force", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:Magistrate", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:officer", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Port Area", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:Regulation", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:Schedule", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩]
def instr_402_defs : List String :=
  ["Board", "Chairman", "Commandant", "custody", "Deputy Commandant", "Force", "Magistrate", "member", "officer", "Port Area", "prescribed", "Regulation", "Rules", "Schedule"]
def instr_402_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 2, "body"⟩, ⟨"body:2", "4", "", 3, 2, "body"⟩, ⟨"body:2", "3", "", 2, 16, "body"⟩, ⟨"body:5", "6", "", 5, 0, "body"⟩, ⟨"body:5", "4", "", 3, 2, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "5", "2", 4, 1, "body"⟩]
def instr_402_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-VI-1886-2", 192), ("body:2", "ACT-VI-1886-2", 192), ("body:3", "ACT-XI-1952", 284), ("body:7", "Industrial Relations Ordinance, 1969", 962), ("body:8", "ACT-IV-1969", 87), ("body:8", "PO-22-2002", 956), ("body:8", "ACT-V-1898", 164), ("body:14", "ACT-V-1898", 164), ("body:14", "ACT-V-1898", 164), ("body:14", "ACT-V-1898", 164), ("body:14", "ACT-XLV-1860", 399), ("body:14", "ACT-V-1898", 164), ("body:14", "ACT-V-1898", 164), ("body:14", "ACT-XI-1952", 284), ("body:14", "ACT-V-1898", 164), ("body:15", "ACT-V-1898", 164), ("body:15", "ACT-V-1898", 164)]
def instr_402_defRefs : List (String × String × Nat) :=
  []
def instr_402 : Instr :=
  { code := "ORD-LXXXIV-2002",
    title := "Karachi Port Security Force Ordinance, 2002",
    year := 2002,
    sections := instr_402_sections,
    defs := instr_402_defs,
    internalRefs := instr_402_internalRefs,
    externalRefs := instr_402_externalRefs,
    defRefs := instr_402_defRefs }
theorem instr_402_missing_sec : internalMissingSectionFaults instr_402 = [] := by decide +kernel
theorem instr_402_omitted_sec : internalOmittedSectionFaults instr_402 = [] := by decide +kernel
theorem instr_402_missing_sub : internalMissingSubFaults instr_402 = [] := by decide +kernel
theorem instr_402_omitted_sub : internalOmittedSubFaults instr_402 = [] := by decide +kernel
theorem instr_402_external : externalFaults statuteIndex statuteIndexTree instr_402 = [("body:7", "Industrial Relations Ordinance, 1969")] := by decide +kernel
theorem instr_402_defrefs : defRefFaults instr_402 = [] := by decide +kernel
theorem instr_402_dup_secs : duplicateSectionKeys instr_402 = [] := by decide +kernel
theorem instr_402_dup_subs : duplicateSubPaths instr_402 = [] := by decide +kernel
theorem instr_402_body_gaps : bodySectionGaps instr_402 = [] := by decide +kernel

-- ACT-VI-1886-2: Karachi Port Trust Act, 1886
def instr_403_sections_0 : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:Port", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:high-water mark", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:low-water mark", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:land", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:goods", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .repealed, []⟩,
   ⟨"body", "11", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/e/i", .inForce⟩, ⟨"1/e/ii", .inForce⟩, ⟨"1/e/iii", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "15A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15B", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2A/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "28A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"12/prov", .inForce⟩]⟩,
   ⟨"body", "29A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "29B", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "37A", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "43A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "43B", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "50A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "53A", .inForce, []⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "59A", .inForce, []⟩]
def instr_403_sections_1 : List Section :=
  [⟨"body", "59B", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/iii", .inForce⟩]⟩,
   ⟨"body", "59C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "59D", .inForce, []⟩,
   ⟨"body", "59E", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "59G", .inForce, []⟩,
   ⟨"body", "59H", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "59I", .inForce, []⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, []⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, []⟩,
   ⟨"body", "66", .inForce, []⟩,
   ⟨"body", "66A", .inForce, []⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, []⟩,
   ⟨"body", "69", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩]⟩,
   ⟨"body", "69A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "69B", .inForce, []⟩,
   ⟨"body", "69C", .inForce, []⟩,
   ⟨"body", "69D", .inForce, []⟩,
   ⟨"body", "70", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, []⟩,
   ⟨"body", "72", .inForce, []⟩,
   ⟨"body", "73", .inForce, []⟩,
   ⟨"body", "74", .inForce, []⟩,
   ⟨"body", "75", .inForce, []⟩,
   ⟨"body", "76", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, []⟩,
   ⟨"body", "77A", .inForce, []⟩,
   ⟨"body", "78", .inForce, []⟩,
   ⟨"body", "79", .inForce, []⟩,
   ⟨"body", "79A", .inForce, []⟩,
   ⟨"body", "79B", .inForce, []⟩,
   ⟨"body", "80", .inForce, []⟩,
   ⟨"body", "81", .inForce, []⟩,
   ⟨"body", "82", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, []⟩,
   ⟨"body", "84", .inForce, []⟩,
   ⟨"body", "84A", .inForce, []⟩,
   ⟨"body", "85", .inForce, []⟩,
   ⟨"body", "86", .inForce, []⟩,
   ⟨"body", "87", .inForce, []⟩,
   ⟨"body", "88", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "89", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "90", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, []⟩,
   ⟨"sch3", "1", .inForce, []⟩,
   ⟨"sch3", "2", .inForce, []⟩,
   ⟨"sch3", "3", .inForce, []⟩,
   ⟨"sch3", "4", .inForce, []⟩,
   ⟨"sch3", "5", .inForce, []⟩,
   ⟨"sch3", "6", .inForce, []⟩,
   ⟨"sch3", "7", .inForce, []⟩,
   ⟨"sch3", "8", .inForce, []⟩,
   ⟨"sch3", "9", .inForce, []⟩,
   ⟨"sch3", "10", .inForce, []⟩,
   ⟨"sch3", "11", .inForce, []⟩,
   ⟨"sch3", "12", .inForce, []⟩,
   ⟨"sch3", "13", .inForce, []⟩,
   ⟨"sch3", "14", .inForce, []⟩,
   ⟨"sch3", "15", .inForce, []⟩,
   ⟨"sch3", "16", .inForce, []⟩,
   ⟨"sch3", "17", .inForce, []⟩,
   ⟨"sch3", "18", .inForce, []⟩,
   ⟨"sch3", "19", .inForce, []⟩]
def instr_403_sections : List Section :=
  instr_403_sections_0 ++ (instr_403_sections_1)
def instr_403_defs : List String :=
  ["Port", "high-water mark", "low-water mark", "land", "goods"]
def instr_403_internalRefs : List InternalRef :=
  [⟨"body:12", "82", "4/b", 107, 8, "body"⟩, ⟨"body:12", "82", "1", 107, 0, "body"⟩, ⟨"body:14", "15", "", 14, 17, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:15B", "15", "", 14, 17, "body"⟩, ⟨"body:18", "67", "", 85, 0, "body"⟩, ⟨"body:18", "18", "2", 19, 2, "body"⟩, ⟨"body:18", "18", "3", 19, 3, "body"⟩, ⟨"body:18", "18", "4", 19, 4, "body"⟩, ⟨"body:18", "18", "7", 19, 10, "body"⟩, ⟨"body:18", "18", "7", 19, 10, "body"⟩, ⟨"body:18", "18", "7", 19, 10, "body"⟩, ⟨"body:18", "18", "2", 19, 2, "body"⟩, ⟨"body:18", "18", "3", 19, 3, "body"⟩, ⟨"body:18", "18", "4", 19, 4, "body"⟩, ⟨"body:18", "18", "5", 19, 5, "body"⟩, ⟨"body:18", "18", "6", 19, 9, "body"⟩, ⟨"body:18", "18", "7", 19, 10, "body"⟩, ⟨"body:18", "18", "8", 19, 12, "body"⟩, ⟨"body:20", "22", "", 23, 3, "body"⟩, ⟨"body:21", "22", "", 23, 3, "body"⟩, ⟨"body:21", "23", "", 24, 7, "body"⟩, ⟨"body:23", "18", "", 19, 14, "body"⟩, ⟨"body:23", "23", "1", 24, 0, "body"⟩, ⟨"body:27", "27", "1", 28, 0, "body"⟩, ⟨"body:28A", "28A", "2", 30, 1, "body"⟩, ⟨"body:28A", "28A", "3", 30, 2, "body"⟩, ⟨"body:28A", "28A", "2", 30, 1, "body"⟩, ⟨"body:28A", "28A", "1", 30, 0, "body"⟩, ⟨"body:28A", "28A", "2", 30, 1, "body"⟩, ⟨"body:28A", "28A", "3", 30, 2, "body"⟩, ⟨"body:28A", "28A", "1", 30, 0, "body"⟩, ⟨"body:28A", "28A", "2", 30, 1, "body"⟩, ⟨"body:28A", "28A", "3", 30, 2, "body"⟩, ⟨"body:28A", "28A", "1", 30, 0, "body"⟩, ⟨"body:29A", "29", "", 31, 13, "body"⟩, ⟨"body:29A", "29", "", 31, 13, "body"⟩, ⟨"body:36", "33", "", 37, 0, "body"⟩, ⟨"body:36", "34", "", 38, 1, "body"⟩, ⟨"body:43A", "29", "", 31, 13, "body"⟩, ⟨"body:43A", "29", "", 31, 13, "body"⟩, ⟨"body:43A", "29", "10", 31, 9, "body"⟩, ⟨"body:50", "46", "", 53, 0, "body"⟩, ⟨"body:50A", "50", "", 57, 1, "body"⟩, ⟨"body:51", "46", "", 53, 0, "body"⟩, ⟨"body:53A", "77", "", 99, 0, "body"⟩, ⟨"body:55", "57", "", 66, 0, "body"⟩, ⟨"body:59D", "61", "", 78, 8, "body"⟩, ⟨"body:59E", "69", "", 87, 4, "body"⟩, ⟨"body:60", "69", "", 87, 4, "body"⟩, ⟨"body:60", "60", "1", 77, 0, "body"⟩, ⟨"body:60", "60", "2", 77, 1, "body"⟩, ⟨"body:61", "79", "", 102, 0, "body"⟩, ⟨"body:61", "80", "", 105, 0, "body"⟩, ⟨"body:70", "15", "2/a", 14, 11, "body"⟩, ⟨"body:70", "15", "2/b", 14, 12, "body"⟩, ⟨"body:70", "15", "2/c", 14, 13, "body"⟩, ⟨"body:70", "15", "2/d", 14, 14, "body"⟩, ⟨"body:70", "15", "2/e", 14, 15, "body"⟩, ⟨"body:70", "15", "2/f", 14, 16, "body"⟩, ⟨"body:72", "33", "", 37, 0, "body"⟩, ⟨"body:72", "34", "", 38, 1, "body"⟩, ⟨"body:72", "36", "", 40, 0, "body"⟩, ⟨"body:72", "41", "", 46, 0, "body"⟩, ⟨"body:73", "68", "", 86, 0, "body"⟩, ⟨"body:76", "55", "", 64, 3, "body"⟩, ⟨"body:77", "74", "", 96, 0, "body"⟩, ⟨"body:77", "76", "", 98, 1, "body"⟩, ⟨"body:77", "56", "", 65, 7, "body"⟩, ⟨"body:77", "76", "", 98, 1, "body"⟩, ⟨"body:81", "43", "", 48, 5, "body"⟩, ⟨"body:81", "43", "", 48, 5, "body"⟩, ⟨"body:82", "82", "1", 107, 0, "body"⟩, ⟨"body:82", "82", "1", 107, 0, "body"⟩, ⟨"body:82", "82", "1", 107, 0, "body"⟩, ⟨"body:90", "90", "2", 116, 1, "body"⟩]
def instr_403_externalRefs : List (String × String × Nat) :=
  [("body:26", "ACT-I-1894", 5), ("body:28A", "City of Karachi Municipal Act, 1933", 962), ("body:28A", "City of Karachi Municipal Act, 1933", 962), ("body:29B", "Companies Ordinance, 1984", 962), ("body:54", "Indian Ports Act, 1889", 962), ("body:55", "Ports Act, 1889", 962), ("body:56", "Act and with the Indian Ports Act, 1889", 962), ("body:59I", "Local Authorities Loan Act, 1904", 962), ("body:61", "Indian Ports Act, 1889", 962), ("body:69", "Karachi Development Authority Order, 1957", 962), ("body:70", "ACT-XLV-1860", 399), ("body:71", "ACT-XLV-1860", 399), ("body:71", "ACT-XLV-1860", 399), ("body:75", "ACT-XLV-1860", 399), ("body:79B", "ACT-LXXI-1973", 151), ("body:84", "ACT-V-1898", 164), ("body:84A", "ACT-XLV-1860", 399), ("body:88", "ACT-XV-1908", 414), ("body:91", "Karachi Port Trust (Amendment) Ordinance, 1997", 962), ("body:91", "Karachi Port Trust (Amendment) Ordinance, 2000", 962)]
def instr_403_defRefs : List (String × String × Nat) :=
  []
def instr_403 : Instr :=
  { code := "ACT-VI-1886-2",
    title := "Karachi Port Trust Act, 1886",
    year := 1886,
    sections := instr_403_sections,
    defs := instr_403_defs,
    internalRefs := instr_403_internalRefs,
    externalRefs := instr_403_externalRefs,
    defRefs := instr_403_defRefs }
theorem instr_403_missing_sec : internalMissingSectionFaults instr_403 = [] := by decide +kernel
theorem instr_403_omitted_sec : internalOmittedSectionFaults instr_403 = [] := by decide +kernel
theorem instr_403_missing_sub : internalMissingSubFaults instr_403 = [] := by decide +kernel
theorem instr_403_omitted_sub : internalOmittedSubFaults instr_403 = [] := by decide +kernel
theorem instr_403_external : externalFaults statuteIndex statuteIndexTree instr_403 = [("body:28A", "City of Karachi Municipal Act, 1933"), ("body:28A", "City of Karachi Municipal Act, 1933"), ("body:29B", "Companies Ordinance, 1984"), ("body:54", "Indian Ports Act, 1889"), ("body:55", "Ports Act, 1889"), ("body:56", "Act and with the Indian Ports Act, 1889"), ("body:59I", "Local Authorities Loan Act, 1904"), ("body:61", "Indian Ports Act, 1889"), ("body:69", "Karachi Development Authority Order, 1957"), ("body:91", "Karachi Port Trust (Amendment) Ordinance, 1997"), ("body:91", "Karachi Port Trust (Amendment) Ordinance, 2000")] := by decide +kernel
theorem instr_403_defrefs : defRefFaults instr_403 = [] := by decide +kernel
theorem instr_403_dup_secs : duplicateSectionKeys instr_403 = [] := by decide +kernel
def instr_403_dup_subs_expected_0 : List (String × String) := [("body:37", "a"), ("body:37", "b"), ("body:37", "c"), ("body:37", "d")]
theorem instr_403_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_403_sections_0, [], [], [], []⟩ = instr_403_dup_subs_expected_0 := by decide +kernel
def instr_403_dup_subs_expected_1 : List (String × String) := []
theorem instr_403_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_403_sections_1, [], [], [], []⟩ = instr_403_dup_subs_expected_1 := by decide +kernel
theorem instr_403_dup_subs : duplicateSubPaths instr_403 = instr_403_dup_subs_expected_0 ++ (instr_403_dup_subs_expected_1) := ((splitDupSub instr_403_sections_0 (instr_403_sections_1)).trans (appEq instr_403_dup_subs_0 instr_403_dup_subs_1))
theorem instr_403_body_gaps : bodySectionGaps instr_403 = [] := by decide +kernel

-- ACT-VIII-1953: Karachi Rent Restriction Act, 1953
def instr_404_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:Controller", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:fair rent", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/a/iv", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:landlord", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/a/i", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/if", .inForce⟩, ⟨"4/if/i", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/a/ii", .inForce⟩, ⟨"4/a/ii", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:premises", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/ii", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:residential premises", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:tenant", .inForce⟩]⟩,
   ⟨"body", "3", .omitted, []⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/ii/c", .inForce⟩, ⟨"2/ii/d", .inForce⟩, ⟨"2/ii/e", .inForce⟩, ⟨"2/ii/f", .inForce⟩, ⟨"2/ii/f/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .omitted, []⟩,
   ⟨"body", "17", .omitted, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_404_defs : List String :=
  ["Controller", "fair rent", "landlord", "premises", "residential premises", "tenant"]
def instr_404_internalRefs : List InternalRef :=
  [⟨"body:2", "12", "", 11, 3, "body"⟩, ⟨"body:2", "2", "2", 1, 2, "body"⟩, ⟨"body:2", "2", "2", 1, 2, "body"⟩, ⟨"body:2", "2", "2", 1, 2, "body"⟩, ⟨"body:2", "2", "2", 1, 2, "body"⟩, ⟨"body:2", "2", "2", 1, 2, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "2", "2/c", 1, 13, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:10", "10", "2/i", 9, 2, "body"⟩, ⟨"body:10", "10", "3", 9, 14, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:13", "11", "1", 10, 0, "body"⟩, ⟨"body:18", "10", "", 9, 21, "body"⟩, ⟨"body:18", "11", "", 10, 3, "body"⟩, ⟨"body:18", "15", "", 14, 3, "body"⟩, ⟨"body:20", "10", "3", 9, 14, "body"⟩, ⟨"body:25", "4", "", 3, 5, "body"⟩]
def instr_404_externalRefs : List (String × String × Nat) :=
  [("body:10", "Chapter XI of the Bombay Land Revenue Code, 1879", 962), ("body:10", "City of Karachi Municipal Act, 1933", 962), ("body:10", "Bombay District Municipal Act, 1901", 962), ("body:10", "ACT-II-1924", 30), ("body:10", "ACT-II-1924", 30), ("body:14", "ACT-V-1908", 165), ("body:15", "ACT-V-1908", 165), ("body:25", "Sind Rent Restriction Act, 1947", 962), ("body:25", "Sind Rent Restriction (Amendment) Act, 1952", 962), ("body:25", "Karachi Rent Restriction Ordinance, 1953", 962), ("body:29", "Sind Rent Restriction Act, 1947", 962), ("body:29", "Sind Rent Restriction (Amendment) Act, 1952", 962), ("body:29", "Karachi Rent Restriction Ordinance, 1953", 962)]
def instr_404_defRefs : List (String × String × Nat) :=
  []
def instr_404 : Instr :=
  { code := "ACT-VIII-1953",
    title := "Karachi Rent Restriction Act, 1953",
    year := 1953,
    sections := instr_404_sections,
    defs := instr_404_defs,
    internalRefs := instr_404_internalRefs,
    externalRefs := instr_404_externalRefs,
    defRefs := instr_404_defRefs }
theorem instr_404_missing_sec : internalMissingSectionFaults instr_404 = [] := by decide +kernel
theorem instr_404_omitted_sec : internalOmittedSectionFaults instr_404 = [] := by decide +kernel
theorem instr_404_missing_sub : internalMissingSubFaults instr_404 = [] := by decide +kernel
theorem instr_404_omitted_sub : internalOmittedSubFaults instr_404 = [] := by decide +kernel
theorem instr_404_external : externalFaults statuteIndex statuteIndexTree instr_404 = [("body:10", "Chapter XI of the Bombay Land Revenue Code, 1879"), ("body:10", "City of Karachi Municipal Act, 1933"), ("body:10", "Bombay District Municipal Act, 1901"), ("body:25", "Sind Rent Restriction Act, 1947"), ("body:25", "Sind Rent Restriction (Amendment) Act, 1952"), ("body:25", "Karachi Rent Restriction Ordinance, 1953"), ("body:29", "Sind Rent Restriction Act, 1947"), ("body:29", "Sind Rent Restriction (Amendment) Act, 1952"), ("body:29", "Karachi Rent Restriction Ordinance, 1953")] := by decide +kernel
theorem instr_404_defrefs : defRefFaults instr_404 = [] := by decide +kernel
theorem instr_404_dup_secs : duplicateSectionKeys instr_404 = [] := by decide +kernel
theorem instr_404_dup_subs : duplicateSubPaths instr_404 = [("body:2", "4/a"), ("body:2", "4/a"), ("body:2", "4/a"), ("body:2", "4/a/ii"), ("body:2", "4/b"), ("body:2", "4/b"), ("body:2", "4/b/i"), ("body:2", "4/b"), ("body:2", "4/b/ii"), ("body:2", "4/b/ii"), ("body:4", "a"), ("body:4", "b"), ("body:10", "2/ii"), ("body:10", "2/i"), ("body:10", "2/ii")] := by decide +kernel
theorem instr_404_body_gaps : bodySectionGaps instr_404 = [] := by decide +kernel

-- ACT-XII-1880: Kazis Act, 1880
def instr_405_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩]
def instr_405_defs : List String :=
  []
def instr_405_internalRefs : List InternalRef :=
  [⟨"body:3", "2", "", 1, 0, "body"⟩]
def instr_405_externalRefs : List (String × String × Nat) :=
  []
def instr_405_defRefs : List (String × String × Nat) :=
  []
def instr_405 : Instr :=
  { code := "ACT-XII-1880",
    title := "Kazis Act, 1880",
    year := 1880,
    sections := instr_405_sections,
    defs := instr_405_defs,
    internalRefs := instr_405_internalRefs,
    externalRefs := instr_405_externalRefs,
    defRefs := instr_405_defRefs }
theorem instr_405_missing_sec : internalMissingSectionFaults instr_405 = [] := by decide +kernel
theorem instr_405_omitted_sec : internalOmittedSectionFaults instr_405 = [] := by decide +kernel
theorem instr_405_missing_sub : internalMissingSubFaults instr_405 = [] := by decide +kernel
theorem instr_405_omitted_sub : internalOmittedSubFaults instr_405 = [] := by decide +kernel
theorem instr_405_external : externalFaults statuteIndex statuteIndexTree instr_405 = [] := by decide +kernel
theorem instr_405_defrefs : defRefFaults instr_405 = [] := by decide +kernel
theorem instr_405_dup_secs : duplicateSectionKeys instr_405 = [] := by decide +kernel
theorem instr_405_dup_subs : duplicateSubPaths instr_405 = [] := by decide +kernel
theorem instr_405_body_gaps : bodySectionGaps instr_405 = [] := by decide +kernel

-- ACT-XXXIX-2025: King Hamad University of Nursing and Associated Medical Sciences Act, 2025
def instr_406_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"def:affiliated unit", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"def:college", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"def:constituent unit", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"def:Division concerned", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"def:Treasurer", .inForce⟩, ⟨"def:Representation Committees", .inForce⟩, ⟨"def:Registered Graduate", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"def:Senate", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"def:Teachers", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"def:University Teacher", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/xiv", .inForce⟩, ⟨"2/xv", .inForce⟩, ⟨"2/xvi", .inForce⟩, ⟨"2/xvii", .inForce⟩, ⟨"2/xvii", .inForce⟩, ⟨"2/xix", .inForce⟩, ⟨"2/xx", .inForce⟩, ⟨"2/xxi", .inForce⟩, ⟨"2/xxii", .inForce⟩, ⟨"2/xxiii", .inForce⟩, ⟨"2/xxiv", .inForce⟩, ⟨"2/xxv", .inForce⟩, ⟨"2/xxvi", .inForce⟩, ⟨"2/xxvii", .inForce⟩, ⟨"2/xxviii", .inForce⟩, ⟨"2/xxix", .inForce⟩, ⟨"2/xxx", .inForce⟩, ⟨"2/xxxi", .inForce⟩, ⟨"2/xxxii", .inForce⟩, ⟨"2/xxxiii", .inForce⟩, ⟨"2/xxxiv", .inForce⟩, ⟨"2/xxxv", .inForce⟩, ⟨"2/xxxvi", .inForce⟩, ⟨"2/xxxvii", .inForce⟩, ⟨"2/xxxviii", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"5/g", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"1/b/viii", .inForce⟩, ⟨"1/b/ix", .inForce⟩, ⟨"1/b/x", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩]
def instr_406_sections_1 : List Section :=
  [⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/n/i", .inForce⟩, ⟨"2/n/ii", .inForce⟩, ⟨"2/n/iii", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩, ⟨"2/x", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/e/i", .inForce⟩, ⟨"1/e/ii", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_406_sections_2 : List Section :=
  [⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩, ⟨"6/f", .inForce⟩, ⟨"6/g", .inForce⟩, ⟨"6/h", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩]⟩,
   ⟨"sch1", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩]⟩,
   ⟨"sch1", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩]⟩,
   ⟨"sch1", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩]
def instr_406_sections : List Section :=
  instr_406_sections_0 ++ (instr_406_sections_1 ++ (instr_406_sections_2))
def instr_406_defs : List String :=
  ["Academic Council", "affiliated unit", "Authority", "Chancellor", "college", "Commission", "constituent unit", "Dean", "Department", "Director", "Division concerned", "Faculty", "Government", "Institute", "prescribed", "Principal", "Treasurer", "Representation Committees", "Registered Graduate", "Search Committee", "Senate", "Rules", "Syndicate", "Teachers", "University", "University Teacher", "Vice-Chancellor"]
def instr_406_internalRefs : List InternalRef :=
  [⟨"body:2", "18", "", 17, 17, "body"⟩, ⟨"body:2", "25", "", 24, 15, "body"⟩, ⟨"body:2", "14", "", 13, 9, "body"⟩, ⟨"body:3", "18", "", 17, 17, "body"⟩, ⟨"body:9", "20", "", 19, 22, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:12", "12", "3", 11, 6, "body"⟩, ⟨"body:19", "25", "", 24, 15, "body"⟩, ⟨"body:19", "19", "1/f", 18, 7, "body"⟩, ⟨"body:19", "19", "1/g", 18, 8, "body"⟩, ⟨"body:19", "19", "1/h", 18, 9, "body"⟩, ⟨"body:19", "19", "1/i", 18, 10, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:19", "19", "1/f", 18, 7, "body"⟩, ⟨"body:19", "19", "1/g", 18, 8, "body"⟩, ⟨"body:19", "19", "1/h", 18, 9, "body"⟩, ⟨"body:19", "19", "1/f", 18, 7, "body"⟩, ⟨"body:19", "19", "1/g", 18, 8, "body"⟩, ⟨"body:20", "28", "", 27, 18, "body"⟩, ⟨"body:20", "29", "", 28, 2, "body"⟩, ⟨"body:21", "25", "", 24, 15, "body"⟩, ⟨"body:21", "21", "1/c", 20, 3, "body"⟩, ⟨"body:23", "25", "", 24, 15, "body"⟩, ⟨"body:25", "19", "", 18, 27, "body"⟩, ⟨"body:25", "22", "", 21, 26, "body"⟩, ⟨"body:25", "24", "", 23, 13, "body"⟩, ⟨"body:28", "7", "1", 6, 0, "body"⟩, ⟨"body:28", "28", "1/g", 27, 7, "body"⟩, ⟨"body:28", "28", "1/h", 27, 8, "body"⟩, ⟨"body:35", "32", "1", 31, 0, "body"⟩, ⟨"body:51", "27", "", 26, 23, "body"⟩, ⟨"body:51", "28", "", 27, 18, "body"⟩]
def instr_406_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:22", "ACT-II-1882", 23)]
def instr_406_defRefs : List (String × String × Nat) :=
  []
def instr_406 : Instr :=
  { code := "ACT-XXXIX-2025",
    title := "King Hamad University of Nursing and Associated Medical Sciences Act, 2025",
    year := 2025,
    sections := instr_406_sections,
    defs := instr_406_defs,
    internalRefs := instr_406_internalRefs,
    externalRefs := instr_406_externalRefs,
    defRefs := instr_406_defRefs }
theorem instr_406_missing_sec : internalMissingSectionFaults instr_406 = [] := by decide +kernel
theorem instr_406_omitted_sec : internalOmittedSectionFaults instr_406 = [] := by decide +kernel
theorem instr_406_missing_sub : internalMissingSubFaults instr_406 = [("body:28", "7", "1")] := by decide +kernel
theorem instr_406_omitted_sub : internalOmittedSubFaults instr_406 = [] := by decide +kernel
theorem instr_406_external : externalFaults statuteIndex statuteIndexTree instr_406 = [] := by decide +kernel
theorem instr_406_defrefs : defRefFaults instr_406 = [] := by decide +kernel
theorem instr_406_dup_secs : duplicateSectionKeys instr_406 = [] := by decide +kernel
def instr_406_dup_subs_expected_0 : List (String × String) := [("body:4", "2/xvii")]
theorem instr_406_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_406_sections_0, [], [], [], []⟩ = instr_406_dup_subs_expected_0 := by decide +kernel
def instr_406_dup_subs_expected_1 : List (String × String) := [("body:25", "6")]
theorem instr_406_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_406_sections_1, [], [], [], []⟩ = instr_406_dup_subs_expected_1 := by decide +kernel
def instr_406_dup_subs_expected_2 : List (String × String) := [("sch1:9", "1/h"), ("sch1:10", "1/b")]
theorem instr_406_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_406_sections_2, [], [], [], []⟩ = instr_406_dup_subs_expected_2 := by decide +kernel
theorem instr_406_dup_subs : duplicateSubPaths instr_406 = instr_406_dup_subs_expected_0 ++ (instr_406_dup_subs_expected_1 ++ (instr_406_dup_subs_expected_2)) := ((splitDupSub instr_406_sections_0 (instr_406_sections_1 ++ (instr_406_sections_2))).trans (appEq instr_406_dup_subs_0 ((splitDupSub instr_406_sections_1 (instr_406_sections_2)).trans (appEq instr_406_dup_subs_1 instr_406_dup_subs_2))))
theorem instr_406_body_gaps : bodySectionGaps instr_406 = [] := by decide +kernel

-- ORD-XVI-1982: Korangi Fisheries Harbour Authority Ordinance, 1982
def instr_407_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:agency", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:building", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:fish", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Harbour area", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:land", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:local body", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:vessel", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/e/i", .inForce⟩, ⟨"2/e/ii", .inForce⟩, ⟨"2/e/iii", .inForce⟩, ⟨"2/e/iv", .inForce⟩, ⟨"2/e/v", .inForce⟩, ⟨"2/e/vi", .inForce⟩, ⟨"2/e/vii", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩]
def instr_407_defs : List String :=
  ["agency", "Authority", "Board", "building", "Chairman", "fish", "Harbour area", "land", "local body", "member", "regulations", "rules", "vessel"]
def instr_407_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 2, "body"⟩, ⟨"body:2", "6", "", 5, 14, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:18", "18", "2", 17, 1, "body"⟩, ⟨"body:32", "32", "2/a/i", 31, 3, "body"⟩, ⟨"body:32", "32", "2/a", 31, 2, "body"⟩, ⟨"body:32", "32", "2/b", 31, 5, "body"⟩, ⟨"body:32", "32", "2/a", 31, 2, "body"⟩, ⟨"body:32", "32", "2/b", 31, 5, "body"⟩, ⟨"body:32", "32", "2/b", 31, 5, "body"⟩, ⟨"body:32", "32", "2/b", 31, 5, "body"⟩, ⟨"body:32", "32", "2/c", 31, 6, "body"⟩, ⟨"body:32", "32", "2/d", 31, 7, "body"⟩]
def instr_407_externalRefs : List (String × String × Nat) :=
  [("body:13", "ACT-XLV-1860", 399), ("body:18", "ORD-X-1961", 775), ("body:21", "ACT-XLV-1860", 399), ("body:33", "Qasim Authority Act, 1973", 962)]
def instr_407_defRefs : List (String × String × Nat) :=
  []
def instr_407 : Instr :=
  { code := "ORD-XVI-1982",
    title := "Korangi Fisheries Harbour Authority Ordinance, 1982",
    year := 1982,
    sections := instr_407_sections,
    defs := instr_407_defs,
    internalRefs := instr_407_internalRefs,
    externalRefs := instr_407_externalRefs,
    defRefs := instr_407_defRefs }
theorem instr_407_missing_sec : internalMissingSectionFaults instr_407 = [] := by decide +kernel
theorem instr_407_omitted_sec : internalOmittedSectionFaults instr_407 = [] := by decide +kernel
theorem instr_407_missing_sub : internalMissingSubFaults instr_407 = [] := by decide +kernel
theorem instr_407_omitted_sub : internalOmittedSubFaults instr_407 = [] := by decide +kernel
theorem instr_407_external : externalFaults statuteIndex statuteIndexTree instr_407 = [("body:33", "Qasim Authority Act, 1973")] := by decide +kernel
theorem instr_407_defrefs : defRefFaults instr_407 = [] := by decide +kernel
theorem instr_407_dup_secs : duplicateSectionKeys instr_407 = [] := by decide +kernel
theorem instr_407_dup_subs : duplicateSubPaths instr_407 = [] := by decide +kernel
theorem instr_407_body_gaps : bodySectionGaps instr_407 = [] := by decide +kernel

-- ACT-XXIV-1930: Lac Cess Act, 1930
def instr_408_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"c", .inForce⟩, ⟨"def:lac", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:lac cess", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .omitted, []⟩,
   ⟨"body", "5", .omitted, []⟩,
   ⟨"body", "5A", .omitted, []⟩,
   ⟨"body", "6", .omitted, []⟩,
   ⟨"body", "7", .omitted, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "9", .omitted, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .repealed, []⟩,
   ⟨"body", "12", .omitted, []⟩]
def instr_408_defs : List String :=
  ["lac", "lac cess"]
def instr_408_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 0, "body"⟩, ⟨"body:10", "8", "", 8, 1, "body"⟩]
def instr_408_externalRefs : List (String × String × Nat) :=
  []
def instr_408_defRefs : List (String × String × Nat) :=
  []
def instr_408 : Instr :=
  { code := "ACT-XXIV-1930",
    title := "Lac Cess Act, 1930",
    year := 1930,
    sections := instr_408_sections,
    defs := instr_408_defs,
    internalRefs := instr_408_internalRefs,
    externalRefs := instr_408_externalRefs,
    defRefs := instr_408_defRefs }
theorem instr_408_missing_sec : internalMissingSectionFaults instr_408 = [] := by decide +kernel
theorem instr_408_omitted_sec : internalOmittedSectionFaults instr_408 = [] := by decide +kernel
theorem instr_408_missing_sub : internalMissingSubFaults instr_408 = [] := by decide +kernel
theorem instr_408_omitted_sub : internalOmittedSubFaults instr_408 = [] := by decide +kernel
theorem instr_408_external : externalFaults statuteIndex statuteIndexTree instr_408 = [] := by decide +kernel
theorem instr_408_defrefs : defRefFaults instr_408 = [] := by decide +kernel
theorem instr_408_dup_secs : duplicateSectionKeys instr_408 = [] := by decide +kernel
theorem instr_408_dup_subs : duplicateSubPaths instr_408 = [] := by decide +kernel
theorem instr_408_body_gaps : bodySectionGaps instr_408 = [] := by decide +kernel

-- ACT-XVIII-1885: Land Acquisition (Mines) Act, 1885
def instr_409_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .repealed, []⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"def:local authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Company", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩]
def instr_409_defs : List String :=
  ["local authority", "Company"]
def instr_409_internalRefs : List InternalRef :=
  [⟨"body:6", "5", "", 4, 7, "body"⟩, ⟨"body:7", "5", "", 4, 7, "body"⟩, ⟨"body:8", "5", "", 4, 7, "body"⟩, ⟨"body:14", "3", "", 2, 6, "body"⟩, ⟨"body:14", "4", "", 3, 0, "body"⟩, ⟨"body:14", "13", "", 12, 0, "body"⟩, ⟨"body:14", "5", "5", 4, 6, "body"⟩, ⟨"body:14", "8", "", 7, 0, "body"⟩]
def instr_409_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-I-1894", 5), ("body:3", "ACT-I-1894", 5), ("body:6", "ACT-I-1894", 5), ("body:9", "ACT-I-1894", 5), ("body:17", "Land Acquisition Act, 1894", 962)]
def instr_409_defRefs : List (String × String × Nat) :=
  []
def instr_409 : Instr :=
  { code := "ACT-XVIII-1885",
    title := "Land Acquisition (Mines) Act, 1885",
    year := 1885,
    sections := instr_409_sections,
    defs := instr_409_defs,
    internalRefs := instr_409_internalRefs,
    externalRefs := instr_409_externalRefs,
    defRefs := instr_409_defRefs }
theorem instr_409_missing_sec : internalMissingSectionFaults instr_409 = [] := by decide +kernel
theorem instr_409_omitted_sec : internalOmittedSectionFaults instr_409 = [] := by decide +kernel
theorem instr_409_missing_sub : internalMissingSubFaults instr_409 = [] := by decide +kernel
theorem instr_409_omitted_sub : internalOmittedSubFaults instr_409 = [] := by decide +kernel
theorem instr_409_external : externalFaults statuteIndex statuteIndexTree instr_409 = [("body:17", "Land Acquisition Act, 1894")] := by decide +kernel
theorem instr_409_defrefs : defRefFaults instr_409 = [] := by decide +kernel
theorem instr_409_dup_secs : duplicateSectionKeys instr_409 = [] := by decide +kernel
theorem instr_409_dup_subs : duplicateSubPaths instr_409 = [] := by decide +kernel
theorem instr_409_body_gaps : bodySectionGaps instr_409 = [] := by decide +kernel

-- ACT-I-1894: Land Acquisition Act, 1894
def instr_410_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"def:land", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:person interested", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Collector", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Company", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:public purpose", .inForce⟩, ⟨"g", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"g/ii", .inForce⟩, ⟨"g/iii", .inForce⟩, ⟨"g/iv", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "5A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12A", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "22A", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38A", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/aa", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "43A", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_410_defs : List String :=
  ["land", "person interested", "Collector", "Court", "Company", "public purpose"]
def instr_410_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "4", "2", 3, 1, "body"⟩, ⟨"body:5", "4", "1", 3, 0, "body"⟩, ⟨"body:5A", "5", "", 4, 0, "body"⟩, ⟨"body:5A", "5A", "1", 5, 0, "body"⟩, ⟨"body:6", "5A", "2", 5, 1, "body"⟩, ⟨"body:6", "4", "1", 3, 0, "body"⟩, ⟨"body:8", "4", "", 3, 4, "body"⟩, ⟨"body:9", "8", "", 8, 0, "body"⟩, ⟨"body:9", "11", "", 11, 3, "body"⟩, ⟨"body:10", "9", "", 9, 5, "body"⟩, ⟨"body:11", "9", "", 9, 5, "body"⟩, ⟨"body:11", "8", "", 8, 0, "body"⟩, ⟨"body:11", "4", "1", 3, 0, "body"⟩, ⟨"body:15", "23", "", 25, 6, "body"⟩, ⟨"body:15", "24", "", 26, 0, "body"⟩, ⟨"body:16", "11", "", 11, 3, "body"⟩, ⟨"body:16", "30", "", 32, 0, "body"⟩, ⟨"body:17", "9", "1", 9, 0, "body"⟩, ⟨"body:17", "23", "", 25, 6, "body"⟩, ⟨"body:17", "24", "", 26, 0, "body"⟩, ⟨"body:17", "24", "", 26, 0, "body"⟩, ⟨"body:17", "5", "", 4, 0, "body"⟩, ⟨"body:17", "5A", "", 5, 4, "body"⟩, ⟨"body:17", "6", "", 6, 5, "body"⟩, ⟨"body:17", "4", "1", 3, 0, "body"⟩, ⟨"body:17", "17", "1", 18, 0, "body"⟩, ⟨"body:17", "17", "1", 18, 0, "body"⟩, ⟨"body:17", "17", "2", 18, 2, "body"⟩, ⟨"body:18", "12", "2", 12, 1, "body"⟩, ⟨"body:18", "21", "", 22, 0, "body"⟩, ⟨"body:19", "5", "", 4, 0, "body"⟩, ⟨"body:19", "17", "", 18, 6, "body"⟩, ⟨"body:19", "11", "", 11, 3, "body"⟩, ⟨"body:23", "4", "1", 3, 0, "body"⟩, ⟨"body:23", "4", "1", 3, 0, "body"⟩, ⟨"body:23", "6", "", 6, 5, "body"⟩, ⟨"body:24", "6", "", 6, 5, "body"⟩, ⟨"body:24", "4", "1", 3, 0, "body"⟩, ⟨"body:25", "9", "", 9, 5, "body"⟩, ⟨"body:26", "23", "1", 25, 0, "body"⟩, ⟨"body:30", "11", "", 11, 3, "body"⟩, ⟨"body:31", "18", "2", 19, 1, "body"⟩, ⟨"body:31", "18", "2", 19, 1, "body"⟩, ⟨"body:31", "17", "1", 18, 0, "body"⟩, ⟨"body:31", "18", "", 19, 7, "body"⟩, ⟨"body:31", "18", "", 19, 7, "body"⟩, ⟨"body:31", "31", "3", 33, 6, "body"⟩, ⟨"body:31", "31", "2", 33, 4, "body"⟩, ⟨"body:31", "31", "2", 33, 4, "body"⟩, ⟨"body:31", "31", "1/b", 33, 2, "body"⟩, ⟨"body:36", "35", "", 37, 4, "body"⟩, ⟨"body:38", "4", "2", 3, 1, "body"⟩, ⟨"body:38", "4", "", 3, 4, "body"⟩, ⟨"body:38", "4", "3", 3, 3, "body"⟩, ⟨"body:38A", "5A", "", 5, 4, "body"⟩, ⟨"body:38A", "6", "", 6, 5, "body"⟩, ⟨"body:38A", "7", "", 7, 0, "body"⟩, ⟨"body:38A", "17", "", 18, 6, "body"⟩, ⟨"body:38A", "50", "", 54, 3, "body"⟩, ⟨"body:39", "6", "", 6, 5, "body"⟩, ⟨"body:39", "37", "", 39, 0, "body"⟩, ⟨"body:40", "5A", "2", 5, 1, "body"⟩, ⟨"body:41", "5A", "2", 5, 1, "body"⟩, ⟨"body:41", "40", "", 43, 7, "body"⟩, ⟨"body:41", "40", "1/a", 43, 1, "body"⟩, ⟨"body:41", "40", "1/aa", 43, 2, "body"⟩, ⟨"body:41", "40", "1/b", 43, 3, "body"⟩, ⟨"body:41", "40", "1/b", 43, 3, "body"⟩, ⟨"body:43", "39", "", 42, 0, "body"⟩, ⟨"body:43", "42", "", 45, 0, "body"⟩, ⟨"body:44", "43", "", 46, 0, "body"⟩, ⟨"body:45", "4", "", 3, 4, "body"⟩, ⟨"body:46", "4", "", 3, 4, "body"⟩, ⟨"body:46", "8", "", 8, 0, "body"⟩, ⟨"body:46", "4", "", 3, 4, "body"⟩, ⟨"body:48", "36", "", 38, 3, "body"⟩, ⟨"body:49", "11", "", 11, 3, "body"⟩, ⟨"body:49", "23", "1", 25, 0, "body"⟩, ⟨"body:49", "6", "", 6, 5, "body"⟩, ⟨"body:49", "10", "", 10, 2, "body"⟩, ⟨"body:49", "11", "", 11, 3, "body"⟩, ⟨"body:50", "18", "", 19, 7, "body"⟩, ⟨"body:50", "50", "1", 54, 0, "body"⟩, ⟨"body:55", "55", "1", 59, 0, "body"⟩]
def instr_410_externalRefs : List (String × String × Nat) :=
  [("body:2", "Repealing and Amending Act, 1914", 962), ("body:2", "Repealing Act, 1938", 962), ("body:3", "Indian Companies Act, 1882", 962), ("body:3", "(English) Companies Acts, 1862", 962), ("body:3", "ACT-XXI-1860", 494), ("body:3", "ACT-II-1912", 28), ("body:3", "ACT-V-1908", 165), ("body:9", "ACT-VI-1898", 194), ("body:10", "ACT-XLV-1860", 399), ("body:10", "ACT-XLV-1860", 399), ("body:14", "ACT-V-1908", 165), ("body:26", "ACT-V-1908", 165), ("body:28", "Land Acquisition (West Pakistan Amendment) Act, 1969", 962), ("body:40", "Code of Civil Procedure", 962), ("body:45", "ACT-VI-1898", 194), ("body:53", "Code of Civil Procedure", 962), ("body:54", "ACT-V-1908", 165), ("body:54", "the Constitution", 962)]
def instr_410_defRefs : List (String × String × Nat) :=
  []
def instr_410 : Instr :=
  { code := "ACT-I-1894",
    title := "Land Acquisition Act, 1894",
    year := 1894,
    sections := instr_410_sections,
    defs := instr_410_defs,
    internalRefs := instr_410_internalRefs,
    externalRefs := instr_410_externalRefs,
    defRefs := instr_410_defRefs }
theorem instr_410_missing_sec : internalMissingSectionFaults instr_410 = [] := by decide +kernel
theorem instr_410_omitted_sec : internalOmittedSectionFaults instr_410 = [] := by decide +kernel
theorem instr_410_missing_sub : internalMissingSubFaults instr_410 = [] := by decide +kernel
theorem instr_410_omitted_sub : internalOmittedSubFaults instr_410 = [] := by decide +kernel
theorem instr_410_external : externalFaults statuteIndex statuteIndexTree instr_410 = [("body:2", "Repealing and Amending Act, 1914"), ("body:2", "Repealing Act, 1938"), ("body:3", "Indian Companies Act, 1882"), ("body:3", "(English) Companies Acts, 1862"), ("body:28", "Land Acquisition (West Pakistan Amendment) Act, 1969"), ("body:40", "Code of Civil Procedure"), ("body:53", "Code of Civil Procedure"), ("body:54", "the Constitution")] := by decide +kernel
theorem instr_410_defrefs : defRefFaults instr_410 = [] := by decide +kernel
theorem instr_410_dup_secs : duplicateSectionKeys instr_410 = [] := by decide +kernel
theorem instr_410_dup_subs : duplicateSubPaths instr_410 = [] := by decide +kernel
theorem instr_410_body_gaps : bodySectionGaps instr_410 = [] := by decide +kernel

-- ACT-XI-1952: Land Control (Karachi Division) Act, 1952
def instr_411_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"ii", .inForce⟩, ⟨"def:Authorised Officer", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:building", .inForce⟩, ⟨"iiia", .inForce⟩, ⟨"def:Commissioner", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:controlled area", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:unauthorised building", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"viii/a", .inForce⟩, ⟨"viii/b", .inForce⟩, ⟨"viii/c", .inForce⟩, ⟨"viii/d", .inForce⟩, ⟨"viii/e", .inForce⟩, ⟨"viii/f", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩]
def instr_411_defs : List String :=
  ["Authorised Officer", "building", "Commissioner", "controlled area", "prescribed", "unauthorised building"]
def instr_411_internalRefs : List InternalRef :=
  [⟨"body:6", "5", "", 4, 0, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:9", "7", "", 6, 0, "body"⟩, ⟨"body:9", "8", "", 7, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:10", "7", "", 6, 0, "body"⟩, ⟨"body:10", "8", "", 7, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:12", "5", "", 4, 0, "body"⟩, ⟨"body:13", "5", "", 4, 0, "body"⟩, ⟨"body:13", "7", "", 6, 0, "body"⟩, ⟨"body:13", "8", "", 7, 0, "body"⟩, ⟨"body:13", "11", "1", 10, 0, "body"⟩, ⟨"body:16", "5", "", 4, 0, "body"⟩, ⟨"body:16", "6", "", 5, 5, "body"⟩, ⟨"body:16", "7", "", 6, 0, "body"⟩, ⟨"body:16", "8", "", 7, 0, "body"⟩, ⟨"body:16", "9", "", 8, 2, "body"⟩, ⟨"body:16", "11", "", 10, 2, "body"⟩, ⟨"body:16", "17", "", 16, 0, "body"⟩, ⟨"body:17", "5", "", 4, 0, "body"⟩, ⟨"body:17", "6", "", 5, 5, "body"⟩, ⟨"body:17", "7", "", 6, 0, "body"⟩, ⟨"body:17", "8", "", 7, 0, "body"⟩, ⟨"body:17", "9", "", 8, 2, "body"⟩, ⟨"body:17", "11", "", 10, 2, "body"⟩, ⟨"body:23", "13", "", 12, 2, "body"⟩]
def instr_411_externalRefs : List (String × String × Nat) :=
  [("body:14", "ACT-V-1898", 164), ("body:18", "ACT-XLV-1860", 399), ("body:24", "Land Control (Capital of the Federation) Ordinance, 1952", 962)]
def instr_411_defRefs : List (String × String × Nat) :=
  []
def instr_411 : Instr :=
  { code := "ACT-XI-1952",
    title := "Land Control (Karachi Division) Act, 1952",
    year := 1952,
    sections := instr_411_sections,
    defs := instr_411_defs,
    internalRefs := instr_411_internalRefs,
    externalRefs := instr_411_externalRefs,
    defRefs := instr_411_defRefs }
theorem instr_411_missing_sec : internalMissingSectionFaults instr_411 = [] := by decide +kernel
theorem instr_411_omitted_sec : internalOmittedSectionFaults instr_411 = [] := by decide +kernel
theorem instr_411_missing_sub : internalMissingSubFaults instr_411 = [] := by decide +kernel
theorem instr_411_omitted_sub : internalOmittedSubFaults instr_411 = [] := by decide +kernel
theorem instr_411_external : externalFaults statuteIndex statuteIndexTree instr_411 = [("body:24", "Land Control (Capital of the Federation) Ordinance, 1952")] := by decide +kernel
theorem instr_411_defrefs : defRefFaults instr_411 = [] := by decide +kernel
theorem instr_411_dup_secs : duplicateSectionKeys instr_411 = [] := by decide +kernel
theorem instr_411_dup_subs : duplicateSubPaths instr_411 = [] := by decide +kernel
theorem instr_411_body_gaps : bodySectionGaps instr_411 = [] := by decide +kernel

-- ACT-XIX-1883: Land Improvement Loans Act, 1883
def instr_412_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_412_defs : List String :=
  []
def instr_412_internalRefs : List InternalRef :=
  [⟨"body:4", "10", "", 9, 8, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:7", "10", "", 9, 8, "body"⟩, ⟨"body:7", "4", "", 3, 8, "body"⟩, ⟨"body:7", "7", "1/c", 6, 3, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:12", "4", "1", 3, 0, "body"⟩, ⟨"body:12", "5", "1", 4, 0, "body"⟩, ⟨"body:12", "10", "", 9, 8, "body"⟩]
def instr_412_externalRefs : List (String × String × Nat) :=
  [("body:2", "Land Improvement Act, 1871", 962), ("body:2", "Land Improvement Act, 1871", 962)]
def instr_412_defRefs : List (String × String × Nat) :=
  []
def instr_412 : Instr :=
  { code := "ACT-XIX-1883",
    title := "Land Improvement Loans Act, 1883",
    year := 1883,
    sections := instr_412_sections,
    defs := instr_412_defs,
    internalRefs := instr_412_internalRefs,
    externalRefs := instr_412_externalRefs,
    defRefs := instr_412_defRefs }
theorem instr_412_missing_sec : internalMissingSectionFaults instr_412 = [] := by decide +kernel
theorem instr_412_omitted_sec : internalOmittedSectionFaults instr_412 = [] := by decide +kernel
theorem instr_412_missing_sub : internalMissingSubFaults instr_412 = [] := by decide +kernel
theorem instr_412_omitted_sub : internalOmittedSubFaults instr_412 = [] := by decide +kernel
theorem instr_412_external : externalFaults statuteIndex statuteIndexTree instr_412 = [("body:2", "Land Improvement Act, 1871"), ("body:2", "Land Improvement Act, 1871")] := by decide +kernel
theorem instr_412_defrefs : defRefFaults instr_412 = [] := by decide +kernel
theorem instr_412_dup_secs : duplicateSectionKeys instr_412 = [] := by decide +kernel
theorem instr_412_dup_subs : duplicateSubPaths instr_412 = [] := by decide +kernel
theorem instr_412_body_gaps : bodySectionGaps instr_412 = [] := by decide +kernel

-- ACT-II-1977: Land Reforms Act, 1977
def instr_413_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:irrigated land", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:land", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:orchard", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:owner", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:public dues", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:President", .inForce⟩, ⟨"11", .inForce⟩, ⟨"def:produce index unit", .inForce⟩, ⟨"12", .inForce⟩, ⟨"def:tenant", .inForce⟩, ⟨"12/a", .inForce⟩, ⟨"12/b", .inForce⟩, ⟨"12/c", .inForce⟩, ⟨"12/d", .inForce⟩, ⟨"13", .inForce⟩, ⟨"def:unirrigated land", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/ii/a", .inForce⟩, ⟨"1/ii/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .omitted, []⟩]
def instr_413_defs : List String :=
  ["Commission", "Government", "irrigated land", "land", "orchard", "owner", "person", "public dues", "prescribed", "President", "produce index unit", "tenant", "unirrigated land"]
def instr_413_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "2", 3, 1, "body"⟩, ⟨"body:4", "4", "2", 3, 1, "body"⟩, ⟨"body:6", "3", "", 2, 1, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:9", "3", "", 2, 1, "body"⟩, ⟨"body:9", "7", "5", 6, 4, "body"⟩, ⟨"body:9", "4", "", 3, 4, "body"⟩, ⟨"body:9", "3", "", 2, 1, "body"⟩, ⟨"body:10", "9", "", 8, 6, "body"⟩, ⟨"body:11", "9", "", 8, 6, "body"⟩, ⟨"body:13", "11", "", 10, 0, "body"⟩, ⟨"body:13", "12", "", 11, 0, "body"⟩, ⟨"body:15", "3", "", 2, 1, "body"⟩, ⟨"body:15", "9", "", 8, 6, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:15", "15", "2", 14, 2, "body"⟩, ⟨"body:16", "15", "", 14, 4, "body"⟩, ⟨"body:17", "15", "", 14, 4, "body"⟩, ⟨"body:17", "9", "", 8, 6, "body"⟩, ⟨"body:18", "27", "", 26, 1, "body"⟩, ⟨"body:31", "31", "1", 30, 0, "body"⟩, ⟨"body:33", "33", "1", 32, 0, "body"⟩, ⟨"body:33", "33", "1", 32, 0, "body"⟩]
def instr_413_externalRefs : List (String × String × Nat) :=
  [("body:2", "Land Reforms Regulation, 1972", 962), ("body:2", "Land Reforms Regulation, 1959", 962), ("body:2", "Land Reforms Regulation, 1972", 962), ("body:2", "ACT-XVII-1967", 452), ("body:23", "Land Reforms Regulation, 1972", 962), ("body:31", "Co-operative Farming Act, 1976", 962)]
def instr_413_defRefs : List (String × String × Nat) :=
  []
def instr_413 : Instr :=
  { code := "ACT-II-1977",
    title := "Land Reforms Act, 1977",
    year := 1977,
    sections := instr_413_sections,
    defs := instr_413_defs,
    internalRefs := instr_413_internalRefs,
    externalRefs := instr_413_externalRefs,
    defRefs := instr_413_defRefs }
theorem instr_413_missing_sec : internalMissingSectionFaults instr_413 = [] := by decide +kernel
theorem instr_413_omitted_sec : internalOmittedSectionFaults instr_413 = [] := by decide +kernel
theorem instr_413_missing_sub : internalMissingSubFaults instr_413 = [] := by decide +kernel
theorem instr_413_omitted_sub : internalOmittedSubFaults instr_413 = [] := by decide +kernel
theorem instr_413_external : externalFaults statuteIndex statuteIndexTree instr_413 = [("body:2", "Land Reforms Regulation, 1972"), ("body:2", "Land Reforms Regulation, 1959"), ("body:2", "Land Reforms Regulation, 1972"), ("body:23", "Land Reforms Regulation, 1972"), ("body:31", "Co-operative Farming Act, 1976")] := by decide +kernel
theorem instr_413_defrefs : defRefFaults instr_413 = [] := by decide +kernel
theorem instr_413_dup_secs : duplicateSectionKeys instr_413 = [] := by decide +kernel
theorem instr_413_dup_subs : duplicateSubPaths instr_413 = [] := by decide +kernel
theorem instr_413_body_gaps : bodySectionGaps instr_413 = [] := by decide +kernel

-- ORD-XXIX-1978: Land Reforms Regulation (Validation of Orders) Ordinance, 1978
def instr_414_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩]
def instr_414_defs : List String :=
  []
def instr_414_internalRefs : List InternalRef :=
  []
def instr_414_externalRefs : List (String × String × Nat) :=
  [("body:2", "Land Reforms Regulation 1972", 962)]
def instr_414_defRefs : List (String × String × Nat) :=
  []
def instr_414 : Instr :=
  { code := "ORD-XXIX-1978",
    title := "Land Reforms Regulation (Validation of Orders) Ordinance, 1978",
    year := 1978,
    sections := instr_414_sections,
    defs := instr_414_defs,
    internalRefs := instr_414_internalRefs,
    externalRefs := instr_414_externalRefs,
    defRefs := instr_414_defRefs }
theorem instr_414_missing_sec : internalMissingSectionFaults instr_414 = [] := by decide +kernel
theorem instr_414_omitted_sec : internalOmittedSectionFaults instr_414 = [] := by decide +kernel
theorem instr_414_missing_sub : internalMissingSubFaults instr_414 = [] := by decide +kernel
theorem instr_414_omitted_sub : internalOmittedSubFaults instr_414 = [] := by decide +kernel
theorem instr_414_external : externalFaults statuteIndex statuteIndexTree instr_414 = [("body:2", "Land Reforms Regulation 1972")] := by decide +kernel
theorem instr_414_defrefs : defRefFaults instr_414 = [] := by decide +kernel
theorem instr_414_dup_secs : duplicateSectionKeys instr_414 = [] := by decide +kernel
theorem instr_414_dup_subs : duplicateSubPaths instr_414 = [] := by decide +kernel
theorem instr_414_body_gaps : bodySectionGaps instr_414 = [] := by decide +kernel

-- ACT-VIII-1892: Lansdowne Bridge Act, 1892
def instr_415_sections : List Section :=
  [⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩]
def instr_415_defs : List String :=
  []
def instr_415_internalRefs : List InternalRef :=
  []
def instr_415_externalRefs : List (String × String × Nat) :=
  []
def instr_415_defRefs : List (String × String × Nat) :=
  []
def instr_415 : Instr :=
  { code := "ACT-VIII-1892",
    title := "Lansdowne Bridge Act, 1892",
    year := 1892,
    sections := instr_415_sections,
    defs := instr_415_defs,
    internalRefs := instr_415_internalRefs,
    externalRefs := instr_415_externalRefs,
    defRefs := instr_415_defRefs }
theorem instr_415_missing_sec : internalMissingSectionFaults instr_415 = [] := by decide +kernel
theorem instr_415_omitted_sec : internalOmittedSectionFaults instr_415 = [] := by decide +kernel
theorem instr_415_missing_sub : internalMissingSubFaults instr_415 = [] := by decide +kernel
theorem instr_415_omitted_sub : internalOmittedSubFaults instr_415 = [] := by decide +kernel
theorem instr_415_external : externalFaults statuteIndex statuteIndexTree instr_415 = [] := by decide +kernel
theorem instr_415_defrefs : defRefFaults instr_415 = [] := by decide +kernel
theorem instr_415_dup_secs : duplicateSectionKeys instr_415 = [] := by decide +kernel
theorem instr_415_dup_subs : duplicateSubPaths instr_415 = [] := by decide +kernel
theorem instr_415_body_gaps : bodySectionGaps instr_415 = [] := by decide +kernel

-- ORD-XIV-1979: Law and Justice Commission of Pakistan Ordinance, 1979
def instr_416_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:member", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"6/ii", .inForce⟩, ⟨"6/iii", .inForce⟩, ⟨"6/iv", .inForce⟩, ⟨"6/v", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "6A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "6B", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "6C", .inForce, []⟩,
   ⟨"body", "6D", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_416_defs : List String :=
  ["Chairman", "Commission", "Fund", "member"]
def instr_416_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 12, "body"⟩, ⟨"body:2", "6A", "", 6, 6, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:6B", "6A", "2/a", 6, 2, "body"⟩, ⟨"body:6B", "6", "2/a", 5, 10, "body"⟩, ⟨"body:6B", "6B", "a", 7, 0, "body"⟩, ⟨"body:6B", "6B", "b", 7, 1, "body"⟩, ⟨"body:6B", "6B", "c", 7, 2, "body"⟩, ⟨"body:6B", "6B", "d", 7, 3, "body"⟩, ⟨"body:6B", "6B", "e", 7, 4, "body"⟩, ⟨"body:6B", "6B", "f", 7, 5, "body"⟩, ⟨"body:6B", "6B", "g", 7, 6, "body"⟩]
def instr_416_externalRefs : List (String × String × Nat) :=
  [("body:7", "Pakistan Commissions of Inquiry Act, 1956", 962)]
def instr_416_defRefs : List (String × String × Nat) :=
  []
def instr_416 : Instr :=
  { code := "ORD-XIV-1979",
    title := "Law and Justice Commission of Pakistan Ordinance, 1979",
    year := 1979,
    sections := instr_416_sections,
    defs := instr_416_defs,
    internalRefs := instr_416_internalRefs,
    externalRefs := instr_416_externalRefs,
    defRefs := instr_416_defRefs }
theorem instr_416_missing_sec : internalMissingSectionFaults instr_416 = [] := by decide +kernel
theorem instr_416_omitted_sec : internalOmittedSectionFaults instr_416 = [] := by decide +kernel
theorem instr_416_missing_sub : internalMissingSubFaults instr_416 = [] := by decide +kernel
theorem instr_416_omitted_sub : internalOmittedSubFaults instr_416 = [] := by decide +kernel
theorem instr_416_external : externalFaults statuteIndex statuteIndexTree instr_416 = [("body:7", "Pakistan Commissions of Inquiry Act, 1956")] := by decide +kernel
theorem instr_416_defrefs : defRefFaults instr_416 = [] := by decide +kernel
theorem instr_416_dup_secs : duplicateSectionKeys instr_416 = [] := by decide +kernel
theorem instr_416_dup_subs : duplicateSubPaths instr_416 = [] := by decide +kernel
theorem instr_416_body_gaps : bodySectionGaps instr_416 = [] := by decide +kernel

-- ORD-XIV-1979-2: Law Commission Ordinance, 1979
def instr_417_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:member", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"6/ii", .inForce⟩, ⟨"6/iii", .inForce⟩, ⟨"6/iv", .inForce⟩, ⟨"6/v", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "6A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "6B", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "6C", .inForce, []⟩,
   ⟨"body", "6D", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_417_defs : List String :=
  ["Chairman", "Commission", "Fund", "member"]
def instr_417_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 11, "body"⟩, ⟨"body:2", "6A", "", 6, 6, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:6B", "6A", "2/a", 6, 2, "body"⟩, ⟨"body:6B", "6A", "2/a", 6, 2, "body"⟩, ⟨"body:6B", "6B", "a", 7, 0, "body"⟩, ⟨"body:6B", "6B", "b", 7, 1, "body"⟩, ⟨"body:6B", "6B", "c", 7, 2, "body"⟩, ⟨"body:6B", "6B", "d", 7, 3, "body"⟩, ⟨"body:6B", "6B", "e", 7, 4, "body"⟩, ⟨"body:6B", "6B", "f", 7, 5, "body"⟩, ⟨"body:6B", "6B", "g", 7, 6, "body"⟩]
def instr_417_externalRefs : List (String × String × Nat) :=
  [("body:7", "Pakistan Commissions of Inquiry Act, 1956", 962)]
def instr_417_defRefs : List (String × String × Nat) :=
  []
def instr_417 : Instr :=
  { code := "ORD-XIV-1979-2",
    title := "Law Commission Ordinance, 1979",
    year := 1979,
    sections := instr_417_sections,
    defs := instr_417_defs,
    internalRefs := instr_417_internalRefs,
    externalRefs := instr_417_externalRefs,
    defRefs := instr_417_defRefs }
theorem instr_417_missing_sec : internalMissingSectionFaults instr_417 = [] := by decide +kernel
theorem instr_417_omitted_sec : internalOmittedSectionFaults instr_417 = [] := by decide +kernel
theorem instr_417_missing_sub : internalMissingSubFaults instr_417 = [] := by decide +kernel
theorem instr_417_omitted_sub : internalOmittedSubFaults instr_417 = [] := by decide +kernel
theorem instr_417_external : externalFaults statuteIndex statuteIndexTree instr_417 = [("body:7", "Pakistan Commissions of Inquiry Act, 1956")] := by decide +kernel
theorem instr_417_defrefs : defRefFaults instr_417 = [] := by decide +kernel
theorem instr_417_dup_secs : duplicateSectionKeys instr_417 = [] := by decide +kernel
theorem instr_417_dup_subs : duplicateSubPaths instr_417 = [] := by decide +kernel
theorem instr_417_body_gaps : bodySectionGaps instr_417 = [] := by decide +kernel

-- ORD-XII-1972: Law Reforms Ordinance, 1972
def instr_418_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"sch1", "2A", .inForce, []⟩,
   ⟨"sch1", "407", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "9", .inForce, [⟨"i", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"sch1", "10", .inForce, []⟩,
   ⟨"sch1", "22A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩]⟩,
   ⟨"sch1", "22B", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩]⟩,
   ⟨"sch1", "11", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "12", .inForce, []⟩,
   ⟨"sch1", "13", .inForce, []⟩,
   ⟨"sch1", "15", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "18", .inForce, []⟩,
   ⟨"sch1", "19", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "20", .inForce, []⟩,
   ⟨"sch1", "21", .inForce, []⟩,
   ⟨"sch1", "22", .inForce, [⟨"i", .inForce⟩, ⟨"1", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "23", .inForce, []⟩,
   ⟨"sch1", "25", .inForce, []⟩,
   ⟨"sch1", "26", .inForce, []⟩,
   ⟨"sch1", "27", .inForce, []⟩,
   ⟨"sch1", "28", .inForce, []⟩,
   ⟨"sch1", "29", .inForce, []⟩,
   ⟨"sch1", "30", .inForce, []⟩,
   ⟨"sch1", "31", .inForce, []⟩,
   ⟨"sch1", "32", .inForce, []⟩,
   ⟨"sch1", "33", .inForce, []⟩,
   ⟨"sch1", "34", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "35", .inForce, []⟩,
   ⟨"sch1", "36", .inForce, [⟨"i", .inForce⟩, ⟨"i/a", .inForce⟩, ⟨"i/b", .inForce⟩, ⟨"i/c", .inForce⟩, ⟨"i/d", .inForce⟩, ⟨"i/e", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "37", .inForce, []⟩,
   ⟨"sch1", "38", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"sch1", "39", .inForce, []⟩,
   ⟨"sch1", "40", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "41", .inForce, [⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "42", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "43", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "44", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "45", .inForce, []⟩,
   ⟨"sch1", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "47", .inForce, []⟩,
   ⟨"sch1", "48", .inForce, []⟩,
   ⟨"sch1", "49", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "50", .inForce, []⟩,
   ⟨"sch1", "51", .inForce, []⟩,
   ⟨"sch1", "52", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "53", .inForce, []⟩,
   ⟨"sch1", "54", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "55", .inForce, []⟩,
   ⟨"sch1", "56", .inForce, []⟩,
   ⟨"sch1", "57", .inForce, []⟩,
   ⟨"sch1", "58", .inForce, []⟩,
   ⟨"sch1", "58A", .inForce, []⟩,
   ⟨"sch1", "59", .inForce, []⟩,
   ⟨"sch1", "60", .inForce, [⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "61", .inForce, [⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "62", .inForce, []⟩,
   ⟨"sch1", "63", .inForce, [⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "64", .inForce, []⟩,
   ⟨"sch1", "65", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "66", .inForce, []⟩,
   ⟨"sch1", "67", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "69", .inForce, []⟩,
   ⟨"sch1", "70", .inForce, [⟨"1", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "70A", .inForce, []⟩,
   ⟨"sch1", "71", .inForce, []⟩,
   ⟨"sch1", "71A", .inForce, []⟩,
   ⟨"sch1", "72", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "73", .inForce, []⟩,
   ⟨"sch1", "74", .inForce, []⟩,
   ⟨"sch1", "75", .inForce, []⟩,
   ⟨"sch1", "77", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "78", .inForce, []⟩,
   ⟨"sch1", "192", .inForce, []⟩,
   ⟨"sch1", "79", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "79A", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "79B", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "80", .inForce, []⟩,
   ⟨"sch1", "81", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "82", .inForce, []⟩,
   ⟨"sch1", "83", .inForce, []⟩,
   ⟨"sch1", "84", .inForce, []⟩,
   ⟨"sch1", "85", .inForce, []⟩,
   ⟨"sch1", "85A", .inForce, []⟩,
   ⟨"sch1", "85B", .inForce, []⟩,
   ⟨"sch1", "86", .inForce, []⟩,
   ⟨"sch1", "87", .inForce, []⟩,
   ⟨"sch1", "88", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"sch1", "89", .inForce, []⟩,
   ⟨"sch1", "90", .inForce, []⟩,
   ⟨"sch1", "91", .inForce, [⟨"i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "92", .inForce, []⟩,
   ⟨"sch1", "93", .inForce, []⟩,
   ⟨"sch1", "94", .inForce, []⟩,
   ⟨"sch1", "95", .inForce, []⟩,
   ⟨"sch1", "95A", .inForce, []⟩,
   ⟨"sch1", "96", .inForce, []⟩,
   ⟨"sch1", "97", .inForce, []⟩,
   ⟨"sch1", "98", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"sch1", "99", .inForce, []⟩]
def instr_418_sections_1 : List Section :=
  [⟨"sch1", "100", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"sch1", "101", .inForce, []⟩,
   ⟨"sch1", "102", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch1", "103", .inForce, []⟩,
   ⟨"sch1", "104", .inForce, []⟩,
   ⟨"sch1", "265A", .inForce, []⟩,
   ⟨"sch1", "265B", .inForce, []⟩,
   ⟨"sch1", "265C", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"sch1", "265D", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "265E", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "265F", .inForce, []⟩,
   ⟨"sch1", "265G", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch1", "265H", .inForce, []⟩,
   ⟨"sch1", "265I", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "265L", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "265M", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "265N", .inForce, []⟩,
   ⟨"sch1", "265O", .inForce, []⟩,
   ⟨"sch1", "265P", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "105", .inForce, []⟩,
   ⟨"sch1", "107", .inForce, []⟩,
   ⟨"sch1", "338", .inForce, []⟩,
   ⟨"sch1", "108", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "109", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"2/c/iii", .inForce⟩]⟩,
   ⟨"sch1", "110", .inForce, []⟩,
   ⟨"sch1", "111", .inForce, []⟩,
   ⟨"sch1", "112", .inForce, [⟨"ii", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/iii", .inForce⟩]⟩,
   ⟨"sch1", "113", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "114", .inForce, []⟩,
   ⟨"sch1", "115", .inForce, [⟨"i", .inForce⟩, ⟨"i/a", .inForce⟩, ⟨"i/b", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "116", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "117", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "118", .inForce, []⟩,
   ⟨"sch1", "119", .inForce, []⟩,
   ⟨"sch1", "120", .inForce, []⟩,
   ⟨"sch1", "121", .inForce, []⟩,
   ⟨"sch1", "122", .inForce, []⟩,
   ⟨"sch1", "124", .inForce, [⟨"i", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "125", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "126", .inForce, []⟩,
   ⟨"sch1", "128", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "382B", .inForce, []⟩,
   ⟨"sch1", "382C", .inForce, []⟩,
   ⟨"sch1", "129", .inForce, [⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "130", .inForce, []⟩,
   ⟨"sch1", "137", .inForce, []⟩,
   ⟨"sch1", "139", .inForce, []⟩,
   ⟨"sch1", "139A", .inForce, []⟩,
   ⟨"sch1", "140", .inForce, []⟩,
   ⟨"sch1", "141", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iii/a", .inForce⟩]⟩,
   ⟨"sch1", "142", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "143", .inForce, []⟩,
   ⟨"sch1", "144", .inForce, [⟨"1", .inForce⟩, ⟨"4", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "145", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "146", .inForce, []⟩,
   ⟨"sch1", "147", .inForce, [⟨"i", .inForce⟩, ⟨"i/a", .inForce⟩, ⟨"i/b", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "148", .inForce, [⟨"i", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1A/a", .inForce⟩, ⟨"1A/b", .inForce⟩, ⟨"1A/c", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "149", .inForce, []⟩,
   ⟨"sch1", "150", .inForce, [⟨"i", .inForce⟩, ⟨"i/a", .inForce⟩, ⟨"i/b", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "150A", .inForce, []⟩,
   ⟨"sch1", "151", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "152", .inForce, []⟩,
   ⟨"sch1", "152A", .inForce, []⟩,
   ⟨"sch1", "152B", .inForce, []⟩,
   ⟨"sch1", "153", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"sch1", "154", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "155", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch1", "156", .inForce, []⟩,
   ⟨"sch1", "157", .inForce, [⟨"1", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "476A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "158", .inForce, []⟩,
   ⟨"sch1", "159", .inForce, []⟩,
   ⟨"sch1", "160", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "161", .inForce, []⟩,
   ⟨"sch1", "162", .inForce, []⟩,
   ⟨"sch1", "164", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"sch1", "165", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "165A", .inForce, []⟩,
   ⟨"sch1", "166", .inForce, []⟩,
   ⟨"sch1", "167", .inForce, []⟩,
   ⟨"sch1", "510", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "168", .inForce, [⟨"i", .inForce⟩]⟩,
   ⟨"sch1", "169", .inForce, []⟩,
   ⟨"sch1", "170", .inForce, []⟩,
   ⟨"sch1", "171", .inForce, []⟩,
   ⟨"sch1", "172", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"8", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"sch1", "173", .inForce, [⟨"i", .inForce⟩, ⟨"1C", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"sch1", "174", .inForce, []⟩,
   ⟨"sch1", "175", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"sch1", "176", .inForce, []⟩,
   ⟨"sch1", "177", .inForce, []⟩,
   ⟨"sch1", "178", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "179", .inForce, [⟨"i", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "180", .inForce, []⟩,
   ⟨"sch1", "181", .inForce, []⟩,
   ⟨"sch1", "182", .inForce, []⟩,
   ⟨"sch1", "183", .inForce, []⟩,
   ⟨"sch1", "184", .inForce, [⟨"i", .inForce⟩, ⟨"1", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "185", .inForce, []⟩,
   ⟨"sch1", "187", .inForce, []⟩,
   ⟨"sch1", "189", .inForce, []⟩,
   ⟨"sch1", "190", .inForce, []⟩,
   ⟨"sch1", "191", .inForce, []⟩,
   ⟨"sch1", "192", .inForce, []⟩,
   ⟨"sch1", "193", .inForce, []⟩,
   ⟨"sch1", "194", .inForce, []⟩,
   ⟨"sch1", "195", .inForce, []⟩,
   ⟨"sch1", "196", .inForce, []⟩,
   ⟨"sch1", "197", .inForce, []⟩]
def instr_418_sections_2 : List Section :=
  [⟨"sch1", "197A", .inForce, []⟩,
   ⟨"sch1", "198", .inForce, []⟩,
   ⟨"sch1", "199", .inForce, []⟩,
   ⟨"sch1", "200", .inForce, []⟩,
   ⟨"sch1", "201", .inForce, []⟩,
   ⟨"sch1", "201A", .inForce, []⟩,
   ⟨"sch1", "202", .inForce, []⟩,
   ⟨"sch1", "203", .inForce, []⟩,
   ⟨"sch1", "205", .inForce, []⟩,
   ⟨"sch1", "206", .inForce, []⟩,
   ⟨"sch1", "207", .inForce, []⟩,
   ⟨"sch1", "208", .inForce, []⟩,
   ⟨"sch1", "209", .inForce, []⟩,
   ⟨"sch1", "210", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vi/d", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"vii/a", .inForce⟩, ⟨"vii/b", .inForce⟩, ⟨"vii/c", .inForce⟩, ⟨"vii/d", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩]⟩,
   ⟨"sch1", "211", .inForce, [⟨"i", .inForce⟩, ⟨"i/a", .inForce⟩, ⟨"i/b", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch1", "212", .inForce, []⟩,
   ⟨"sch1", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"sch1", "partI/1", .inForce, []⟩,
   ⟨"sch1", "partI/2", .inForce, []⟩,
   ⟨"sch1", "partI/3", .inForce, []⟩,
   ⟨"sch1", "partI/4", .inForce, []⟩,
   ⟨"sch1", "partI/5", .inForce, []⟩,
   ⟨"sch1", "partI/6", .inForce, []⟩,
   ⟨"sch1", "partI/7", .inForce, []⟩,
   ⟨"sch1", "partI/8", .inForce, []⟩,
   ⟨"sch1", "partI/1", .inForce, []⟩,
   ⟨"sch1", "partI/2", .inForce, []⟩,
   ⟨"sch1", "partI/3", .inForce, []⟩,
   ⟨"sch1", "partI/4", .inForce, []⟩,
   ⟨"sch1", "partI/5", .inForce, []⟩,
   ⟨"sch1", "partI/1", .inForce, []⟩,
   ⟨"sch1", "partI/2", .inForce, []⟩,
   ⟨"sch1", "partII", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"213", .inForce⟩]⟩,
   ⟨"sch1", "partII/1", .inForce, []⟩,
   ⟨"sch1", "partII/2", .inForce, []⟩,
   ⟨"sch1", "partII/3", .inForce, []⟩,
   ⟨"sch1", "partII/4", .inForce, []⟩,
   ⟨"sch1", "partII/5", .inForce, []⟩,
   ⟨"sch1", "partII/1", .inForce, []⟩,
   ⟨"sch1", "partII/2", .inForce, []⟩,
   ⟨"sch1", "partII/3", .inForce, []⟩,
   ⟨"sch1", "partII/213", .inForce, []⟩]
def instr_418_sections : List Section :=
  instr_418_sections_0 ++ (instr_418_sections_1 ++ (instr_418_sections_2))
def instr_418_defs : List String :=
  []
def instr_418_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "2", 2, 1, "body"⟩, ⟨"body:4", "3", "", 2, 7, "body"⟩]
def instr_418_externalRefs : List (String × String × Nat) :=
  [("body:1", "ACT-V-1898", 164), ("body:3", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:3", "ACT-V-1908", 165), ("body:3", "Law Reforms (Amendment) Ordinance, 1972", 962), ("body:4", "Law Reforms (Amend- ment) Act, 1972", 962), ("body:5", "ACT-V-1898", 164), ("body:5", "Law Reforms (Amendment) Ordinance, 1976", 962), ("sch1:11", "ACT-XLV-1860", 399), ("sch1:22", "ACT-XLV-1860", 399), ("sch1:37", "West Pakistan Press and Publications Ordinance, 1963", 962), ("sch1:43", "Press and Registration of Books Act, 1867", 962), ("sch1:61", "ACT-XLV-1860", 399), ("sch1:61", "ACT-XLV-1860", 399), ("sch1:77", "ACT-XLV-1860", 399), ("sch1:265I", "Evidence Act, 1872", 962), ("sch1:124", "ACT-XLV-1860", 399), ("sch1:178", "ACT-V-1908", 165), ("sch1:178", "ACT-V-1908", 165), ("sch1:179", "Code of Criminal Procedure (West Pakistan Amendment) Act, 1963", 962), ("sch1:partI/1", "ACT-XLV-1860", 399)]
def instr_418_defRefs : List (String × String × Nat) :=
  []
def instr_418 : Instr :=
  { code := "ORD-XII-1972",
    title := "Law Reforms Ordinance, 1972",
    year := 1972,
    sections := instr_418_sections,
    defs := instr_418_defs,
    internalRefs := instr_418_internalRefs,
    externalRefs := instr_418_externalRefs,
    defRefs := instr_418_defRefs }
theorem instr_418_missing_sec : internalMissingSectionFaults instr_418 = [] := by decide +kernel
theorem instr_418_omitted_sec : internalOmittedSectionFaults instr_418 = [] := by decide +kernel
theorem instr_418_missing_sub : internalMissingSubFaults instr_418 = [] := by decide +kernel
theorem instr_418_omitted_sub : internalOmittedSubFaults instr_418 = [] := by decide +kernel
theorem instr_418_external : externalFaults statuteIndex statuteIndexTree instr_418 = [("body:3", "the Constitution of the Islamic Republic of Pakistan"), ("body:3", "Law Reforms (Amendment) Ordinance, 1972"), ("body:4", "Law Reforms (Amend- ment) Act, 1972"), ("body:5", "Law Reforms (Amendment) Ordinance, 1976"), ("sch1:37", "West Pakistan Press and Publications Ordinance, 1963"), ("sch1:43", "Press and Registration of Books Act, 1867"), ("sch1:265I", "Evidence Act, 1872"), ("sch1:179", "Code of Criminal Procedure (West Pakistan Amendment) Act, 1963")] := by decide +kernel
theorem instr_418_defrefs : defRefFaults instr_418 = [] := by decide +kernel
theorem instr_418_dup_secs : duplicateSectionKeys instr_418 = ["sch1:6", "sch1:192", "sch1:partI/1", "sch1:partI/2", "sch1:partI/3", "sch1:partI/4", "sch1:partI/5", "sch1:partI/1", "sch1:partI/2", "sch1:partII/1", "sch1:partII/2", "sch1:partII/3"] := by decide +kernel
def instr_418_dup_subs_expected_0 : List (String × String) := [("sch1:6", "1"), ("sch1:6", "2"), ("sch1:6", "1"), ("sch1:6", "2"), ("sch1:6", "3"), ("sch1:6", "4")]
theorem instr_418_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_418_sections_0, [], [], [], []⟩ = instr_418_dup_subs_expected_0 := by decide +kernel
def instr_418_dup_subs_expected_1 : List (String × String) := [("sch1:144", "4")]
theorem instr_418_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_418_sections_1, [], [], [], []⟩ = instr_418_dup_subs_expected_1 := by decide +kernel
def instr_418_dup_subs_expected_2 : List (String × String) := []
theorem instr_418_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_418_sections_2, [], [], [], []⟩ = instr_418_dup_subs_expected_2 := by decide +kernel
theorem instr_418_dup_subs : duplicateSubPaths instr_418 = instr_418_dup_subs_expected_0 ++ (instr_418_dup_subs_expected_1 ++ (instr_418_dup_subs_expected_2)) := ((splitDupSub instr_418_sections_0 (instr_418_sections_1 ++ (instr_418_sections_2))).trans (appEq instr_418_dup_subs_0 ((splitDupSub instr_418_sections_1 (instr_418_sections_2)).trans (appEq instr_418_dup_subs_1 instr_418_dup_subs_2))))
theorem instr_418_body_gaps : bodySectionGaps instr_418 = [] := by decide +kernel

-- ACT-XVIII-1875: Law Reports Act, 1875
def instr_419_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩]
def instr_419_defs : List String :=
  []
def instr_419_internalRefs : List InternalRef :=
  [⟨"body:6", "5", "", 4, 1, "body"⟩, ⟨"body:7", "6", "", 5, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩]
def instr_419_externalRefs : List (String × String × Nat) :=
  []
def instr_419_defRefs : List (String × String × Nat) :=
  []
def instr_419 : Instr :=
  { code := "ACT-XVIII-1875",
    title := "Law Reports Act, 1875",
    year := 1875,
    sections := instr_419_sections,
    defs := instr_419_defs,
    internalRefs := instr_419_internalRefs,
    externalRefs := instr_419_externalRefs,
    defRefs := instr_419_defRefs }
theorem instr_419_missing_sec : internalMissingSectionFaults instr_419 = [] := by decide +kernel
theorem instr_419_omitted_sec : internalOmittedSectionFaults instr_419 = [] := by decide +kernel
theorem instr_419_missing_sub : internalMissingSubFaults instr_419 = [] := by decide +kernel
theorem instr_419_omitted_sub : internalOmittedSubFaults instr_419 = [] := by decide +kernel
theorem instr_419_external : externalFaults statuteIndex statuteIndexTree instr_419 = [] := by decide +kernel
theorem instr_419_defrefs : defRefFaults instr_419 = [] := by decide +kernel
theorem instr_419_dup_secs : duplicateSectionKeys instr_419 = [] := by decide +kernel
theorem instr_419_dup_subs : duplicateSubPaths instr_419 = [] := by decide +kernel
theorem instr_419_body_gaps : bodySectionGaps instr_419 = [] := by decide +kernel

-- ACT-XV-1874: Laws Local Extent Act, 1874
def instr_420_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, [⟨"def:Scheduled Districts", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .omitted, []⟩,
   ⟨"body", "5", .omitted, []⟩,
   ⟨"body", "6", .omitted, []⟩,
   ⟨"body", "7", .omitted, []⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "9", .repealed, []⟩,
   ⟨"sch6", "partI", .inForce, []⟩,
   ⟨"sch6", "partII", .inForce, []⟩,
   ⟨"sch6", "partIII", .inForce, []⟩]
def instr_420_defs : List String :=
  ["Scheduled Districts"]
def instr_420_internalRefs : List InternalRef :=
  []
def instr_420_externalRefs : List (String × String × Nat) :=
  []
def instr_420_defRefs : List (String × String × Nat) :=
  []
def instr_420 : Instr :=
  { code := "ACT-XV-1874",
    title := "Laws Local Extent Act, 1874",
    year := 1874,
    sections := instr_420_sections,
    defs := instr_420_defs,
    internalRefs := instr_420_internalRefs,
    externalRefs := instr_420_externalRefs,
    defRefs := instr_420_defRefs }
theorem instr_420_missing_sec : internalMissingSectionFaults instr_420 = [] := by decide +kernel
theorem instr_420_omitted_sec : internalOmittedSectionFaults instr_420 = [] := by decide +kernel
theorem instr_420_missing_sub : internalMissingSubFaults instr_420 = [] := by decide +kernel
theorem instr_420_omitted_sub : internalOmittedSubFaults instr_420 = [] := by decide +kernel
theorem instr_420_external : externalFaults statuteIndex statuteIndexTree instr_420 = [] := by decide +kernel
theorem instr_420_defrefs : defRefFaults instr_420 = [] := by decide +kernel
theorem instr_420_dup_secs : duplicateSectionKeys instr_420 = [] := by decide +kernel
theorem instr_420_dup_subs : duplicateSubPaths instr_420 = [] := by decide +kernel
theorem instr_420_body_gaps : bodySectionGaps instr_420 = [] := by decide +kernel

-- ACT-XII-2023: Lawyers Welfare and Protection Act, 2023
def instr_421_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:act of violence", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/a/v", .inForce⟩, ⟨"1/a/vi", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩]
def instr_421_defs : List String :=
  ["act of violence", "Code", "Court", "Government"]
def instr_421_internalRefs : List InternalRef :=
  [⟨"body:2", "5", "", 4, 1, "body"⟩, ⟨"body:3", "2", "1/a/ii", 1, 4, "body"⟩, ⟨"body:9", "2", "", 1, 20, "body"⟩, ⟨"body:9", "9", "a", 8, 0, "body"⟩]
def instr_421_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXV-1973", 638), ("body:2", "ACT-XXXV-1973", 638), ("body:2", "ACT-V-1898", 164), ("body:2", "PO-X-1984", 961), ("body:2", "ACT-XXXV-1973", 638), ("body:2", "ACT-XLV-1860", 399)]
def instr_421_defRefs : List (String × String × Nat) :=
  []
def instr_421 : Instr :=
  { code := "ACT-XII-2023",
    title := "Lawyers Welfare and Protection Act, 2023",
    year := 2023,
    sections := instr_421_sections,
    defs := instr_421_defs,
    internalRefs := instr_421_internalRefs,
    externalRefs := instr_421_externalRefs,
    defRefs := instr_421_defRefs }
theorem instr_421_missing_sec : internalMissingSectionFaults instr_421 = [] := by decide +kernel
theorem instr_421_omitted_sec : internalOmittedSectionFaults instr_421 = [] := by decide +kernel
theorem instr_421_missing_sub : internalMissingSubFaults instr_421 = [] := by decide +kernel
theorem instr_421_omitted_sub : internalOmittedSubFaults instr_421 = [] := by decide +kernel
theorem instr_421_external : externalFaults statuteIndex statuteIndexTree instr_421 = [] := by decide +kernel
theorem instr_421_defrefs : defRefFaults instr_421 = [] := by decide +kernel
theorem instr_421_dup_secs : duplicateSectionKeys instr_421 = [] := by decide +kernel
theorem instr_421_dup_subs : duplicateSubPaths instr_421 = [] := by decide +kernel
theorem instr_421_body_gaps : bodySectionGaps instr_421 = [] := by decide +kernel

-- ACT-XVI-2020: Legal Aid and Justice Authority Act, 2020
def instr_422_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:applicant", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:Director-General", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:Free Representation Unit", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:legal aid", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:panel", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:Secretary", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:volunteer", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_422_defs : List String :=
  ["applicant", "Authority", "Board", "Chairperson", "Court", "Director-General", "Free Representation Unit", "Government", "legal aid", "member", "panel", "prescribed", "rules", "Secretary", "volunteer"]
def instr_422_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 2, "body"⟩, ⟨"body:2", "4", "", 3, 3, "body"⟩, ⟨"body:2", "11", "", 10, 4, "body"⟩, ⟨"body:8", "11", "2", 10, 2, "body"⟩, ⟨"body:9", "9", "2", 8, 1, "body"⟩, ⟨"body:9", "9", "6", 8, 5, "body"⟩]
def instr_422_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:2", "ACT-XXXV-1973", 638), ("body:15", "ACT-XLV-1860", 399), ("body:26", "Women in Distress and Detention Fund Act, 1996", 962)]
def instr_422_defRefs : List (String × String × Nat) :=
  []
def instr_422 : Instr :=
  { code := "ACT-XVI-2020",
    title := "Legal Aid and Justice Authority Act, 2020",
    year := 2020,
    sections := instr_422_sections,
    defs := instr_422_defs,
    internalRefs := instr_422_internalRefs,
    externalRefs := instr_422_externalRefs,
    defRefs := instr_422_defRefs }
theorem instr_422_missing_sec : internalMissingSectionFaults instr_422 = [] := by decide +kernel
theorem instr_422_omitted_sec : internalOmittedSectionFaults instr_422 = [] := by decide +kernel
theorem instr_422_missing_sub : internalMissingSubFaults instr_422 = [] := by decide +kernel
theorem instr_422_omitted_sub : internalOmittedSubFaults instr_422 = [] := by decide +kernel
theorem instr_422_external : externalFaults statuteIndex statuteIndexTree instr_422 = [("body:26", "Women in Distress and Detention Fund Act, 1996")] := by decide +kernel
theorem instr_422_defrefs : defRefFaults instr_422 = [] := by decide +kernel
theorem instr_422_dup_secs : duplicateSectionKeys instr_422 = [] := by decide +kernel
theorem instr_422_dup_subs : duplicateSubPaths instr_422 = [] := by decide +kernel
theorem instr_422_body_gaps : bodySectionGaps instr_422 = [] := by decide +kernel

-- ACT-XXI-1926: Legal Practitioners (Fees) Act, 1926
def instr_423_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Legal practitioner", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩]
def instr_423_defs : List String :=
  ["Legal practitioner"]
def instr_423_internalRefs : List InternalRef :=
  []
def instr_423_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXV-1973", 638)]
def instr_423_defRefs : List (String × String × Nat) :=
  []
def instr_423 : Instr :=
  { code := "ACT-XXI-1926",
    title := "Legal Practitioners (Fees) Act, 1926",
    year := 1926,
    sections := instr_423_sections,
    defs := instr_423_defs,
    internalRefs := instr_423_internalRefs,
    externalRefs := instr_423_externalRefs,
    defRefs := instr_423_defRefs }
theorem instr_423_missing_sec : internalMissingSectionFaults instr_423 = [] := by decide +kernel
theorem instr_423_omitted_sec : internalOmittedSectionFaults instr_423 = [] := by decide +kernel
theorem instr_423_missing_sub : internalMissingSubFaults instr_423 = [] := by decide +kernel
theorem instr_423_omitted_sub : internalOmittedSubFaults instr_423 = [] := by decide +kernel
theorem instr_423_external : externalFaults statuteIndex statuteIndexTree instr_423 = [] := by decide +kernel
theorem instr_423_defrefs : defRefFaults instr_423 = [] := by decide +kernel
theorem instr_423_dup_secs : duplicateSectionKeys instr_423 = [] := by decide +kernel
theorem instr_423_dup_subs : duplicateSubPaths instr_423 = [] := by decide +kernel
theorem instr_423_body_gaps : bodySectionGaps instr_423 = [] := by decide +kernel

end PkLaw.Gen
