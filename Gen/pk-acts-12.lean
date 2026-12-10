-- shard-weight: 79345 heavy=false
-- Generated shard pk-acts-12 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-XIV-1975, ACT-XIII-1975, ORD-XI-1983, ACT-XII-1966, ACT-XVI-1863, ACT-VIII-1967, ACT-XXXII-1975, ORD-IX-1979, ORD-XLVI-1981, ACT-VI-1908, ACT-IV-1884, ACT-V-2004, ACT-VI-1999, ORD-IV-1980, ACT-XXII-2022, ACT-XXI-1972, ORD-LI-1960, ACT-XXV-1934, ACT-XIII-1855, ACT-LXVIII-1975, ACT-IV-2007, ACT-IV-2007-2, PO-3-2025, ACT-II-2014, ACT-II-1969, PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026, ACT-IV-2020, ORD-LIV-1965, ACT-VIII-1975, ACT-XXVIII-1997, ACT-LXII-1975, ACT-XIV-2013, ACT-LXV-2023, ACT-XXXIV-2021, ORD-XLV-1977, ACT-X-1976, ORD-CXX-2002, ORD-CXIX-2002, ACT-IV-2024, ACT-LXXVII-1976, ACT-XVII-1878, ORD-XXV-2001, ORD-XLVI-2001, ACT-XXXI-2016, ACT-VI-2005, ACT-IV-1897, ORD-XXIX-1977, ORD-XXVII-1978, ACT-XXX-2018, ACT-LXXIX-1975, ORD-L-2001, ACT-XXII-1972, ACT-IV-1998, ACT-VII-1947, ACT-XXXV-2022, ACT-XLII-1976, ACT-XXXI-1946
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

-- ACT-XIV-1975: Evacuee Property and Displaced Persons Laws (Repeal) Act, 1975
def instr_224_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .omitted, []⟩]
def instr_224_defs : List String :=
  []
def instr_224_internalRefs : List InternalRef :=
  [⟨"body:3", "2", "3", 1, 9, "body"⟩]
def instr_224_externalRefs : List (String × String × Nat) :=
  [("body:2", "Registration of Claims (Displaced Persons) Act, 1956", 962), ("body:2", "Pakistan Rehabilitation Act, 1956", 962), ("body:2", "Pakistan (Administration of Evacuee Property) Act, 1957", 962), ("body:2", "Displaced Persons (Compensation and Rehabilitation) Act, 1958", 962), ("body:2", "Displaced Persons (Land Settlement) Act, 1958", 962), ("body:2", "Scrutiny of Claims (Evacuee Property) Regulation, 1961", 962), ("body:2", "Price of Evacuee Property and Public Dues (Recovery) Regulation, 1971", 962), ("body:3", "Land Reforms Regulation, 1972", 962), ("body:3", "Land Reforms Regulation, 1972", 962)]
def instr_224_defRefs : List (String × String × Nat) :=
  []
def instr_224 : Instr :=
  { code := "ACT-XIV-1975",
    title := "Evacuee Property and Displaced Persons Laws (Repeal) Act, 1975",
    year := 1975,
    sections := instr_224_sections,
    defs := instr_224_defs,
    internalRefs := instr_224_internalRefs,
    externalRefs := instr_224_externalRefs,
    defRefs := instr_224_defRefs }
theorem instr_224_missing_sec : internalMissingSectionFaults instr_224 = [] := by decide +kernel
theorem instr_224_omitted_sec : internalOmittedSectionFaults instr_224 = [] := by decide +kernel
theorem instr_224_missing_sub : internalMissingSubFaults instr_224 = [] := by decide +kernel
theorem instr_224_omitted_sub : internalOmittedSubFaults instr_224 = [] := by decide +kernel
theorem instr_224_external : externalFaults statuteIndex statuteIndexTree instr_224 = [("body:2", "Registration of Claims (Displaced Persons) Act, 1956"), ("body:2", "Pakistan Rehabilitation Act, 1956"), ("body:2", "Pakistan (Administration of Evacuee Property) Act, 1957"), ("body:2", "Displaced Persons (Compensation and Rehabilitation) Act, 1958"), ("body:2", "Displaced Persons (Land Settlement) Act, 1958"), ("body:2", "Scrutiny of Claims (Evacuee Property) Regulation, 1961"), ("body:2", "Price of Evacuee Property and Public Dues (Recovery) Regulation, 1971"), ("body:3", "Land Reforms Regulation, 1972"), ("body:3", "Land Reforms Regulation, 1972")] := by decide +kernel
theorem instr_224_defrefs : defRefFaults instr_224 = [] := by decide +kernel
theorem instr_224_dup_secs : duplicateSectionKeys instr_224 = [] := by decide +kernel
theorem instr_224_dup_subs : duplicateSubPaths instr_224 = [] := by decide +kernel
theorem instr_224_body_gaps : bodySectionGaps instr_224 = [] := by decide +kernel

-- ACT-XIII-1975: Evacuee Trust Properties (Management and Disposal) Act, 1975
def instr_225_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Act", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:public dues", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:rural area", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:scheme", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:Secretary", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:urban area", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/i", .inForce⟩, ⟨"7/ii", .inForce⟩, ⟨"7/iii", .inForce⟩, ⟨"7/iv", .inForce⟩, ⟨"7/v", .inForce⟩, ⟨"7/vi", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .omitted, []⟩]
def instr_225_defs : List String :=
  ["Act", "Board", "Chairman", "member", "public dues", "regulations", "rules", "rural area", "scheme", "Secretary", "urban area"]
def instr_225_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 13, "body"⟩, ⟨"body:3", "3", "6", 2, 5, "body"⟩, ⟨"body:3", "3", "7", 2, 6, "body"⟩, ⟨"body:7", "8", "", 7, 4, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "2", 7, 1, "body"⟩, ⟨"body:8", "8", "2", 7, 1, "body"⟩, ⟨"body:8", "8", "3", 7, 2, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "2", 9, 3, "body"⟩, ⟨"body:10", "10", "3", 9, 4, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:19", "16", "", 15, 2, "body"⟩, ⟨"body:19", "17", "", 16, 1, "body"⟩, ⟨"body:20", "16", "", 15, 2, "body"⟩, ⟨"body:26", "16", "", 15, 2, "body"⟩, ⟨"body:26", "17", "", 16, 1, "body"⟩, ⟨"body:26", "26", "3", 25, 2, "body"⟩]
def instr_225_externalRefs : List (String × String × Nat) :=
  [("body:2", "Displaced Persons (Compensation and Rehabilitation) Act, 1958", 962), ("body:2", "Disabled Persons (Land Settlement) Act, 1958", 962), ("body:2", "Registration of Claims (Displaced Persons) Act, 1956", 962), ("body:2", "Pakistan Rehabilitation Act, 1956", 962), ("body:2", "Pakistan Administration of Evacuee Property Act, 1957", 962), ("body:2", "Displaced Persons (Compensation and Rehabilitation) Act, 1958", 962), ("body:2", "Displaced Persons (Land Settlement) Act, 1958", 962), ("body:13", "ACT-XLV-1860", 399), ("body:19", "ACT-IX-1908", 106), ("body:19", "ACT-IX-1908", 106), ("body:21", "ACT-V-1908", 165), ("body:21", "ACT-V-1898", 164), ("body:21", "ACT-V-1898", 164), ("body:21", "ACT-XLV-1860", 399), ("body:21", "ACT-XLV-1860", 399)]
def instr_225_defRefs : List (String × String × Nat) :=
  []
def instr_225 : Instr :=
  { code := "ACT-XIII-1975",
    title := "Evacuee Trust Properties (Management and Disposal) Act, 1975",
    year := 1975,
    sections := instr_225_sections,
    defs := instr_225_defs,
    internalRefs := instr_225_internalRefs,
    externalRefs := instr_225_externalRefs,
    defRefs := instr_225_defRefs }
theorem instr_225_missing_sec : internalMissingSectionFaults instr_225 = [] := by decide +kernel
theorem instr_225_omitted_sec : internalOmittedSectionFaults instr_225 = [] := by decide +kernel
theorem instr_225_missing_sub : internalMissingSubFaults instr_225 = [] := by decide +kernel
theorem instr_225_omitted_sub : internalOmittedSubFaults instr_225 = [] := by decide +kernel
theorem instr_225_external : externalFaults statuteIndex statuteIndexTree instr_225 = [("body:2", "Displaced Persons (Compensation and Rehabilitation) Act, 1958"), ("body:2", "Disabled Persons (Land Settlement) Act, 1958"), ("body:2", "Registration of Claims (Displaced Persons) Act, 1956"), ("body:2", "Pakistan Rehabilitation Act, 1956"), ("body:2", "Pakistan Administration of Evacuee Property Act, 1957"), ("body:2", "Displaced Persons (Compensation and Rehabilitation) Act, 1958"), ("body:2", "Displaced Persons (Land Settlement) Act, 1958")] := by decide +kernel
theorem instr_225_defrefs : defRefFaults instr_225 = [] := by decide +kernel
theorem instr_225_dup_secs : duplicateSectionKeys instr_225 = [] := by decide +kernel
theorem instr_225_dup_subs : duplicateSubPaths instr_225 = [] := by decide +kernel
theorem instr_225_body_gaps : bodySectionGaps instr_225 = [] := by decide +kernel

-- ORD-XI-1983: Ex-Employees of the Former Government of East Pakistan (Appointment to Federal Posts) Ordinance, 1983.
def instr_226_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:employee", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:former post", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Grade", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:post", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩]
def instr_226_defs : List String :=
  ["employee", "former post", "Grade", "post"]
def instr_226_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "", 2, 1, "body"⟩, ⟨"body:5", "3", "", 2, 1, "body"⟩]
def instr_226_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-LXXI-1973", 151)]
def instr_226_defRefs : List (String × String × Nat) :=
  []
def instr_226 : Instr :=
  { code := "ORD-XI-1983",
    title := "Ex-Employees of the Former Government of East Pakistan (Appointment to Federal Posts) Ordinance, 1983.",
    year := 1983,
    sections := instr_226_sections,
    defs := instr_226_defs,
    internalRefs := instr_226_internalRefs,
    externalRefs := instr_226_externalRefs,
    defRefs := instr_226_defRefs }
theorem instr_226_missing_sec : internalMissingSectionFaults instr_226 = [] := by decide +kernel
theorem instr_226_omitted_sec : internalOmittedSectionFaults instr_226 = [] := by decide +kernel
theorem instr_226_missing_sub : internalMissingSubFaults instr_226 = [] := by decide +kernel
theorem instr_226_omitted_sub : internalOmittedSubFaults instr_226 = [] := by decide +kernel
theorem instr_226_external : externalFaults statuteIndex statuteIndexTree instr_226 = [] := by decide +kernel
theorem instr_226_defrefs : defRefFaults instr_226 = [] := by decide +kernel
theorem instr_226_dup_secs : duplicateSectionKeys instr_226 = [] := by decide +kernel
theorem instr_226_dup_subs : duplicateSubPaths instr_226 = [] := by decide +kernel
theorem instr_226_body_gaps : bodySectionGaps instr_226 = [] := by decide +kernel

-- ACT-XII-1966: Ex-Government Servants (Employment with Foreign Governments) (Prohibition) Act, 1966
def instr_227_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:ex-Government servant", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:foreign agency", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:foreign Government", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩]
def instr_227_defs : List String :=
  ["ex-Government servant", "foreign agency", "foreign Government"]
def instr_227_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "", 2, 2, "body"⟩]
def instr_227_externalRefs : List (String × String × Nat) :=
  []
def instr_227_defRefs : List (String × String × Nat) :=
  []
def instr_227 : Instr :=
  { code := "ACT-XII-1966",
    title := "Ex-Government Servants (Employment with Foreign Governments) (Prohibition) Act, 1966",
    year := 1966,
    sections := instr_227_sections,
    defs := instr_227_defs,
    internalRefs := instr_227_internalRefs,
    externalRefs := instr_227_externalRefs,
    defRefs := instr_227_defRefs }
theorem instr_227_missing_sec : internalMissingSectionFaults instr_227 = [] := by decide +kernel
theorem instr_227_omitted_sec : internalOmittedSectionFaults instr_227 = [] := by decide +kernel
theorem instr_227_missing_sub : internalMissingSubFaults instr_227 = [] := by decide +kernel
theorem instr_227_omitted_sub : internalOmittedSubFaults instr_227 = [] := by decide +kernel
theorem instr_227_external : externalFaults statuteIndex statuteIndexTree instr_227 = [] := by decide +kernel
theorem instr_227_defrefs : defRefFaults instr_227 = [] := by decide +kernel
theorem instr_227_dup_secs : duplicateSectionKeys instr_227 = [] := by decide +kernel
theorem instr_227_dup_subs : duplicateSubPaths instr_227 = [] := by decide +kernel
theorem instr_227_body_gaps : bodySectionGaps instr_227 = [] := by decide +kernel

-- ACT-XVI-1863: Excise (Spirits) Act, 1863
def instr_228_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .repealed, []⟩,
   ⟨"body", "9", .inForce, []⟩]
def instr_228_defs : List String :=
  []
def instr_228_internalRefs : List InternalRef :=
  [⟨"body:2", "1", "", 0, 0, "body"⟩, ⟨"body:9", "3", "", 2, 0, "body"⟩, ⟨"body:9", "4", "", 3, 0, "body"⟩]
def instr_228_externalRefs : List (String × String × Nat) :=
  []
def instr_228_defRefs : List (String × String × Nat) :=
  []
def instr_228 : Instr :=
  { code := "ACT-XVI-1863",
    title := "Excise (Spirits) Act, 1863",
    year := 1863,
    sections := instr_228_sections,
    defs := instr_228_defs,
    internalRefs := instr_228_internalRefs,
    externalRefs := instr_228_externalRefs,
    defRefs := instr_228_defRefs }
theorem instr_228_missing_sec : internalMissingSectionFaults instr_228 = [] := by decide +kernel
theorem instr_228_omitted_sec : internalOmittedSectionFaults instr_228 = [] := by decide +kernel
theorem instr_228_missing_sub : internalMissingSubFaults instr_228 = [] := by decide +kernel
theorem instr_228_omitted_sub : internalOmittedSubFaults instr_228 = [] := by decide +kernel
theorem instr_228_external : externalFaults statuteIndex statuteIndexTree instr_228 = [] := by decide +kernel
theorem instr_228_defrefs : defRefFaults instr_228 = [] := by decide +kernel
theorem instr_228_dup_secs : duplicateSectionKeys instr_228 = [] := by decide +kernel
theorem instr_228_dup_subs : duplicateSubPaths instr_228 = [] := by decide +kernel
theorem instr_228_body_gaps : bodySectionGaps instr_228 = [] := by decide +kernel

-- ACT-VIII-1967: Excise Duty on Minerals (Labour Welfare) Act, 1967
def instr_229_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Commissioner", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Housing Board", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Miners Welfare Board", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/a/i", .inForce⟩, ⟨"3/a/ii", .inForce⟩, ⟨"3/a/iii", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/a/i", .inForce⟩, ⟨"4/a/ii", .inForce⟩, ⟨"4/a/iii", .inForce⟩, ⟨"4/a/iv", .inForce⟩, ⟨"4/a/v", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/xiv", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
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
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, []⟩]
def instr_229_defs : List String :=
  ["Commissioner", "Fund", "Housing Board", "Miners Welfare Board", "prescribed"]
def instr_229_internalRefs : List InternalRef :=
  [⟨"body:2", "9", "", 8, 3, "body"⟩, ⟨"body:2", "4", "", 3, 10, "body"⟩, ⟨"body:2", "6", "", 5, 4, "body"⟩, ⟨"body:2", "8", "", 7, 4, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "3", "", 2, 3, "body"⟩, ⟨"body:5", "5", "3", 4, 5, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "6/a", 4, 18, "body"⟩, ⟨"body:5", "5", "6/a", 4, 18, "body"⟩, ⟨"body:5", "5", "6/b", 4, 19, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:11", "3", "1", 2, 0, "body"⟩, ⟨"body:11", "5", "2", 4, 1, "body"⟩]
def instr_229_externalRefs : List (String × String × Nat) :=
  [("body:5", "ORD-X-1961", 775), ("body:9", "ACT-XLV-1860", 399), ("body:12", "Coal Mines Labour Welfare Fund Act, 1947", 962)]
def instr_229_defRefs : List (String × String × Nat) :=
  []
def instr_229 : Instr :=
  { code := "ACT-VIII-1967",
    title := "Excise Duty on Minerals (Labour Welfare) Act, 1967",
    year := 1967,
    sections := instr_229_sections,
    defs := instr_229_defs,
    internalRefs := instr_229_internalRefs,
    externalRefs := instr_229_externalRefs,
    defRefs := instr_229_defRefs }
theorem instr_229_missing_sec : internalMissingSectionFaults instr_229 = [] := by decide +kernel
theorem instr_229_omitted_sec : internalOmittedSectionFaults instr_229 = [] := by decide +kernel
theorem instr_229_missing_sub : internalMissingSubFaults instr_229 = [] := by decide +kernel
theorem instr_229_omitted_sub : internalOmittedSubFaults instr_229 = [] := by decide +kernel
theorem instr_229_external : externalFaults statuteIndex statuteIndexTree instr_229 = [("body:12", "Coal Mines Labour Welfare Fund Act, 1947")] := by decide +kernel
theorem instr_229_defrefs : defRefFaults instr_229 = [] := by decide +kernel
theorem instr_229_dup_secs : duplicateSectionKeys instr_229 = [] := by decide +kernel
theorem instr_229_dup_subs : duplicateSubPaths instr_229 = [] := by decide +kernel
theorem instr_229_body_gaps : bodySectionGaps instr_229 = [] := by decide +kernel

-- ACT-XXXII-1975: Exclusive Fishery Zone (Regulation of Fishing) Act, 1975
def instr_230_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:fish", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Fishery Officer", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:fishing", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:fishing craft", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:fishing gear", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:licencing authority", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Zone", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩]
def instr_230_defs : List String :=
  ["fish", "Fishery Officer", "fishing", "fishing craft", "fishing gear", "licencing authority", "prescribed", "rules", "Zone"]
def instr_230_internalRefs : List InternalRef :=
  [⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "2", 7, 1, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:12", "9", "", 8, 6, "body"⟩]
def instr_230_externalRefs : List (String × String × Nat) :=
  [("body:2", "Territorial Waters and Maritime Zones Act, 1976", 962), ("body:8", "ACT-V-1898", 164), ("body:9", "ACT-V-1898", 164)]
def instr_230_defRefs : List (String × String × Nat) :=
  []
def instr_230 : Instr :=
  { code := "ACT-XXXII-1975",
    title := "Exclusive Fishery Zone (Regulation of Fishing) Act, 1975",
    year := 1975,
    sections := instr_230_sections,
    defs := instr_230_defs,
    internalRefs := instr_230_internalRefs,
    externalRefs := instr_230_externalRefs,
    defRefs := instr_230_defRefs }
theorem instr_230_missing_sec : internalMissingSectionFaults instr_230 = [] := by decide +kernel
theorem instr_230_omitted_sec : internalOmittedSectionFaults instr_230 = [] := by decide +kernel
theorem instr_230_missing_sub : internalMissingSubFaults instr_230 = [] := by decide +kernel
theorem instr_230_omitted_sub : internalOmittedSubFaults instr_230 = [] := by decide +kernel
theorem instr_230_external : externalFaults statuteIndex statuteIndexTree instr_230 = [("body:2", "Territorial Waters and Maritime Zones Act, 1976")] := by decide +kernel
theorem instr_230_defrefs : defRefFaults instr_230 = [] := by decide +kernel
theorem instr_230_dup_secs : duplicateSectionKeys instr_230 = [] := by decide +kernel
theorem instr_230_dup_subs : duplicateSubPaths instr_230 = [] := by decide +kernel
theorem instr_230_body_gaps : bodySectionGaps instr_230 = [] := by decide +kernel

-- ORD-IX-1979: Execution of the Punishment of Whipping Ordinance, 1979
def instr_231_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:authorized medical officer", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩]
def instr_231_defs : List String :=
  ["authorized medical officer"]
def instr_231_internalRefs : List InternalRef :=
  []
def instr_231_externalRefs : List (String × String × Nat) :=
  []
def instr_231_defRefs : List (String × String × Nat) :=
  []
def instr_231 : Instr :=
  { code := "ORD-IX-1979",
    title := "Execution of the Punishment of Whipping Ordinance, 1979",
    year := 1979,
    sections := instr_231_sections,
    defs := instr_231_defs,
    internalRefs := instr_231_internalRefs,
    externalRefs := instr_231_externalRefs,
    defRefs := instr_231_defRefs }
theorem instr_231_missing_sec : internalMissingSectionFaults instr_231 = [] := by decide +kernel
theorem instr_231_omitted_sec : internalOmittedSectionFaults instr_231 = [] := by decide +kernel
theorem instr_231_missing_sub : internalMissingSubFaults instr_231 = [] := by decide +kernel
theorem instr_231_omitted_sub : internalOmittedSubFaults instr_231 = [] := by decide +kernel
theorem instr_231_external : externalFaults statuteIndex statuteIndexTree instr_231 = [] := by decide +kernel
theorem instr_231_defrefs : defRefFaults instr_231 = [] := by decide +kernel
theorem instr_231_dup_secs : duplicateSectionKeys instr_231 = [] := by decide +kernel
theorem instr_231_dup_subs : duplicateSubPaths instr_231 = [] := by decide +kernel
theorem instr_231_body_gaps : bodySectionGaps instr_231 = [] := by decide +kernel

-- ORD-XLVI-1981: Exit from Pakistan (Control) Ordinance, 1981
def instr_232_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩]
def instr_232_defs : List String :=
  []
def instr_232_internalRefs : List InternalRef :=
  [⟨"body:2", "2", "1", 1, 0, "body"⟩, ⟨"body:2", "2", "1", 1, 0, "body"⟩, ⟨"body:3", "2", "1", 1, 0, "body"⟩, ⟨"body:3", "2", "1", 1, 0, "body"⟩, ⟨"body:4", "2", "1", 1, 0, "body"⟩]
def instr_232_externalRefs : List (String × String × Nat) :=
  []
def instr_232_defRefs : List (String × String × Nat) :=
  []
def instr_232 : Instr :=
  { code := "ORD-XLVI-1981",
    title := "Exit from Pakistan (Control) Ordinance, 1981",
    year := 1981,
    sections := instr_232_sections,
    defs := instr_232_defs,
    internalRefs := instr_232_internalRefs,
    externalRefs := instr_232_externalRefs,
    defRefs := instr_232_defRefs }
theorem instr_232_missing_sec : internalMissingSectionFaults instr_232 = [] := by decide +kernel
theorem instr_232_omitted_sec : internalOmittedSectionFaults instr_232 = [] := by decide +kernel
theorem instr_232_missing_sub : internalMissingSubFaults instr_232 = [] := by decide +kernel
theorem instr_232_omitted_sub : internalOmittedSubFaults instr_232 = [] := by decide +kernel
theorem instr_232_external : externalFaults statuteIndex statuteIndexTree instr_232 = [] := by decide +kernel
theorem instr_232_defrefs : defRefFaults instr_232 = [] := by decide +kernel
theorem instr_232_dup_secs : duplicateSectionKeys instr_232 = [] := by decide +kernel
theorem instr_232_dup_subs : duplicateSubPaths instr_232 = [] := by decide +kernel
theorem instr_232_body_gaps : bodySectionGaps instr_232 = [] := by decide +kernel

-- ACT-VI-1908: Explosive Substances Act,1908
def instr_233_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "5A", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_233_defs : List String :=
  []
def instr_233_internalRefs : List InternalRef :=
  []
def instr_233_externalRefs : List (String × String × Nat) :=
  []
def instr_233_defRefs : List (String × String × Nat) :=
  []
def instr_233 : Instr :=
  { code := "ACT-VI-1908",
    title := "Explosive Substances Act,1908",
    year := 1908,
    sections := instr_233_sections,
    defs := instr_233_defs,
    internalRefs := instr_233_internalRefs,
    externalRefs := instr_233_externalRefs,
    defRefs := instr_233_defRefs }
theorem instr_233_missing_sec : internalMissingSectionFaults instr_233 = [] := by decide +kernel
theorem instr_233_omitted_sec : internalOmittedSectionFaults instr_233 = [] := by decide +kernel
theorem instr_233_missing_sub : internalMissingSubFaults instr_233 = [] := by decide +kernel
theorem instr_233_omitted_sub : internalOmittedSubFaults instr_233 = [] := by decide +kernel
theorem instr_233_external : externalFaults statuteIndex statuteIndexTree instr_233 = [] := by decide +kernel
theorem instr_233_defrefs : defRefFaults instr_233 = [] := by decide +kernel
theorem instr_233_dup_secs : duplicateSectionKeys instr_233 = [] := by decide +kernel
theorem instr_233_dup_subs : duplicateSubPaths instr_233 = [] := by decide +kernel
theorem instr_233_body_gaps : bodySectionGaps instr_233 = [] := by decide +kernel

-- ACT-IV-1884: Explosives Act, 1884
def instr_234_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"def:illegal activities", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"def:deliberate explosion", .inForce⟩, ⟨"1C", .inForce⟩, ⟨"def:major violations", .inForce⟩, ⟨"1D", .inForce⟩, ⟨"def:malicious intent", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:manufacture", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"def:minor violations", .inForce⟩, ⟨"2B", .inForce⟩, ⟨"def:non-malicious intent", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:vessel", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:carriage", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:import", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:aircraft", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:export", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"3", .omitted⟩]⟩,
   ⟨"body", "5A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5B", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "6B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩]⟩,
   ⟨"body", "9A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "9B", .inForce, []⟩,
   ⟨"body", "9C", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩]
def instr_234_defs : List String :=
  ["illegal activities", "deliberate explosion", "major violations", "malicious intent", "manufacture", "minor violations", "non-malicious intent", "vessel", "carriage", "import", "aircraft", "export", "prescribed", "rules"]
def instr_234_internalRefs : List InternalRef :=
  [⟨"body:6", "6", "1", 7, 0, "body"⟩, ⟨"body:6A", "6A", "1/a", 8, 1, "body"⟩, ⟨"body:6A", "6A", "1/a", 8, 1, "body"⟩, ⟨"body:6A", "6A", "1/b", 8, 8, "body"⟩, ⟨"body:6B", "5A", "1", 5, 0, "body"⟩, ⟨"body:6B", "5A", "2", 5, 1, "body"⟩, ⟨"body:8", "8", "1", 11, 0, "body"⟩, ⟨"body:9", "8", "", 11, 2, "body"⟩, ⟨"body:9", "8", "", 11, 2, "body"⟩, ⟨"body:9A", "9", "", 12, 8, "body"⟩, ⟨"body:9A", "8", "", 11, 2, "body"⟩, ⟨"body:9A", "9", "", 12, 8, "body"⟩, ⟨"body:9C", "9C", "1", 15, 0, "body"⟩, ⟨"body:14", "8", "", 11, 2, "body"⟩, ⟨"body:14", "9", "", 12, 8, "body"⟩, ⟨"body:14", "9A", "", 13, 6, "body"⟩]
def instr_234_externalRefs : List (String × String × Nat) :=
  [("body:5A", "ACT-VI-1908", 195), ("body:5B", "ACT-VI-1908", 195), ("body:5B", "ACT-XXVII-1997", 571), ("body:6", "ACT-IV-1969", 87), ("body:6A", "ACT-V-1898", 164), ("body:6B", "ACT-XXVII-1997", 571), ("body:7", "ACT-V-1898", 164), ("body:9", "ACT-V-1898", 164), ("body:9A", "ACT-V-1908", 165), ("body:9A", "ACT-XLV-1860", 399), ("body:12", "ACT-XLV-1860", 399), ("body:15", "ORD-XX-1965", 855)]
def instr_234_defRefs : List (String × String × Nat) :=
  []
def instr_234 : Instr :=
  { code := "ACT-IV-1884",
    title := "Explosives Act, 1884",
    year := 1884,
    sections := instr_234_sections,
    defs := instr_234_defs,
    internalRefs := instr_234_internalRefs,
    externalRefs := instr_234_externalRefs,
    defRefs := instr_234_defRefs }
theorem instr_234_missing_sec : internalMissingSectionFaults instr_234 = [] := by decide +kernel
theorem instr_234_omitted_sec : internalOmittedSectionFaults instr_234 = [] := by decide +kernel
theorem instr_234_missing_sub : internalMissingSubFaults instr_234 = [] := by decide +kernel
theorem instr_234_omitted_sub : internalOmittedSubFaults instr_234 = [] := by decide +kernel
theorem instr_234_external : externalFaults statuteIndex statuteIndexTree instr_234 = [] := by decide +kernel
theorem instr_234_defrefs : defRefFaults instr_234 = [] := by decide +kernel
theorem instr_234_dup_secs : duplicateSectionKeys instr_234 = [] := by decide +kernel
theorem instr_234_dup_subs : duplicateSubPaths instr_234 = [("body:6A", "1/a/i"), ("body:6A", "1/a/ii")] := by decide +kernel
theorem instr_234_body_gaps : bodySectionGaps instr_234 = [] := by decide +kernel

-- ACT-V-2004: Export Control on Goods, Technologies, Material and Equipment related to nuclear and Biological Weapons and their Delivery Systems Act, 2004
def instr_235_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:basic scientific research", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:biological weapon", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:delivery system", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:development", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:equipment", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:export", .inForce⟩, ⟨"f/i", .inForce⟩, ⟨"f/ii", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:goods", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:material", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:nuclear weapon", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:re-export", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:services", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:technology", .inForce⟩, ⟨"l/i", .inForce⟩, ⟨"l/ii", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:transit", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:transshipment", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩]
def instr_235_defs : List String :=
  ["basic scientific research", "biological weapon", "delivery system", "development", "equipment", "export", "goods", "material", "nuclear weapon", "re-export", "services", "technology", "transit", "transshipment"]
def instr_235_internalRefs : List InternalRef :=
  []
def instr_235_externalRefs : List (String × String × Nat) :=
  []
def instr_235_defRefs : List (String × String × Nat) :=
  []
def instr_235 : Instr :=
  { code := "ACT-V-2004",
    title := "Export Control on Goods, Technologies, Material and Equipment related to nuclear and Biological Weapons and their Delivery Systems Act, 2004",
    year := 2004,
    sections := instr_235_sections,
    defs := instr_235_defs,
    internalRefs := instr_235_internalRefs,
    externalRefs := instr_235_externalRefs,
    defRefs := instr_235_defRefs }
theorem instr_235_missing_sec : internalMissingSectionFaults instr_235 = [] := by decide +kernel
theorem instr_235_omitted_sec : internalOmittedSectionFaults instr_235 = [] := by decide +kernel
theorem instr_235_missing_sub : internalMissingSubFaults instr_235 = [] := by decide +kernel
theorem instr_235_omitted_sub : internalOmittedSubFaults instr_235 = [] := by decide +kernel
theorem instr_235_external : externalFaults statuteIndex statuteIndexTree instr_235 = [] := by decide +kernel
theorem instr_235_defrefs : defRefFaults instr_235 = [] := by decide +kernel
theorem instr_235_dup_secs : duplicateSectionKeys instr_235 = [] := by decide +kernel
theorem instr_235_dup_subs : duplicateSubPaths instr_235 = [] := by decide +kernel
theorem instr_235_body_gaps : bodySectionGaps instr_235 = [] := by decide +kernel

-- ACT-VI-1999: Export Development Fund Act, 1999
def instr_236_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"c", .omitted⟩, ⟨"d", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Secretary", .inForce⟩, ⟨"h", .omitted⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .omitted, []⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "9", .omitted, []⟩,
   ⟨"body", "10", .omitted, []⟩,
   ⟨"body", "11", .omitted, []⟩,
   ⟨"body", "12", .omitted, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .omitted⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩]
def instr_236_defs : List String :=
  ["Board", "Chairman", "Fund", "member", "prescribed", "Secretary"]
def instr_236_internalRefs : List InternalRef :=
  [⟨"body:2", "5", "", 4, 17, "body"⟩, ⟨"body:2", "3", "", 2, 8, "body"⟩, ⟨"body:5", "5", "1/c", 4, 3, "body"⟩, ⟨"body:5", "5", "1/c", 4, 3, "body"⟩, ⟨"body:20", "18", "", 17, 2, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:26", "26", "a", 25, 0, "body"⟩]
def instr_236_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-V-2019-2", 186), ("body:21", "ACT-XLV-1860", 399)]
def instr_236_defRefs : List (String × String × Nat) :=
  []
def instr_236 : Instr :=
  { code := "ACT-VI-1999",
    title := "Export Development Fund Act, 1999",
    year := 1999,
    sections := instr_236_sections,
    defs := instr_236_defs,
    internalRefs := instr_236_internalRefs,
    externalRefs := instr_236_externalRefs,
    defRefs := instr_236_defRefs }
theorem instr_236_missing_sec : internalMissingSectionFaults instr_236 = [] := by decide +kernel
theorem instr_236_omitted_sec : internalOmittedSectionFaults instr_236 = [] := by decide +kernel
theorem instr_236_missing_sub : internalMissingSubFaults instr_236 = [] := by decide +kernel
theorem instr_236_omitted_sub : internalOmittedSubFaults instr_236 = [] := by decide +kernel
theorem instr_236_external : externalFaults statuteIndex statuteIndexTree instr_236 = [] := by decide +kernel
theorem instr_236_defrefs : defRefFaults instr_236 = [] := by decide +kernel
theorem instr_236_dup_secs : duplicateSectionKeys instr_236 = [] := by decide +kernel
theorem instr_236_dup_subs : duplicateSubPaths instr_236 = [] := by decide +kernel
theorem instr_236_body_gaps : bodySectionGaps instr_236 = [] := by decide +kernel

-- ORD-IV-1980: Export Processing Zones Authority Ordinance, 1980
def instr_237_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:bonded area", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"da", .inForce⟩, ⟨"def:Export Processing Zone developer and operator", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:industrial undertaking", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:investor", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:tariff area", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Zone", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "9A", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_237_defs : List String :=
  ["Authority", "Board", "bonded area", "Chairman", "Export Processing Zone developer and operator", "industrial undertaking", "investor", "prescribed", "rules", "tariff area", "Zone"]
def instr_237_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 2, "body"⟩, ⟨"body:2", "5", "", 4, 0, "body"⟩, ⟨"body:9A", "9A", "1", 9, 0, "body"⟩, ⟨"body:11", "11", "1", 11, 0, "body"⟩, ⟨"body:12", "12", "1", 12, 0, "body"⟩, ⟨"body:24", "10", "", 10, 7, "body"⟩]
def instr_237_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1969", 87), ("body:14", "ACT-I-1894", 5), ("body:14", "ACT-I-1894", 5), ("body:16", "ACT-XLV-1860", 399), ("body:20", "ACT-IX-1914", 108), ("body:24", "ACT-X-1940", 265)]
def instr_237_defRefs : List (String × String × Nat) :=
  []
def instr_237 : Instr :=
  { code := "ORD-IV-1980",
    title := "Export Processing Zones Authority Ordinance, 1980",
    year := 1980,
    sections := instr_237_sections,
    defs := instr_237_defs,
    internalRefs := instr_237_internalRefs,
    externalRefs := instr_237_externalRefs,
    defRefs := instr_237_defRefs }
theorem instr_237_missing_sec : internalMissingSectionFaults instr_237 = [] := by decide +kernel
theorem instr_237_omitted_sec : internalOmittedSectionFaults instr_237 = [] := by decide +kernel
theorem instr_237_missing_sub : internalMissingSubFaults instr_237 = [] := by decide +kernel
theorem instr_237_omitted_sub : internalOmittedSubFaults instr_237 = [] := by decide +kernel
theorem instr_237_external : externalFaults statuteIndex statuteIndexTree instr_237 = [] := by decide +kernel
theorem instr_237_defrefs : defRefFaults instr_237 = [] := by decide +kernel
theorem instr_237_dup_secs : duplicateSectionKeys instr_237 = [] := by decide +kernel
theorem instr_237_dup_subs : duplicateSubPaths instr_237 = [] := by decide +kernel
theorem instr_237_body_gaps : bodySectionGaps instr_237 = [] := by decide +kernel

-- ACT-XXII-2022: Export-Import Bank of Pakistan Act, 2022
def instr_238_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Bank", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:chairman", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:director", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:entity", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:equity participation", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:foreign agencies", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xia", .inForce⟩, ⟨"def:independent director", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:international trade", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:international trade schemes", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:President", .inForce⟩, ⟨"xviii", .omitted⟩, ⟨"xix", .inForce⟩, ⟨"def:prudential regulations", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:security interest", .inForce⟩, ⟨"xxiiia", .inForce⟩, ⟨"def:SOE Act", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:State Bank", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:trade credit insurance", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:trade financing", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:trade investment", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:trade services", .inForce⟩]⟩,
   ⟨"body", "2A", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .omitted⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .omitted⟩, ⟨"4", .omitted⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .omitted⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩]⟩]
def instr_238_sections_1 : List Section :=
  [⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩]
def instr_238_sections : List Section :=
  instr_238_sections_0 ++ (instr_238_sections_1)
def instr_238_defs : List String :=
  ["Bank", "Board", "chairman", "director", "entity", "equity participation", "foreign agencies", "independent director", "international trade", "international trade schemes", "person", "prescribed", "President", "prudential regulations", "regulations", "rules", "security interest", "SOE Act", "State Bank", "trade credit insurance", "trade financing", "trade investment", "trade services"]
def instr_238_internalRefs : List InternalRef :=
  [⟨"body:1", "35", "", 35, 1, "body"⟩, ⟨"body:1", "36", "", 36, 1, "body"⟩, ⟨"body:2", "3", "", 3, 3, "body"⟩, ⟨"body:2", "15", "", 15, 10, "body"⟩, ⟨"body:2", "41", "", 41, 13, "body"⟩, ⟨"body:2", "40", "", 40, 2, "body"⟩, ⟨"body:2A", "26", "", 26, 0, "body"⟩, ⟨"body:5", "5", "1", 5, 0, "body"⟩, ⟨"body:5", "5", "1", 5, 0, "body"⟩, ⟨"body:5", "5", "1", 5, 0, "body"⟩, ⟨"body:11", "17", "e", 17, 4, "body"⟩, ⟨"body:11", "11", "2", 11, 1, "body"⟩, ⟨"body:12", "11", "1", 11, 0, "body"⟩, ⟨"body:12", "41", "", 41, 13, "body"⟩, ⟨"body:17", "19", "", 19, 2, "body"⟩, ⟨"body:22", "20", "", 20, 4, "body"⟩, ⟨"body:22", "21", "", 21, 0, "body"⟩, ⟨"body:25", "25", "1", 25, 0, "body"⟩, ⟨"body:25", "25", "1", 25, 0, "body"⟩, ⟨"body:26", "27", "", 27, 3, "body"⟩, ⟨"body:28", "28", "1", 28, 0, "body"⟩, ⟨"body:29", "29", "1", 29, 0, "body"⟩, ⟨"body:31", "30", "", 30, 3, "body"⟩, ⟨"body:31", "31", "", 31, 4, "body"⟩, ⟨"body:31", "31", "2", 31, 1, "body"⟩, ⟨"body:32", "32", "1", 32, 0, "body"⟩, ⟨"body:37", "37", "1", 37, 0, "body"⟩, ⟨"body:38", "38", "2", 38, 4, "body"⟩, ⟨"body:38", "38", "1", 38, 0, "body"⟩, ⟨"body:38", "38", "3", 38, 5, "body"⟩, ⟨"body:41", "41", "1", 41, 0, "body"⟩]
def instr_238_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIX-1950", 631), ("body:2", "ORD-XLVI-2001", 832), ("body:2", "ORD-XLVI-2001", 832), ("body:2", "ACT-XXXIX-1950", 631), ("body:2", "ACT-XXVI-1881", 561), ("body:2", "ORD-LVII-1962", 726), ("body:2", "ACT-XIX-2017", 374), ("body:2", "ACT-VII-2023", 236), ("body:2", "ACT-XXXIII-1956", 617), ("body:4", "ORD-LVII-1962", 726), ("body:5", "ACT-XIX-2017", 374), ("body:27", "ORD-LVII-1962", 726), ("body:27", "ACT-VII-1947", 222), ("body:31", "ORD-X-1961", 775), ("body:31", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:35", "ACT-II-1899", 26), ("body:36", "Wealth Tax Act, 1963", 962), ("body:36", "ORD-XLIX-2001", 824), ("body:36", "Sales Tax Act, 1990", 962), ("body:36", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 950), ("body:42", "ORD-LVII-1962", 726), ("body:42", "ACT-XIX-2017", 374)]
def instr_238_defRefs : List (String × String × Nat) :=
  []
def instr_238 : Instr :=
  { code := "ACT-XXII-2022",
    title := "Export-Import Bank of Pakistan Act, 2022",
    year := 2022,
    sections := instr_238_sections,
    defs := instr_238_defs,
    internalRefs := instr_238_internalRefs,
    externalRefs := instr_238_externalRefs,
    defRefs := instr_238_defRefs }
theorem instr_238_missing_sec : internalMissingSectionFaults instr_238 = [] := by decide +kernel
theorem instr_238_omitted_sec : internalOmittedSectionFaults instr_238 = [] := by decide +kernel
theorem instr_238_missing_sub : internalMissingSubFaults instr_238 = [("body:11", "17", "e")] := by decide +kernel
theorem instr_238_omitted_sub : internalOmittedSubFaults instr_238 = [] := by decide +kernel
theorem instr_238_external : externalFaults statuteIndex statuteIndexTree instr_238 = [("body:31", "the Constitution of the Islamic Republic of Pakistan"), ("body:36", "Wealth Tax Act, 1963"), ("body:36", "Sales Tax Act, 1990")] := by decide +kernel
theorem instr_238_defrefs : defRefFaults instr_238 = [] := by decide +kernel
theorem instr_238_dup_secs : duplicateSectionKeys instr_238 = [] := by decide +kernel
def instr_238_dup_subs_expected_0 : List (String × String) := []
theorem instr_238_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_238_sections_0, [], [], [], []⟩ = instr_238_dup_subs_expected_0 := by decide +kernel
def instr_238_dup_subs_expected_1 : List (String × String) := []
theorem instr_238_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_238_sections_1, [], [], [], []⟩ = instr_238_dup_subs_expected_1 := by decide +kernel
theorem instr_238_dup_subs : duplicateSubPaths instr_238 = instr_238_dup_subs_expected_0 ++ (instr_238_dup_subs_expected_1) := ((splitDupSub instr_238_sections_0 (instr_238_sections_1)).trans (appEq instr_238_dup_subs_0 instr_238_dup_subs_1))
theorem instr_238_body_gaps : bodySectionGaps instr_238 = [] := by decide +kernel

-- ACT-XXI-1972: Extradition Act, 1972
def instr_239_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:extradition offence", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:extradition treaty", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:foreign State", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:fugitive offender", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:treaty State", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .omitted, []⟩,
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
   ⟨"sch1", "22", .inForce, []⟩,
   ⟨"sch1", "23", .inForce, []⟩,
   ⟨"sch1", "24", .inForce, []⟩,
   ⟨"sch1", "25", .inForce, []⟩]
def instr_239_defs : List String :=
  ["extradition offence", "extradition treaty", "foreign State", "fugitive offender", "prescribed", "treaty State"]
def instr_239_internalRefs : List InternalRef :=
  [⟨"body:1", "3", "", 2, 3, "body"⟩, ⟨"body:1", "4", "", 3, 2, "body"⟩, ⟨"body:2", "4", "", 3, 2, "body"⟩, ⟨"body:3", "3", "2", 2, 1, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩, ⟨"body:7", "6", "", 5, 3, "body"⟩, ⟨"body:8", "7", "", 6, 0, "body"⟩, ⟨"body:10", "8", "", 7, 2, "body"⟩, ⟨"body:11", "10", "b", 9, 1, "body"⟩, ⟨"body:16", "15", "", 14, 3, "body"⟩, ⟨"body:17", "15", "", 14, 3, "body"⟩]
def instr_239_externalRefs : List (String × String × Nat) :=
  [("body:19", "ACT-V-1898", 164)]
def instr_239_defRefs : List (String × String × Nat) :=
  []
def instr_239 : Instr :=
  { code := "ACT-XXI-1972",
    title := "Extradition Act, 1972",
    year := 1972,
    sections := instr_239_sections,
    defs := instr_239_defs,
    internalRefs := instr_239_internalRefs,
    externalRefs := instr_239_externalRefs,
    defRefs := instr_239_defRefs }
theorem instr_239_missing_sec : internalMissingSectionFaults instr_239 = [] := by decide +kernel
theorem instr_239_omitted_sec : internalOmittedSectionFaults instr_239 = [] := by decide +kernel
theorem instr_239_missing_sub : internalMissingSubFaults instr_239 = [] := by decide +kernel
theorem instr_239_omitted_sub : internalOmittedSubFaults instr_239 = [] := by decide +kernel
theorem instr_239_external : externalFaults statuteIndex statuteIndexTree instr_239 = [] := by decide +kernel
theorem instr_239_defrefs : defRefFaults instr_239 = [] := by decide +kernel
theorem instr_239_dup_secs : duplicateSectionKeys instr_239 = ["sch1:22"] := by decide +kernel
theorem instr_239_dup_subs : duplicateSubPaths instr_239 = [] := by decide +kernel
theorem instr_239_body_gaps : bodySectionGaps instr_239 = [] := by decide +kernel

-- ORD-LI-1960: Eye Surgery (Restriction) ordinance, 1960
def instr_240_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:complete blindness", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:eye surgery", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:partial blindness", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:registered medical practitioner", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩]
def instr_240_defs : List String :=
  ["complete blindness", "eye surgery", "partial blindness", "registered medical practitioner"]
def instr_240_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:5", "3", "1", 2, 0, "body"⟩, ⟨"body:5", "4", "", 3, 0, "body"⟩]
def instr_240_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-V-1898", 164)]
def instr_240_defRefs : List (String × String × Nat) :=
  []
def instr_240 : Instr :=
  { code := "ORD-LI-1960",
    title := "Eye Surgery (Restriction) ordinance, 1960",
    year := 1960,
    sections := instr_240_sections,
    defs := instr_240_defs,
    internalRefs := instr_240_internalRefs,
    externalRefs := instr_240_externalRefs,
    defRefs := instr_240_defRefs }
theorem instr_240_missing_sec : internalMissingSectionFaults instr_240 = [] := by decide +kernel
theorem instr_240_omitted_sec : internalOmittedSectionFaults instr_240 = [] := by decide +kernel
theorem instr_240_missing_sub : internalMissingSubFaults instr_240 = [] := by decide +kernel
theorem instr_240_omitted_sub : internalOmittedSubFaults instr_240 = [] := by decide +kernel
theorem instr_240_external : externalFaults statuteIndex statuteIndexTree instr_240 = [] := by decide +kernel
theorem instr_240_defrefs : defRefFaults instr_240 = [] := by decide +kernel
theorem instr_240_dup_secs : duplicateSectionKeys instr_240 = [] := by decide +kernel
theorem instr_240_dup_subs : duplicateSubPaths instr_240 = [] := by decide +kernel
theorem instr_240_body_gaps : bodySectionGaps instr_240 = [] := by decide +kernel

-- ACT-XXV-1934: Factories Act, 1934
def instr_241_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:adolescent", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:adult", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:child", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:day", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:week", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:power", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:manufacturing process", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"g/ii", .inForce⟩, ⟨"g/iii", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:worker", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:factory", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:machinery", .inForce⟩, ⟨"l", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/d/iii", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23A", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "24A", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/d/iii", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "33A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "33B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_241_sections_1 : List Section :=
  [⟨"body", "33D", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "33E", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33F", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33G", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "33I", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "33J", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33K", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "33L", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "33M", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33N", .inForce, []⟩,
   ⟨"body", "33P", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33Q", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "49A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "49B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "49C", .inForce, []⟩,
   ⟨"body", "49D", .inForce, []⟩,
   ⟨"body", "49E", .inForce, []⟩,
   ⟨"body", "49F", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "49G", .inForce, []⟩,
   ⟨"body", "49H", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "49I", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "59A", .inForce, []⟩,
   ⟨"body", "60", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"a/v", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, []⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, []⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, []⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩]
def instr_241_sections_2 : List Section :=
  [⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, []⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, []⟩,
   ⟨"body", "78", .repealed, []⟩,
   ⟨"body", "79", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, []⟩,
   ⟨"body", "81", .inForce, []⟩,
   ⟨"body", "82", .inForce, []⟩]
def instr_241_sections : List Section :=
  instr_241_sections_0 ++ (instr_241_sections_1 ++ (instr_241_sections_2))
def instr_241_defs : List String :=
  ["adolescent", "adult", "child", "day", "week", "power", "manufacturing process", "worker", "factory", "machinery", "prescribed"]
def instr_241_internalRefs : List InternalRef :=
  [⟨"body:5", "2", "j", 1, 19, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:7A", "15", "1/b", 15, 2, "body"⟩, ⟨"body:7A", "16", "", 16, 2, "body"⟩, ⟨"body:7A", "17", "", 17, 6, "body"⟩, ⟨"body:7A", "18", "", 18, 7, "body"⟩, ⟨"body:7A", "21", "", 21, 8, "body"⟩, ⟨"body:7A", "22", "", 22, 4, "body"⟩, ⟨"body:7A", "23", "", 23, 2, "body"⟩, ⟨"body:7A", "25", "", 27, 8, "body"⟩, ⟨"body:7A", "33Q", "3", 50, 3, "body"⟩, ⟨"body:10", "10", "1", 10, 0, "body"⟩, ⟨"body:10", "10", "2", 10, 1, "body"⟩, ⟨"body:11", "5", "", 4, 3, "body"⟩, ⟨"body:13", "13", "1/d", 13, 4, "body"⟩, ⟨"body:13", "13", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "1", 14, 0, "body"⟩, ⟨"body:17", "17", "2", 17, 4, "body"⟩, ⟨"body:18", "18", "1", 18, 0, "body"⟩, ⟨"body:19", "15", "3", 15, 6, "body"⟩, ⟨"body:22", "22", "3", 22, 2, "body"⟩, ⟨"body:23", "23", "1", 23, 0, "body"⟩, ⟨"body:24", "24", "2/c", 25, 4, "body"⟩, ⟨"body:25", "25", "1", 27, 0, "body"⟩, ⟨"body:26", "27", "", 29, 3, "body"⟩, ⟨"body:27", "26", "", 28, 14, "body"⟩, ⟨"body:29", "29", "2", 31, 3, "body"⟩, ⟨"body:31", "31", "1", 33, 0, "body"⟩, ⟨"body:33A", "33A", "1/b", 36, 4, "body"⟩, ⟨"body:33A", "33A", "1/d", 36, 6, "body"⟩, ⟨"body:33A", "33A", "1", 36, 0, "body"⟩, ⟨"body:33A", "33A", "1", 36, 0, "body"⟩, ⟨"body:33A", "33A", "2", 36, 8, "body"⟩, ⟨"body:33B", "33B", "1", 37, 0, "body"⟩, ⟨"body:33C", "33C", "1", 38, 0, "body"⟩, ⟨"body:33I", "33I", "1", 43, 0, "body"⟩, ⟨"body:33I", "33I", "2", 43, 1, "body"⟩, ⟨"body:33I", "33I", "3", 43, 2, "body"⟩, ⟨"body:33K", "33K", "1", 45, 0, "body"⟩, ⟨"body:33K", "33K", "1", 45, 0, "body"⟩, ⟨"body:33K", "33K", "1", 45, 0, "body"⟩, ⟨"body:33L", "33L", "1", 46, 0, "body"⟩, ⟨"body:33P", "33I", "3", 43, 2, "body"⟩, ⟨"body:33P", "33M", "2", 47, 1, "body"⟩, ⟨"body:35", "35", "1", 52, 0, "body"⟩, ⟨"body:35", "35", "1", 52, 0, "body"⟩, ⟨"body:35A", "35", "", 52, 8, "body"⟩, ⟨"body:35A", "35A", "1", 53, 0, "body"⟩, ⟨"body:38", "37", "", 55, 2, "body"⟩, ⟨"body:39", "76", "2", 104, 1, "body"⟩, ⟨"body:39", "34", "", 51, 1, "body"⟩, ⟨"body:39", "35", "", 52, 8, "body"⟩, ⟨"body:39", "36", "", 54, 1, "body"⟩, ⟨"body:39", "37", "", 55, 2, "body"⟩, ⟨"body:39", "38", "", 56, 0, "body"⟩, ⟨"body:39", "39", "1", 57, 0, "body"⟩, ⟨"body:40", "39", "1", 57, 0, "body"⟩, ⟨"body:42", "39", "1", 57, 0, "body"⟩, ⟨"body:42", "41", "", 59, 8, "body"⟩, ⟨"body:43", "34", "", 51, 1, "body"⟩, ⟨"body:43", "35", "", 52, 8, "body"⟩, ⟨"body:43", "36", "", 54, 1, "body"⟩, ⟨"body:43", "37", "", 55, 2, "body"⟩, ⟨"body:43", "38", "", 56, 0, "body"⟩, ⟨"body:43", "34", "", 51, 1, "body"⟩, ⟨"body:43", "36", "", 54, 1, "body"⟩, ⟨"body:43", "37", "", 55, 2, "body"⟩, ⟨"body:43", "38", "", 56, 0, "body"⟩, ⟨"body:43", "37", "", 55, 2, "body"⟩, ⟨"body:43", "34", "", 51, 1, "body"⟩, ⟨"body:43", "36", "", 54, 1, "body"⟩, ⟨"body:43", "37", "", 55, 2, "body"⟩, ⟨"body:43", "38", "", 56, 0, "body"⟩, ⟨"body:43", "34", "", 51, 1, "body"⟩, ⟨"body:43", "35", "", 52, 8, "body"⟩, ⟨"body:43", "36", "", 54, 1, "body"⟩, ⟨"body:43", "37", "", 55, 2, "body"⟩, ⟨"body:43", "38", "", 56, 0, "body"⟩, ⟨"body:43", "35", "", 52, 8, "body"⟩, ⟨"body:43", "35", "", 52, 8, "body"⟩, ⟨"body:43", "35", "", 52, 8, "body"⟩, ⟨"body:43", "37", "", 55, 2, "body"⟩, ⟨"body:43", "35", "", 52, 8, "body"⟩, ⟨"body:43", "39", "", 57, 8, "body"⟩, ⟨"body:43", "40", "", 58, 2, "body"⟩, ⟨"body:43", "43", "2", 61, 1, "body"⟩, ⟨"body:43", "43", "2/a", 61, 2, "body"⟩, ⟨"body:44", "39", "", 57, 8, "body"⟩, ⟨"body:44", "40", "", 58, 2, "body"⟩, ⟨"body:44", "34", "", 51, 1, "body"⟩, ⟨"body:44", "35", "", 52, 8, "body"⟩, ⟨"body:44", "36", "", 54, 1, "body"⟩, ⟨"body:44", "37", "", 55, 2, "body"⟩, ⟨"body:44", "38", "", 56, 0, "body"⟩, ⟨"body:44", "39", "", 57, 8, "body"⟩, ⟨"body:44", "40", "", 58, 2, "body"⟩, ⟨"body:44", "43", "4", 61, 11, "body"⟩, ⟨"body:44", "44", "2", 62, 1, "body"⟩, ⟨"body:44", "44", "2", 62, 1, "body"⟩, ⟨"body:45", "36", "", 54, 1, "body"⟩, ⟨"body:45", "45", "2", 63, 4, "body"⟩, ⟨"body:49B", "35", "1", 52, 0, "body"⟩, ⟨"body:49B", "49C", "", 70, 0, "body"⟩, ⟨"body:49B", "35", "", 52, 8, "body"⟩, ⟨"body:49B", "49B", "1", 69, 0, "body"⟩, ⟨"body:49B", "49B", "1", 69, 0, "body"⟩, ⟨"body:49B", "49B", "1", 69, 0, "body"⟩, ⟨"body:49C", "35", "1", 52, 0, "body"⟩, ⟨"body:49C", "49B", "", 69, 4, "body"⟩, ⟨"body:49D", "49B", "", 69, 4, "body"⟩, ⟨"body:49I", "35", "", 52, 8, "body"⟩, ⟨"body:51", "52", "", 79, 6, "body"⟩, ⟨"body:52", "12", "2", 12, 1, "body"⟩, ⟨"body:52", "52", "2", 79, 1, "body"⟩, ⟨"body:53", "52", "2/b", 79, 3, "body"⟩, ⟨"body:53", "52", "2", 79, 1, "body"⟩, ⟨"body:54", "35", "", 52, 8, "body"⟩, ⟨"body:55", "76", "2", 104, 1, "body"⟩, ⟨"body:55", "39", "", 57, 8, "body"⟩, ⟨"body:55", "54", "", 81, 6, "body"⟩, ⟨"body:55", "40", "", 58, 2, "body"⟩, ⟨"body:55", "55", "1", 82, 0, "body"⟩, ⟨"body:56", "52", "", 79, 6, "body"⟩, ⟨"body:57", "55", "1", 82, 0, "body"⟩, ⟨"body:57", "56", "1", 83, 0, "body"⟩, ⟨"body:58", "12", "2", 12, 1, "body"⟩, ⟨"body:59", "52", "", 79, 6, "body"⟩, ⟨"body:60", "13", "", 13, 10, "body"⟩, ⟨"body:60", "33J", "", 44, 2, "body"⟩, ⟨"body:60", "33J", "", 44, 2, "body"⟩, ⟨"body:60", "33Q", "", 50, 10, "body"⟩, ⟨"body:60", "34", "", 51, 1, "body"⟩, ⟨"body:60", "38", "", 56, 0, "body"⟩, ⟨"body:60", "49", "", 67, 0, "body"⟩, ⟨"body:60", "43", "", 61, 13, "body"⟩, ⟨"body:60", "44", "", 62, 5, "body"⟩, ⟨"body:60", "45", "", 63, 6, "body"⟩, ⟨"body:60", "38", "", 56, 0, "body"⟩, ⟨"body:60", "49", "", 67, 0, "body"⟩, ⟨"body:60", "39", "", 57, 8, "body"⟩, ⟨"body:60", "41", "", 59, 8, "body"⟩, ⟨"body:60", "39", "", 57, 8, "body"⟩, ⟨"body:60", "41", "", 59, 8, "body"⟩, ⟨"body:60", "47", "", 65, 10, "body"⟩, ⟨"body:60", "41", "", 59, 8, "body"⟩, ⟨"body:60", "44", "", 62, 5, "body"⟩, ⟨"body:60", "47", "", 65, 10, "body"⟩, ⟨"body:60", "50", "", 77, 0, "body"⟩, ⟨"body:60", "51", "", 78, 2, "body"⟩, ⟨"body:60", "54", "", 81, 6, "body"⟩, ⟨"body:60", "55", "", 82, 4, "body"⟩, ⟨"body:60", "57", "", 84, 0, "body"⟩, ⟨"body:60", "58", "", 85, 2, "body"⟩, ⟨"body:60", "55", "", 82, 4, "body"⟩, ⟨"body:60", "56", "", 83, 8, "body"⟩, ⟨"body:60", "59", "d", 86, 2, "body"⟩, ⟨"body:60", "49B", "", 69, 4, "body"⟩, ⟨"body:60", "49C", "", 70, 0, "body"⟩, ⟨"body:60", "49D", "", 71, 0, "body"⟩, ⟨"body:60", "49F", "", 73, 2, "body"⟩, ⟨"body:61", "60", "", 88, 16, "body"⟩, ⟨"body:61", "61", "b", 89, 1, "body"⟩, ⟨"body:61", "61", "g", 89, 1, "body"⟩, ⟨"body:62", "9", "1", 9, 0, "body"⟩, ⟨"body:62", "9", "1A", 9, 7, "body"⟩, ⟨"body:62", "9", "2", 9, 8, "body"⟩, ⟨"body:63", "11", "", 11, 4, "body"⟩, ⟨"body:65", "77", "", 105, 0, "body"⟩, ⟨"body:67", "52", "", 79, 6, "body"⟩, ⟨"body:69", "76", "1", 104, 0, "body"⟩, ⟨"body:74", "66", "", 94, 0, "body"⟩, ⟨"body:74", "66", "", 94, 0, "body"⟩, ⟨"body:74", "67", "", 95, 0, "body"⟩, ⟨"body:75", "62", "", 90, 0, "body"⟩, ⟨"body:75", "64", "", 92, 0, "body"⟩]
def instr_241_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1923", 82), ("body:9", "Factories (Amendment) Ordinance, 1972", 962), ("body:10", "ACT-XLV-1860", 399), ("body:18", "Labour Laws (Amendment) Ordinance, 1972", 962), ("body:18", "Labour Laws (Amendment) Ordinance, 1972", 962), ("body:30", "Labour Laws (Amendment) Ordinance, 1972", 962), ("body:31", "Labour Laws (Amendment) Ordinance, 1972", 962), ("body:49C", "ACT-IV-1936", 84), ("body:59A", "Employment of Children Act, 1938", 962), ("body:79", "ACT-X-1897", 260)]
def instr_241_defRefs : List (String × String × Nat) :=
  []
def instr_241 : Instr :=
  { code := "ACT-XXV-1934",
    title := "Factories Act, 1934",
    year := 1934,
    sections := instr_241_sections,
    defs := instr_241_defs,
    internalRefs := instr_241_internalRefs,
    externalRefs := instr_241_externalRefs,
    defRefs := instr_241_defRefs }
theorem instr_241_missing_sec : internalMissingSectionFaults instr_241 = [] := by decide +kernel
theorem instr_241_omitted_sec : internalOmittedSectionFaults instr_241 = [] := by decide +kernel
theorem instr_241_missing_sub : internalMissingSubFaults instr_241 = [("body:61", "61", "b"), ("body:61", "61", "g")] := by decide +kernel
theorem instr_241_omitted_sub : internalOmittedSubFaults instr_241 = [] := by decide +kernel
theorem instr_241_external : externalFaults statuteIndex statuteIndexTree instr_241 = [("body:9", "Factories (Amendment) Ordinance, 1972"), ("body:18", "Labour Laws (Amendment) Ordinance, 1972"), ("body:18", "Labour Laws (Amendment) Ordinance, 1972"), ("body:30", "Labour Laws (Amendment) Ordinance, 1972"), ("body:31", "Labour Laws (Amendment) Ordinance, 1972"), ("body:59A", "Employment of Children Act, 1938")] := by decide +kernel
theorem instr_241_defrefs : defRefFaults instr_241 = [] := by decide +kernel
theorem instr_241_dup_secs : duplicateSectionKeys instr_241 = [] := by decide +kernel
def instr_241_dup_subs_expected_0 : List (String × String) := [("body:26", "1/d/i"), ("body:26", "1/d/ii")]
theorem instr_241_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_241_sections_0, [], [], [], []⟩ = instr_241_dup_subs_expected_0 := by decide +kernel
def instr_241_dup_subs_expected_1 : List (String × String) := [("body:33G", "a"), ("body:33G", "b")]
theorem instr_241_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_241_sections_1, [], [], [], []⟩ = instr_241_dup_subs_expected_1 := by decide +kernel
def instr_241_dup_subs_expected_2 : List (String × String) := []
theorem instr_241_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_241_sections_2, [], [], [], []⟩ = instr_241_dup_subs_expected_2 := by decide +kernel
theorem instr_241_dup_subs : duplicateSubPaths instr_241 = instr_241_dup_subs_expected_0 ++ (instr_241_dup_subs_expected_1 ++ (instr_241_dup_subs_expected_2)) := ((splitDupSub instr_241_sections_0 (instr_241_sections_1 ++ (instr_241_sections_2))).trans (appEq instr_241_dup_subs_0 ((splitDupSub instr_241_sections_1 (instr_241_sections_2)).trans (appEq instr_241_dup_subs_1 instr_241_dup_subs_2))))
theorem instr_241_body_gaps : bodySectionGaps instr_241 = [] := by decide +kernel

-- ACT-XIII-1855: Fatal Accidents Act, 1855
def instr_242_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"def:parent", .inForce⟩, ⟨"def:child", .inForce⟩]⟩]
def instr_242_defs : List String :=
  ["parent", "child"]
def instr_242_internalRefs : List InternalRef :=
  []
def instr_242_externalRefs : List (String × String × Nat) :=
  []
def instr_242_defRefs : List (String × String × Nat) :=
  []
def instr_242 : Instr :=
  { code := "ACT-XIII-1855",
    title := "Fatal Accidents Act, 1855",
    year := 1855,
    sections := instr_242_sections,
    defs := instr_242_defs,
    internalRefs := instr_242_internalRefs,
    externalRefs := instr_242_externalRefs,
    defRefs := instr_242_defRefs }
theorem instr_242_missing_sec : internalMissingSectionFaults instr_242 = [] := by decide +kernel
theorem instr_242_omitted_sec : internalOmittedSectionFaults instr_242 = [] := by decide +kernel
theorem instr_242_missing_sub : internalMissingSubFaults instr_242 = [] := by decide +kernel
theorem instr_242_omitted_sub : internalOmittedSubFaults instr_242 = [] := by decide +kernel
theorem instr_242_external : externalFaults statuteIndex statuteIndexTree instr_242 = [] := by decide +kernel
theorem instr_242_defrefs : defRefFaults instr_242 = [] := by decide +kernel
theorem instr_242_dup_secs : duplicateSectionKeys instr_242 = [] := by decide +kernel
theorem instr_242_dup_subs : duplicateSubPaths instr_242 = [] := by decide +kernel
theorem instr_242_body_gaps : bodySectionGaps instr_242 = [] := by decide +kernel

-- ACT-LXVIII-1975: Federal Board of Intermediate and Secondary Education Act, 1975
def instr_243_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:college", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:committee", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:head of an institution", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:headmistress", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:institution", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Intermediate college", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Intermediate education", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:principal", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:school", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Secondary education", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Secretary", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/da", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"6/ii", .inForce⟩, ⟨"6/iii", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩]⟩]
def instr_243_defs : List String :=
  ["Board", "Chairman", "college", "committee", "head of an institution", "headmistress", "institution", "Intermediate college", "Intermediate education", "prescribed", "principal", "school", "regulations", "Secondary education", "Secretary"]
def instr_243_internalRefs : List InternalRef :=
  [⟨"body:8", "8", "2/h", 7, 11, "body"⟩, ⟨"body:9", "9", "5", 8, 4, "body"⟩, ⟨"body:13", "13", "3", 12, 3, "body"⟩]
def instr_243_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-II-1924", 30), ("body:16", "ACT-XIX-1925", 359)]
def instr_243_defRefs : List (String × String × Nat) :=
  []
def instr_243 : Instr :=
  { code := "ACT-LXVIII-1975",
    title := "Federal Board of Intermediate and Secondary Education Act, 1975",
    year := 1975,
    sections := instr_243_sections,
    defs := instr_243_defs,
    internalRefs := instr_243_internalRefs,
    externalRefs := instr_243_externalRefs,
    defRefs := instr_243_defRefs }
theorem instr_243_missing_sec : internalMissingSectionFaults instr_243 = [] := by decide +kernel
theorem instr_243_omitted_sec : internalOmittedSectionFaults instr_243 = [] := by decide +kernel
theorem instr_243_missing_sub : internalMissingSubFaults instr_243 = [] := by decide +kernel
theorem instr_243_omitted_sub : internalOmittedSubFaults instr_243 = [] := by decide +kernel
theorem instr_243_external : externalFaults statuteIndex statuteIndexTree instr_243 = [] := by decide +kernel
theorem instr_243_defrefs : defRefFaults instr_243 = [] := by decide +kernel
theorem instr_243_dup_secs : duplicateSectionKeys instr_243 = [] := by decide +kernel
theorem instr_243_dup_subs : duplicateSubPaths instr_243 = [] := by decide +kernel
theorem instr_243_body_gaps : bodySectionGaps instr_243 = [] := by decide +kernel

-- ACT-IV-2007: Federal Board of Revenue Act, 2007
def instr_244_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .omitted⟩, ⟨"c", .inForce⟩, ⟨"def:Central Board of Revenue", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:employees", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:fiscal laws", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:human resource policy", .inForce⟩, ⟨"ha", .inForce⟩, ⟨"def:incentive", .inForce⟩, ⟨"ha/i", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"ja", .inForce⟩, ⟨"def:Policy Board", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"ka", .inForce⟩, ⟨"def:reward", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:regulations", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_244_defs : List String :=
  ["Board", "Central Board of Revenue", "Chairman", "Committee", "employees", "fiscal laws", "human resource policy", "incentive", "member", "person", "Policy Board", "prescribed", "reward", "rules", "regulations"]
def instr_244_internalRefs : List InternalRef :=
  [⟨"body:2", "6", "", 5, 16, "body"⟩, ⟨"body:20", "4", "", 3, 25, "body"⟩, ⟨"body:20", "5", "", 4, 14, "body"⟩, ⟨"body:20", "11", "", 10, 4, "body"⟩, ⟨"body:20", "13", "", 12, 0, "body"⟩, ⟨"body:20", "16", "", 15, 4, "body"⟩, ⟨"body:20", "18", "", 17, 0, "body"⟩, ⟨"body:20", "19", "", 18, 0, "body"⟩]
def instr_244_externalRefs : List (String × String × Nat) :=
  [("body:2", "Central Board of Revenue Act, 1924", 962), ("body:2", "Central Board of Revenue Act, 1924", 962), ("body:2", "ACT-IV-1969", 87), ("body:2", "ACT-VII-1990", 228), ("body:2", "ORD-XLIX-2001", 824), ("body:2", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 950), ("body:3", "Central Board of Revenue Act, 1924", 962), ("body:15", "Central Board of Revenue Act 1924", 962), ("body:23", "Central Board of Revenue Act, 1924", 962)]
def instr_244_defRefs : List (String × String × Nat) :=
  []
def instr_244 : Instr :=
  { code := "ACT-IV-2007",
    title := "Federal Board of Revenue Act, 2007",
    year := 2007,
    sections := instr_244_sections,
    defs := instr_244_defs,
    internalRefs := instr_244_internalRefs,
    externalRefs := instr_244_externalRefs,
    defRefs := instr_244_defRefs }
theorem instr_244_missing_sec : internalMissingSectionFaults instr_244 = [] := by decide +kernel
theorem instr_244_omitted_sec : internalOmittedSectionFaults instr_244 = [] := by decide +kernel
theorem instr_244_missing_sub : internalMissingSubFaults instr_244 = [] := by decide +kernel
theorem instr_244_omitted_sub : internalOmittedSubFaults instr_244 = [] := by decide +kernel
theorem instr_244_external : externalFaults statuteIndex statuteIndexTree instr_244 = [("body:2", "Central Board of Revenue Act, 1924"), ("body:2", "Central Board of Revenue Act, 1924"), ("body:3", "Central Board of Revenue Act, 1924"), ("body:15", "Central Board of Revenue Act 1924"), ("body:23", "Central Board of Revenue Act, 1924")] := by decide +kernel
theorem instr_244_defrefs : defRefFaults instr_244 = [] := by decide +kernel
theorem instr_244_dup_secs : duplicateSectionKeys instr_244 = [] := by decide +kernel
theorem instr_244_dup_subs : duplicateSubPaths instr_244 = [] := by decide +kernel
theorem instr_244_body_gaps : bodySectionGaps instr_244 = [] := by decide +kernel

-- ACT-IV-2007-2: Federal Board of Revenue Act, 2007 (extracted from Finance Act, 2007)
def instr_245_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .omitted⟩, ⟨"c", .inForce⟩, ⟨"def:Central Board of Revenue", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:employees", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:fiscal laws", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:human resource policy", .inForce⟩, ⟨"ha", .inForce⟩, ⟨"def:incentive", .inForce⟩, ⟨"ha/i", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"ja", .omitted⟩, ⟨"k", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"ka", .inForce⟩, ⟨"def:reward", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:regulations", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .omitted, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_245_defs : List String :=
  ["Board", "Central Board of Revenue", "Chairman", "Committee", "employees", "fiscal laws", "human resource policy", "incentive", "member", "person", "prescribed", "reward", "rules", "regulations"]
def instr_245_internalRefs : List InternalRef :=
  [⟨"body:20", "4", "", 3, 25, "body"⟩, ⟨"body:20", "5", "", 4, 14, "body"⟩, ⟨"body:20", "11", "", 10, 4, "body"⟩, ⟨"body:20", "13", "", 12, 0, "body"⟩, ⟨"body:20", "16", "", 15, 4, "body"⟩, ⟨"body:20", "18", "", 17, 0, "body"⟩, ⟨"body:20", "19", "", 18, 0, "body"⟩]
def instr_245_externalRefs : List (String × String × Nat) :=
  [("body:2", "Central Board of Revenue Act, 1924", 962), ("body:2", "ACT-IV-2007", 90), ("body:2", "Central Board of Revenue Act, 1924", 962), ("body:2", "ACT-IV-1969", 87), ("body:2", "ACT-VII-1990", 228), ("body:2", "ORD-XLIX-2001", 824), ("body:2", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 950), ("body:3", "Central Board of Revenue Act, 1924", 962), ("body:15", "Central Board of Revenue Act 1924", 962), ("body:23", "Central Board of Revenue Act, 1924", 962), ("body:25", "Federal Board of Revenue (Amendment) Act, 2026", 962), ("body:25", "Federal Board of Revenue (Amendment) Act, 2026", 962)]
def instr_245_defRefs : List (String × String × Nat) :=
  []
def instr_245 : Instr :=
  { code := "ACT-IV-2007-2",
    title := "Federal Board of Revenue Act, 2007 (extracted from Finance Act, 2007)",
    year := 2007,
    sections := instr_245_sections,
    defs := instr_245_defs,
    internalRefs := instr_245_internalRefs,
    externalRefs := instr_245_externalRefs,
    defRefs := instr_245_defRefs }
theorem instr_245_missing_sec : internalMissingSectionFaults instr_245 = [] := by decide +kernel
theorem instr_245_omitted_sec : internalOmittedSectionFaults instr_245 = [] := by decide +kernel
theorem instr_245_missing_sub : internalMissingSubFaults instr_245 = [] := by decide +kernel
theorem instr_245_omitted_sub : internalOmittedSubFaults instr_245 = [] := by decide +kernel
theorem instr_245_external : externalFaults statuteIndex statuteIndexTree instr_245 = [("body:2", "Central Board of Revenue Act, 1924"), ("body:2", "Central Board of Revenue Act, 1924"), ("body:3", "Central Board of Revenue Act, 1924"), ("body:15", "Central Board of Revenue Act 1924"), ("body:23", "Central Board of Revenue Act, 1924"), ("body:25", "Federal Board of Revenue (Amendment) Act, 2026"), ("body:25", "Federal Board of Revenue (Amendment) Act, 2026")] := by decide +kernel
theorem instr_245_defrefs : defRefFaults instr_245 = [] := by decide +kernel
theorem instr_245_dup_secs : duplicateSectionKeys instr_245 = [] := by decide +kernel
theorem instr_245_dup_subs : duplicateSubPaths instr_245 = [] := by decide +kernel
theorem instr_245_body_gaps : bodySectionGaps instr_245 = [] := by decide +kernel

-- PO-3-2025: Federal Constitutional Court Judges (Leave, Pension and Privileges) Order, 2025
def instr_246_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:acting Chief Justice", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:acting Judge", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:actual service", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chief Justice", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:High Court", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Judge", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Judge of a High Court", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:service as Judge", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:service for pension", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Federal Constitutional Court", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:vacation", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"i/a", .inForce⟩, ⟨"i/b", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "20A", .inForce, []⟩,
   ⟨"body", "20B", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_246_defs : List String :=
  ["acting Chief Justice", "acting Judge", "actual service", "Chief Justice", "High Court", "Judge", "Judge of a High Court", "service as Judge", "service for pension", "Federal Constitutional Court", "vacation"]
def instr_246_internalRefs : List InternalRef :=
  []
def instr_246_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962), ("body:16", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_246_defRefs : List (String × String × Nat) :=
  []
def instr_246 : Instr :=
  { code := "PO-3-2025",
    title := "Federal Constitutional Court Judges (Leave, Pension and Privileges) Order, 2025",
    year := 2025,
    sections := instr_246_sections,
    defs := instr_246_defs,
    internalRefs := instr_246_internalRefs,
    externalRefs := instr_246_externalRefs,
    defRefs := instr_246_defRefs }
theorem instr_246_missing_sec : internalMissingSectionFaults instr_246 = [] := by decide +kernel
theorem instr_246_omitted_sec : internalOmittedSectionFaults instr_246 = [] := by decide +kernel
theorem instr_246_missing_sub : internalMissingSubFaults instr_246 = [] := by decide +kernel
theorem instr_246_omitted_sub : internalOmittedSubFaults instr_246 = [] := by decide +kernel
theorem instr_246_external : externalFaults statuteIndex statuteIndexTree instr_246 = [("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:16", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_246_defrefs : defRefFaults instr_246 = [] := by decide +kernel
theorem instr_246_dup_secs : duplicateSectionKeys instr_246 = [] := by decide +kernel
theorem instr_246_dup_subs : duplicateSubPaths instr_246 = [] := by decide +kernel
theorem instr_246_body_gaps : bodySectionGaps instr_246 = [23] := by decide +kernel

-- ACT-II-2014: Federal Court (Repeal) Act, 2014
def instr_247_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩]
def instr_247_defs : List String :=
  []
def instr_247_internalRefs : List InternalRef :=
  []
def instr_247_externalRefs : List (String × String × Nat) :=
  [("body:2", "Federal Court Act, 1937", 962)]
def instr_247_defRefs : List (String × String × Nat) :=
  []
def instr_247 : Instr :=
  { code := "ACT-II-2014",
    title := "Federal Court (Repeal) Act, 2014",
    year := 2014,
    sections := instr_247_sections,
    defs := instr_247_defs,
    internalRefs := instr_247_internalRefs,
    externalRefs := instr_247_externalRefs,
    defRefs := instr_247_defRefs }
theorem instr_247_missing_sec : internalMissingSectionFaults instr_247 = [] := by decide +kernel
theorem instr_247_omitted_sec : internalOmittedSectionFaults instr_247 = [] := by decide +kernel
theorem instr_247_missing_sub : internalMissingSubFaults instr_247 = [] := by decide +kernel
theorem instr_247_omitted_sub : internalOmittedSubFaults instr_247 = [] := by decide +kernel
theorem instr_247_external : externalFaults statuteIndex statuteIndexTree instr_247 = [("body:2", "Federal Court Act, 1937")] := by decide +kernel
theorem instr_247_defrefs : defRefFaults instr_247 = [] := by decide +kernel
theorem instr_247_dup_secs : duplicateSectionKeys instr_247 = [] := by decide +kernel
theorem instr_247_dup_subs : duplicateSubPaths instr_247 = [] := by decide +kernel
theorem instr_247_body_gaps : bodySectionGaps instr_247 = [] := by decide +kernel

-- ACT-II-1969: Federal Employees Benevolent Fund and Group Insurance Act,1969
def instr_248_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:Article", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:Benevolent Fund", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:employee", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/e/i", .inForce⟩, ⟨"4/e/ii", .inForce⟩, ⟨"4/e/iii", .inForce⟩, ⟨"4/e/iv", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:family", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:Insurance Fund", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:pay", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/expl", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14A", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "15A", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩]
def instr_248_defs : List String :=
  ["Article", "Benevolent Fund", "Board", "employee", "family", "Insurance Fund", "pay", "prescribed", "rules"]
def instr_248_internalRefs : List InternalRef :=
  [⟨"body:2", "11", "", 10, 8, "body"⟩, ⟨"body:2", "4", "", 3, 7, "body"⟩, ⟨"body:2", "17", "", 18, 5, "body"⟩, ⟨"body:12", "13", "", 12, 15, "body"⟩, ⟨"body:13", "13", "5/a", 12, 11, "body"⟩, ⟨"body:14", "13", "", 12, 15, "body"⟩, ⟨"body:17", "15", "", 15, 0, "body"⟩, ⟨"body:17", "16", "", 17, 0, "body"⟩, ⟨"body:17", "17", "4", 18, 3, "body"⟩]
def instr_248_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:22", "Income-tax Act, 1922", 962)]
def instr_248_defRefs : List (String × String × Nat) :=
  []
def instr_248 : Instr :=
  { code := "ACT-II-1969",
    title := "Federal Employees Benevolent Fund and Group Insurance Act,1969",
    year := 1969,
    sections := instr_248_sections,
    defs := instr_248_defs,
    internalRefs := instr_248_internalRefs,
    externalRefs := instr_248_externalRefs,
    defRefs := instr_248_defRefs }
theorem instr_248_missing_sec : internalMissingSectionFaults instr_248 = [] := by decide +kernel
theorem instr_248_omitted_sec : internalOmittedSectionFaults instr_248 = [] := by decide +kernel
theorem instr_248_missing_sub : internalMissingSubFaults instr_248 = [] := by decide +kernel
theorem instr_248_omitted_sub : internalOmittedSubFaults instr_248 = [] := by decide +kernel
theorem instr_248_external : externalFaults statuteIndex statuteIndexTree instr_248 = [("body:2", "the Constitution"), ("body:22", "Income-tax Act, 1922")] := by decide +kernel
theorem instr_248_defrefs : defRefFaults instr_248 = [] := by decide +kernel
theorem instr_248_dup_secs : duplicateSectionKeys instr_248 = [] := by decide +kernel
theorem instr_248_dup_subs : duplicateSubPaths instr_248 = [("body:2", "4/d"), ("body:2", "4/a"), ("body:2", "4/b"), ("body:2", "4/c")] := by decide +kernel
theorem instr_248_body_gaps : bodySectionGaps instr_248 = [] := by decide +kernel

-- PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026: Federal Excise Act, 2005 (Same as on the official website of FBR dated 30-06-2026)
def instr_249_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:adjudicating authority", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:adjustment", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"def:algorithmic settlement mechanism", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:Appellate Tribunal", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"def:Chief Commissioner", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:Commissioner", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:conveyance", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:default surcharge", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:distributor", .inForce⟩, ⟨"8A", .inForce⟩, ⟨"8B", .inForce⟩, ⟨"def:dutiable goods", .inForce⟩, ⟨"8C", .inForce⟩, ⟨"def:dutiable supply", .inForce⟩, ⟨"8D", .inForce⟩, ⟨"def:dutiable services", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:duty", .inForce⟩, ⟨"9A", .inForce⟩, ⟨"def:duty due", .inForce⟩, ⟨"9B", .inForce⟩, ⟨"def:electronic invoicing system", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:establishment", .inForce⟩, ⟨"11", .inForce⟩, ⟨"def:factory", .inForce⟩, ⟨"12", .inForce⟩, ⟨"def:Officer of Inland Revenue", .inForce⟩, ⟨"12A", .inForce⟩, ⟨"def:franchise", .inForce⟩, ⟨"13", .inForce⟩, ⟨"def:goods", .inForce⟩, ⟨"14", .inForce⟩, ⟨"def:goods insurance", .inForce⟩, ⟨"15", .inForce⟩, ⟨"def:export", .inForce⟩, ⟨"15A", .inForce⟩, ⟨"def:KIBOR", .inForce⟩, ⟨"16", .inForce⟩, ⟨"def:manufacture", .inForce⟩, ⟨"16/a", .inForce⟩, ⟨"16/b", .inForce⟩, ⟨"16/b/i", .inForce⟩, ⟨"16/b/ii", .inForce⟩, ⟨"16/c", .inForce⟩, ⟨"16/prov", .inForce⟩, ⟨"16A", .inForce⟩, ⟨"def:non-fund banking services", .inForce⟩, ⟨"def:National faceless centre", .inForce⟩, ⟨"17", .inForce⟩, ⟨"def:non-tariff area", .inForce⟩, ⟨"18", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"19", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"19A", .inForce⟩, ⟨"def:property developers or promoters", .inForce⟩, ⟨"19B", .inForce⟩, ⟨"def:production monitoring system", .inForce⟩, ⟨"20", .inForce⟩, ⟨"def:registered person", .inForce⟩, ⟨"21", .inForce⟩, ⟨"21A", .inForce⟩, ⟨"def:sales tax mode", .inForce⟩, ⟨"22", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"23", .inForce⟩, ⟨"def:services", .inForce⟩, ⟨"23A", .inForce⟩, ⟨"def:supply", .inForce⟩, ⟨"24", .inForce⟩, ⟨"def:tariff area", .inForce⟩, ⟨"24A", .inForce⟩, ⟨"def:un-manufactured tobacco", .inForce⟩, ⟨"24B", .inForce⟩, ⟨"def:whistleblower", .inForce⟩, ⟨"25", .inForce⟩, ⟨"def:wholesale dealer", .inForce⟩, ⟨"26", .inForce⟩, ⟨"def:zero-rated", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"3B", .inForce⟩, ⟨"3B/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5A", .inForce⟩, ⟨"5A/expl", .inForce⟩]⟩,
   ⟨"body", "3A", .omitted, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2AB", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩]⟩,
   ⟨"body", "14A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "14B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "14C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/da", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def instr_249_sections_1 : List Section :=
  [⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/prov", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10A", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩]⟩,
   ⟨"body", "19A", .omitted, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "21A", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/ea", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/fa", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1AA", .inForce⟩, ⟨"1AB", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"1C", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/aa", .inForce⟩, ⟨"2/aa/i", .inForce⟩, ⟨"2/aa/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "29A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .omitted, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"1B/a", .inForce⟩, ⟨"1B/b", .inForce⟩, ⟨"1B/c", .inForce⟩, ⟨"1B/d", .inForce⟩, ⟨"1B/e", .inForce⟩, ⟨"1C", .inForce⟩, ⟨"1C/a", .inForce⟩, ⟨"1C/a/i", .inForce⟩, ⟨"1C/a/ii", .inForce⟩, ⟨"1C/b", .inForce⟩, ⟨"1C/b/i", .inForce⟩, ⟨"1C/b/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "33A", .omitted, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "34A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34AA", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩]⟩,
   ⟨"body", "34AB", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "42A", .inForce, []⟩,
   ⟨"body", "42B", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "42C", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"body", "42D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "43A", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "44A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "45A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "45AA", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_249_sections_2 : List Section :=
  [⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2B", .inForce⟩, ⟨"2C", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"3A/a", .inForce⟩, ⟨"3A/b", .inForce⟩, ⟨"3A/c", .inForce⟩, ⟨"3A/d", .inForce⟩, ⟨"3A/e", .inForce⟩, ⟨"3A/e/i", .inForce⟩, ⟨"3A/e/ii", .inForce⟩, ⟨"3A/expl", .inForce⟩, ⟨"3A/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "47A", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "47AB", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "47B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "47C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"sch1", "9", .inForce, []⟩,
   ⟨"sch1", "10", .inForce, [⟨"53", .inForce⟩, ⟨"53/a", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"a", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "57", .omitted, []⟩,
   ⟨"sch1", "58", .omitted, []⟩,
   ⟨"sch1", "59", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/a/i", .inForce⟩, ⟨"4/a/ii", .inForce⟩, ⟨"4/a/iii", .omitted⟩, ⟨"4/expl", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"sch2", "5", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"sch3", "25", .inForce, []⟩,
   ⟨"sch3", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch3", "2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"ii/a", .inForce⟩, ⟨"ii/b", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_249_sections : List Section :=
  instr_249_sections_0 ++ (instr_249_sections_1 ++ (instr_249_sections_2))
def instr_249_defs : List String :=
  ["adjudicating authority", "adjustment", "algorithmic settlement mechanism", "Appellate Tribunal", "Chief Commissioner", "Commissioner", "conveyance", "default surcharge", "distributor", "dutiable goods", "dutiable supply", "dutiable services", "duty", "duty due", "electronic invoicing system", "establishment", "factory", "Officer of Inland Revenue", "franchise", "goods", "goods insurance", "export", "KIBOR", "manufacture", "non-fund banking services", "National faceless centre", "non-tariff area", "person", "prescribed", "property developers or promoters", "production monitoring system", "registered person", "sales tax mode", "Schedule", "services", "supply", "tariff area", "un-manufactured tobacco", "whistleblower", "wholesale dealer", "zero-rated"]
def instr_249_internalRefs : List InternalRef :=
  [⟨"body:2", "29", "", 35, 34, "body"⟩, ⟨"body:2", "29", "", 35, 34, "body"⟩, ⟨"body:2", "8", "", 9, 3, "body"⟩, ⟨"body:2", "4", "", 4, 10, "body"⟩, ⟨"body:2", "49", "", 72, 2, "body"⟩, ⟨"body:2", "29", "", 35, 34, "body"⟩, ⟨"body:2", "5", "", 5, 3, "body"⟩, ⟨"body:3", "6", "3", 6, 4, "body"⟩, ⟨"body:3", "3", "1/a", 2, 1, "body"⟩, ⟨"body:3", "3", "1/b", 2, 2, "body"⟩, ⟨"body:3", "3", "1/c", 2, 3, "body"⟩, ⟨"body:3", "3", "1/d", 2, 4, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "3", 2, 7, "body"⟩, ⟨"body:3", "3", "4", 2, 13, "body"⟩, ⟨"body:3", "3", "5", 2, 14, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "1", 4, 0, "body"⟩, ⟨"body:5", "3", "", 2, 22, "body"⟩, ⟨"body:5", "6", "", 6, 5, "body"⟩, ⟨"body:5", "5", "1", 5, 0, "body"⟩, ⟨"body:5", "5", "2", 5, 1, "body"⟩, ⟨"body:6", "6", "1", 6, 0, "body"⟩, ⟨"body:6", "6", "1", 6, 0, "body"⟩, ⟨"body:6", "6", "1", 6, 0, "body"⟩, ⟨"body:14", "14", "1", 15, 0, "body"⟩, ⟨"body:14", "14", "2", 15, 1, "body"⟩, ⟨"body:14", "14", "3", 15, 3, "body"⟩, ⟨"body:14B", "14B", "2", 17, 1, "body"⟩, ⟨"body:14C", "14C", "1", 18, 0, "body"⟩, ⟨"body:16", "3", "", 2, 22, "body"⟩, ⟨"body:16", "6", "", 6, 5, "body"⟩, ⟨"body:16", "8", "", 9, 3, "body"⟩, ⟨"body:16", "16", "2", 20, 2, "body"⟩, ⟨"body:16", "16", "2", 20, 2, "body"⟩, ⟨"body:16", "16", "5", 20, 5, "body"⟩, ⟨"body:17", "17", "1", 21, 0, "body"⟩, ⟨"body:17", "17", "2", 21, 9, "body"⟩, ⟨"body:18", "18", "1", 22, 0, "body"⟩, ⟨"body:19", "4", "1", 4, 0, "body"⟩, ⟨"body:19", "19", "2/b", 23, 4, "body"⟩, ⟨"body:21", "21", "1", 26, 0, "body"⟩, ⟨"body:21", "21", "1", 26, 0, "body"⟩, ⟨"body:21", "21", "6", 26, 5, "body"⟩, ⟨"body:22", "22", "1", 28, 0, "body"⟩, ⟨"body:22", "22", "2", 28, 2, "body"⟩, ⟨"body:22", "22", "2", 28, 2, "body"⟩, ⟨"body:22", "22", "3", 28, 3, "body"⟩, ⟨"body:22", "22", "4", 28, 5, "body"⟩, ⟨"body:22", "22", "10", 28, 11, "body"⟩, ⟨"body:22", "22", "6", 28, 7, "body"⟩, ⟨"body:22", "22", "8", 28, 9, "body"⟩, ⟨"body:26", "45A", "", 63, 3, "body"⟩, ⟨"body:27", "45A", "", 63, 3, "body"⟩, ⟨"body:27", "19", "10", 23, 21, "body"⟩, ⟨"body:27", "19", "", 23, 26, "body"⟩, ⟨"body:27", "45A", "", 63, 3, "body"⟩, ⟨"body:27", "26", "", 32, 2, "body"⟩, ⟨"body:27", "27", "1", 33, 0, "body"⟩, ⟨"body:28", "28", "1", 34, 0, "body"⟩, ⟨"body:29", "29", "1", 35, 0, "body"⟩, ⟨"body:29A", "29", "", 35, 34, "body"⟩, ⟨"body:29A", "29", "", 35, 34, "body"⟩, ⟨"body:29A", "29", "", 35, 34, "body"⟩, ⟨"body:33", "33", "1", 40, 0, "body"⟩, ⟨"body:33", "33", "1C", 40, 8, "body"⟩, ⟨"body:33", "33", "1", 40, 0, "body"⟩, ⟨"body:34", "35", "", 46, 4, "body"⟩, ⟨"body:34", "33", "5", 40, 19, "body"⟩, ⟨"body:34AA", "34AA", "1", 44, 0, "body"⟩, ⟨"body:34AB", "34", "1", 42, 0, "body"⟩, ⟨"body:34AB", "34A", "1", 43, 0, "body"⟩, ⟨"body:35", "35", "", 46, 4, "body"⟩, ⟨"body:35", "45", "", 62, 3, "body"⟩, ⟨"body:35", "46", "", 65, 26, "body"⟩, ⟨"body:35", "42B", "", 55, 4, "body"⟩, ⟨"body:35", "42B", "", 55, 4, "body"⟩, ⟨"body:35", "35", "1", 46, 0, "body"⟩, ⟨"body:35", "35", "1", 46, 0, "body"⟩, ⟨"body:37", "33", "", 40, 20, "body"⟩, ⟨"body:37", "37", "1", 48, 0, "body"⟩, ⟨"body:37", "37", "1", 48, 0, "body"⟩, ⟨"body:37", "37", "2", 48, 1, "body"⟩, ⟨"body:38", "38", "1/a", 49, 1, "body"⟩, ⟨"body:40", "40", "1", 51, 0, "body"⟩, ⟨"body:42B", "46", "", 65, 26, "body"⟩, ⟨"body:42B", "42B", "1", 55, 0, "body"⟩, ⟨"body:43", "29", "", 35, 34, "body"⟩, ⟨"body:44A", "44", "", 60, 3, "body"⟩, ⟨"body:45A", "45A", "2", 63, 1, "body"⟩, ⟨"body:46", "14", "2", 15, 1, "body"⟩, ⟨"body:46", "14", "1", 15, 0, "body"⟩, ⟨"body:46", "19", "", 23, 26, "body"⟩, ⟨"body:46", "14", "1", 15, 0, "body"⟩, ⟨"body:46", "14", "1", 15, 0, "body"⟩, ⟨"body:46", "23", "", 29, 4, "body"⟩, ⟨"body:46", "45", "", 62, 3, "body"⟩, ⟨"body:46", "46", "1", 65, 0, "body"⟩, ⟨"body:46", "46", "2", 65, 1, "body"⟩, ⟨"body:46", "46", "3", 65, 5, "body"⟩, ⟨"body:46", "46", "2", 65, 1, "body"⟩, ⟨"body:47", "47", "2/b", 66, 7, "body"⟩, ⟨"body:47", "47", "1", 66, 0, "body"⟩, ⟨"body:47AB", "47B", "", 69, 2, "body"⟩, ⟨"body:47AB", "47AB", "1", 68, 0, "body"⟩, ⟨"body:47AB", "47AB", "1", 68, 0, "body"⟩, ⟨"body:47C", "29", "2/a", 35, 20, "body"⟩, ⟨"body:47C", "29", "2/a", 35, 20, "body"⟩, ⟨"body:48", "1", "3", 0, 2, "body"⟩, ⟨"body:49", "49", "1", 72, 0, "body"⟩, ⟨"sch1:1", "3", "1/e", 2, 5, "body"⟩]
def instr_249_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-VII-1990", 228), ("body:2", "ORD-XLIX-2001", 824), ("body:2", "ORD-XLIX-2001", 824), ("body:2", "ACT-VII-1990", 228), ("body:2", "ACT-VII-1990", 228), ("body:2", "Federal Excise Act, 1990", 962), ("body:3", "ACT-IV-1969", 87), ("body:3", "ACT-IV-1969", 87), ("body:7", "ACT-VII-1990", 228), ("body:7A", "ACT-VII-1990", 228), ("body:7A", "ACT-VII-1990", 228), ("body:12", "ACT-VII-1990", 228), ("body:12", "ACT-IV-1969", 87), ("body:12", "ACT-VII-1990", 228), ("body:13", "ACT-VII-1990", 228), ("body:13", "ACT-VII-1990", 228), ("body:13", "ACT-VII-1990", 228), ("body:15", "ACT-IV-1969", 87), ("body:18", "ACT-VII-1990", 228), ("body:21", "ACT-V-1898", 164), ("body:21", "ACT-V-1898", 164), ("body:21", "ACT-V-1898", 164), ("body:21A", "ACT-V-1898", 164), ("body:22", "ACT-V-1898", 164), ("body:22", "ACT-V-1898", 164), ("body:23", "ACT-V-1908", 165), ("body:23", "ACT-V-1908", 165), ("body:23", "ACT-XLV-1860", 399), ("body:23", "ACT-XLV-1860", 399), ("body:25", "ACT-V-1898", 164), ("body:34", "ORD-XLIX-2001", 824), ("body:34", "ORD-XLIX-2001", 824), ("body:34", "ORD-XLIX-2001", 824), ("body:34A", "ORD-XLIX-2001", 824), ("body:34AA", "Finance Act 2026", 962), ("body:34AB", "Tax Laws (Amendment) Act, 2024", 962), ("body:38", "ACT-VII-2023", 236), ("body:38", "ORD-XLIX-2001", 824), ("body:46", "ORD-X-1961", 775), ("body:46", "ACT-XIV-1966", 342), ("body:47", "ORD-XLIX-2001", 824), ("body:47", "ACT-V-1908", 165), ("body:47", "ACT-V-1908", 165), ("body:47A", "ORD-XLIX-2001", 824), ("body:47AB", "ORD-VIII-2000", 771), ("body:47AB", "ORD-XVIII-1979", 846), ("body:47B", "ORD-XLIX-2001", 824), ("body:47B", "Freedom of Information Ordinance, 2002", 962), ("body:47C", "Finance Act, 2017", 962), ("body:48", "Central Excises Act, 1944", 962), ("sch1:2", "ACT-IV-1969", 87), ("sch1:59", "ACT-VII-1990", 228), ("sch1:59", "ACT-VII-1990", 228), ("sch3:25", "ACT-XXXV-2022", 642), ("sch3:25", "ACT-VII-1990", 228), ("sch3:25", "ACT-VII-1990", 228), ("sch3:25", "ACT-IV-1969", 87), ("sch3:25", "ORD-XLIX-2001", 824), ("sch3:2", "ACT-XXXV-2022", 642)]
def instr_249_defRefs : List (String × String × Nat) :=
  []
def instr_249 : Instr :=
  { code := "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026",
    title := "Federal Excise Act, 2005 (Same as on the official website of FBR dated 30-06-2026)",
    year := 2005,
    sections := instr_249_sections,
    defs := instr_249_defs,
    internalRefs := instr_249_internalRefs,
    externalRefs := instr_249_externalRefs,
    defRefs := instr_249_defRefs }
theorem instr_249_missing_sec : internalMissingSectionFaults instr_249 = [] := by decide +kernel
theorem instr_249_omitted_sec : internalOmittedSectionFaults instr_249 = [] := by decide +kernel
theorem instr_249_missing_sub : internalMissingSubFaults instr_249 = [] := by decide +kernel
theorem instr_249_omitted_sub : internalOmittedSubFaults instr_249 = [] := by decide +kernel
theorem instr_249_external : externalFaults statuteIndex statuteIndexTree instr_249 = [("body:2", "Federal Excise Act, 1990"), ("body:34AA", "Finance Act 2026"), ("body:34AB", "Tax Laws (Amendment) Act, 2024"), ("body:47B", "Freedom of Information Ordinance, 2002"), ("body:47C", "Finance Act, 2017"), ("body:48", "Central Excises Act, 1944")] := by decide +kernel
theorem instr_249_defrefs : defRefFaults instr_249 = [] := by decide +kernel
theorem instr_249_dup_secs : duplicateSectionKeys instr_249 = ["sch1:2"] := by decide +kernel
def instr_249_dup_subs_expected_0 : List (String × String) := [("body:14", "4")]
theorem instr_249_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_249_sections_0, [], [], [], []⟩ = instr_249_dup_subs_expected_0 := by decide +kernel
def instr_249_dup_subs_expected_1 : List (String × String) := [("body:42C", "1")]
theorem instr_249_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_249_sections_1, [], [], [], []⟩ = instr_249_dup_subs_expected_1 := by decide +kernel
def instr_249_dup_subs_expected_2 : List (String × String) := [("sch1:2", "b"), ("sch1:2", "c"), ("sch1:2", "a"), ("sch1:59", "i"), ("sch1:59", "ii"), ("sch1:59", "2"), ("sch1:59", "1"), ("sch1:1", "1"), ("sch1:1", "2"), ("sch1:1", "3"), ("sch1:1", "4"), ("sch1:1", "4/a"), ("sch1:1", "4/a"), ("sch1:1", "4/b"), ("sch1:1", "4/c"), ("sch1:1", "1"), ("sch1:1", "2"), ("sch1:1", "3"), ("sch1:1", "4"), ("sch1:1", "1"), ("sch1:1", "2"), ("sch1:1", "3"), ("sch1:1", "4"), ("sch1:1", "1"), ("sch1:1", "2"), ("sch1:1", "3"), ("sch1:1", "4"), ("sch1:1", "1"), ("sch3:2", "1"), ("sch3:2", "2"), ("sch3:2", "3")]
theorem instr_249_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_249_sections_2, [], [], [], []⟩ = instr_249_dup_subs_expected_2 := by decide +kernel
theorem instr_249_dup_subs : duplicateSubPaths instr_249 = instr_249_dup_subs_expected_0 ++ (instr_249_dup_subs_expected_1 ++ (instr_249_dup_subs_expected_2)) := ((splitDupSub instr_249_sections_0 (instr_249_sections_1 ++ (instr_249_sections_2))).trans (appEq instr_249_dup_subs_0 ((splitDupSub instr_249_sections_1 (instr_249_sections_2)).trans (appEq instr_249_dup_subs_1 instr_249_dup_subs_2))))
theorem instr_249_body_gaps : bodySectionGaps instr_249 = [] := by decide +kernel

-- ACT-IV-2020: Federal Government Employees Housing Authority Act, 2020.
def instr_250_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Deputy Commissioner", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Director General", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Executive Board", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Foundation", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:land", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:registered member", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:scheme", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:specified area", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:specified groups", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_250_defs : List String :=
  ["Authority", "Chairman", "Deputy Commissioner", "Director General", "Executive Board", "Foundation", "land", "member", "prescribed", "registered member", "regulations", "rules", "scheme", "specified area", "specified groups"]
def instr_250_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 5, "body"⟩, ⟨"body:2", "6", "", 5, 10, "body"⟩, ⟨"body:2", "4", "", 3, 13, "body"⟩, ⟨"body:7", "7", "2", 6, 1, "body"⟩, ⟨"body:13", "12", "", 11, 13, "body"⟩, ⟨"body:14", "13", "", 12, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "2", 13, 1, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:15", "14", "", 13, 4, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:16", "15", "1", 14, 0, "body"⟩, ⟨"body:16", "12", "", 11, 13, "body"⟩, ⟨"body:17", "15", "", 14, 8, "body"⟩, ⟨"body:17", "14", "", 13, 4, "body"⟩, ⟨"body:19", "15", "", 14, 8, "body"⟩, ⟨"body:19", "19", "3", 18, 2, "body"⟩, ⟨"body:20", "19", "", 18, 6, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:22", "22", "1", 21, 0, "body"⟩, ⟨"body:22", "22", "2", 21, 1, "body"⟩, ⟨"body:28", "3", "1", 2, 0, "body"⟩, ⟨"body:28", "28", "1", 27, 0, "body"⟩]
def instr_250_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-I-1894", 5), ("body:12", "ACT-I-1894", 5), ("body:20", "ACT-V-1908", 165), ("body:20", "ACT-V-1898", 164), ("body:20", "ACT-V-1898", 164), ("body:20", "ACT-XLV-1860", 399), ("body:20", "ACT-XLV-1860", 399), ("body:22", "ACT-V-1898", 164), ("body:32", "ACT-XLV-1860", 399), ("body:32", "ACT-V-1898", 164), ("body:32", "ACT-V-1908", 165), ("body:32", "PO-X-1984", 961), ("body:32", "ACT-I-1894", 5)]
def instr_250_defRefs : List (String × String × Nat) :=
  []
def instr_250 : Instr :=
  { code := "ACT-IV-2020",
    title := "Federal Government Employees Housing Authority Act, 2020.",
    year := 2020,
    sections := instr_250_sections,
    defs := instr_250_defs,
    internalRefs := instr_250_internalRefs,
    externalRefs := instr_250_externalRefs,
    defRefs := instr_250_defRefs }
theorem instr_250_missing_sec : internalMissingSectionFaults instr_250 = [] := by decide +kernel
theorem instr_250_omitted_sec : internalOmittedSectionFaults instr_250 = [] := by decide +kernel
theorem instr_250_missing_sub : internalMissingSubFaults instr_250 = [] := by decide +kernel
theorem instr_250_omitted_sub : internalOmittedSubFaults instr_250 = [] := by decide +kernel
theorem instr_250_external : externalFaults statuteIndex statuteIndexTree instr_250 = [] := by decide +kernel
theorem instr_250_defrefs : defRefFaults instr_250 = [] := by decide +kernel
theorem instr_250_dup_secs : duplicateSectionKeys instr_250 = [] := by decide +kernel
theorem instr_250_dup_subs : duplicateSubPaths instr_250 = [] := by decide +kernel
theorem instr_250_body_gaps : bodySectionGaps instr_250 = [] := by decide +kernel

-- ORD-LIV-1965: Federal Government Lands and Buildings (Recovery of Possession) Ordinance, 1965
def instr_251_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:building", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:land", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:lessee", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:licensee", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:unauthorized occupant", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩]
def instr_251_defs : List String :=
  ["building", "land", "lessee", "licensee", "unauthorized occupant"]
def instr_251_internalRefs : List InternalRef :=
  [⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "3", "", 2, 1, "body"⟩, ⟨"body:6", "4", "", 3, 3, "body"⟩, ⟨"body:6", "5", "", 4, 2, "body"⟩, ⟨"body:7", "3", "", 2, 1, "body"⟩, ⟨"body:7", "5", "", 4, 2, "body"⟩, ⟨"body:7", "3", "", 2, 1, "body"⟩, ⟨"body:7", "5", "", 4, 2, "body"⟩, ⟨"body:7", "3", "", 2, 1, "body"⟩, ⟨"body:7", "5", "", 4, 2, "body"⟩, ⟨"body:7", "7", "2", 6, 1, "body"⟩]
def instr_251_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1882", 76), ("body:2", "ACT-V-1882", 163), ("body:4", "ACT-V-1882", 163)]
def instr_251_defRefs : List (String × String × Nat) :=
  []
def instr_251 : Instr :=
  { code := "ORD-LIV-1965",
    title := "Federal Government Lands and Buildings (Recovery of Possession) Ordinance, 1965",
    year := 1965,
    sections := instr_251_sections,
    defs := instr_251_defs,
    internalRefs := instr_251_internalRefs,
    externalRefs := instr_251_externalRefs,
    defRefs := instr_251_defRefs }
theorem instr_251_missing_sec : internalMissingSectionFaults instr_251 = [] := by decide +kernel
theorem instr_251_omitted_sec : internalOmittedSectionFaults instr_251 = [] := by decide +kernel
theorem instr_251_missing_sub : internalMissingSubFaults instr_251 = [] := by decide +kernel
theorem instr_251_omitted_sub : internalOmittedSubFaults instr_251 = [] := by decide +kernel
theorem instr_251_external : externalFaults statuteIndex statuteIndexTree instr_251 = [] := by decide +kernel
theorem instr_251_defrefs : defRefFaults instr_251 = [] := by decide +kernel
theorem instr_251_dup_secs : duplicateSectionKeys instr_251 = [] := by decide +kernel
theorem instr_251_dup_subs : duplicateSubPaths instr_251 = [] := by decide +kernel
theorem instr_251_body_gaps : bodySectionGaps instr_251 = [] := by decide +kernel

-- ACT-VIII-1975: Federal Investigation Agency Act (FIA), 1974
def instr_252_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Agency", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Director-General", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Provincial Police", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:public servant", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Special Police", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:specified persons", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def instr_252_defs : List String :=
  ["Agency", "Code", "Director-General", "Provincial Police", "public servant", "Special Police", "specified persons", "rules"]
def instr_252_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 2, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩, ⟨"body:5", "5", "5", 4, 4, "body"⟩, ⟨"body:10", "10", "4", 10, 5, "body"⟩, ⟨"body:10", "10", "3", 10, 4, "body"⟩, ⟨"body:10", "10", "2/a", 10, 2, "body"⟩, ⟨"body:10", "10", "4", 10, 5, "body"⟩]
def instr_252_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:2", "ACT-V-1861", 161), ("body:2", "ACT-XLV-1860", 399), ("body:2", "Pakistan Special Police Establishment Ordinance, 1948", 962), ("body:2", "Special Police and Provincial Police (Amalgamation) Order, 1962", 962), ("body:4", "ACT-V-1861", 161), ("body:9", "ACT-V-1861", 161), ("body:10", "Pakistan Special Police Establishment Ordinance, 1948", 962), ("body:10", "Special Police and Provincial Police (Amalgamation) Order, 1962", 962)]
def instr_252_defRefs : List (String × String × Nat) :=
  []
def instr_252 : Instr :=
  { code := "ACT-VIII-1975",
    title := "Federal Investigation Agency Act (FIA), 1974",
    year := 1974,
    sections := instr_252_sections,
    defs := instr_252_defs,
    internalRefs := instr_252_internalRefs,
    externalRefs := instr_252_externalRefs,
    defRefs := instr_252_defRefs }
theorem instr_252_missing_sec : internalMissingSectionFaults instr_252 = [] := by decide +kernel
theorem instr_252_omitted_sec : internalOmittedSectionFaults instr_252 = [] := by decide +kernel
theorem instr_252_missing_sub : internalMissingSubFaults instr_252 = [] := by decide +kernel
theorem instr_252_omitted_sub : internalOmittedSubFaults instr_252 = [] := by decide +kernel
theorem instr_252_external : externalFaults statuteIndex statuteIndexTree instr_252 = [("body:2", "Pakistan Special Police Establishment Ordinance, 1948"), ("body:2", "Special Police and Provincial Police (Amalgamation) Order, 1962"), ("body:10", "Pakistan Special Police Establishment Ordinance, 1948"), ("body:10", "Special Police and Provincial Police (Amalgamation) Order, 1962")] := by decide +kernel
theorem instr_252_defrefs : defRefFaults instr_252 = [] := by decide +kernel
theorem instr_252_dup_secs : duplicateSectionKeys instr_252 = [] := by decide +kernel
theorem instr_252_dup_subs : duplicateSubPaths instr_252 = [] := by decide +kernel
theorem instr_252_body_gaps : bodySectionGaps instr_252 = [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] := by decide +kernel

-- ACT-XXVIII-1997: Federal Judicial Academy Act, 1997
def instr_253_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academy", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Director-General", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:staff", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viia", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩]
def instr_253_defs : List String :=
  ["Academy", "Board", "Chairman", "Director-General", "prescribed", "staff"]
def instr_253_internalRefs : List InternalRef :=
  [⟨"body:9", "9", "1", 8, 0, "body"⟩]
def instr_253_externalRefs : List (String × String × Nat) :=
  []
def instr_253_defRefs : List (String × String × Nat) :=
  []
def instr_253 : Instr :=
  { code := "ACT-XXVIII-1997",
    title := "Federal Judicial Academy Act, 1997",
    year := 1997,
    sections := instr_253_sections,
    defs := instr_253_defs,
    internalRefs := instr_253_internalRefs,
    externalRefs := instr_253_externalRefs,
    defRefs := instr_253_defRefs }
theorem instr_253_missing_sec : internalMissingSectionFaults instr_253 = [] := by decide +kernel
theorem instr_253_omitted_sec : internalOmittedSectionFaults instr_253 = [] := by decide +kernel
theorem instr_253_missing_sub : internalMissingSubFaults instr_253 = [] := by decide +kernel
theorem instr_253_omitted_sub : internalOmittedSubFaults instr_253 = [] := by decide +kernel
theorem instr_253_external : externalFaults statuteIndex statuteIndexTree instr_253 = [] := by decide +kernel
theorem instr_253_defrefs : defRefFaults instr_253 = [] := by decide +kernel
theorem instr_253_dup_secs : duplicateSectionKeys instr_253 = [] := by decide +kernel
theorem instr_253_dup_subs : duplicateSubPaths instr_253 = [] := by decide +kernel
theorem instr_253_body_gaps : bodySectionGaps instr_253 = [] := by decide +kernel

-- ACT-LXII-1975: Federal Ministers and Ministers of State (Salaries, Allowances and Privileges) Act, 1975
def instr_254_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .omitted⟩, ⟨"b", .inForce⟩, ⟨"def:family", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Minister", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:official residence", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:year", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/i/a", .inForce⟩, ⟨"2/i/b", .inForce⟩, ⟨"2/i/c", .inForce⟩, ⟨"2/i/d", .inForce⟩, ⟨"2/i/e", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/ii/a", .inForce⟩, ⟨"2/ii/b", .inForce⟩, ⟨"2/ii/c", .inForce⟩, ⟨"2/ii/d", .inForce⟩, ⟨"2/ii/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/a/i", .inForce⟩, ⟨"5/a/ii", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/b/i", .inForce⟩, ⟨"5/b/ii", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "22A", .inForce, []⟩,
   ⟨"body", "22B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .omitted, []⟩]
def instr_254_defs : List String :=
  ["family", "Government", "Minister", "official residence", "prescribed", "year"]
def instr_254_internalRefs : List InternalRef :=
  [⟨"body:10", "8", "4", 7, 3, "body"⟩, ⟨"body:11", "12", "", 12, 5, "body"⟩, ⟨"body:11", "12", "", 12, 5, "body"⟩, ⟨"body:11", "12", "", 12, 5, "body"⟩, ⟨"body:11", "11", "4/e", 11, 24, "body"⟩, ⟨"body:11", "11", "4/f", 11, 25, "body"⟩, ⟨"body:19", "19", "2", 19, 1, "body"⟩, ⟨"body:20", "20", "2", 20, 1, "body"⟩, ⟨"body:20", "20", "2", 20, 1, "body"⟩]
def instr_254_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_254_defRefs : List (String × String × Nat) :=
  []
def instr_254 : Instr :=
  { code := "ACT-LXII-1975",
    title := "Federal Ministers and Ministers of State (Salaries, Allowances and Privileges) Act, 1975",
    year := 1975,
    sections := instr_254_sections,
    defs := instr_254_defs,
    internalRefs := instr_254_internalRefs,
    externalRefs := instr_254_externalRefs,
    defRefs := instr_254_defRefs }
theorem instr_254_missing_sec : internalMissingSectionFaults instr_254 = [] := by decide +kernel
theorem instr_254_omitted_sec : internalOmittedSectionFaults instr_254 = [] := by decide +kernel
theorem instr_254_missing_sub : internalMissingSubFaults instr_254 = [] := by decide +kernel
theorem instr_254_omitted_sub : internalOmittedSubFaults instr_254 = [] := by decide +kernel
theorem instr_254_external : externalFaults statuteIndex statuteIndexTree instr_254 = [("body:2", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_254_defrefs : defRefFaults instr_254 = [] := by decide +kernel
theorem instr_254_dup_secs : duplicateSectionKeys instr_254 = [] := by decide +kernel
theorem instr_254_dup_subs : duplicateSubPaths instr_254 = [] := by decide +kernel
theorem instr_254_body_gaps : bodySectionGaps instr_254 = [] := by decide +kernel

-- ACT-XIV-2013: Federal Ombudsmen Institutional Reform Act, 2013
def instr_255_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Agency", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Ombudsman", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:relevant legislation", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_255_defs : List String :=
  ["Agency", "Ombudsman", "relevant legislation"]
def instr_255_internalRefs : List InternalRef :=
  [⟨"body:2", "21", "", 20, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "2", 8, 1, "body"⟩, ⟨"body:9", "9", "3", 8, 2, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:17", "17", "3", 16, 2, "body"⟩, ⟨"body:17", "17", "4", 16, 3, "body"⟩, ⟨"body:19", "4", "", 3, 1, "body"⟩]
def instr_255_externalRefs : List (String × String × Nat) :=
  [("body:2", "PO-I-1983", 960), ("body:2", "Office of Wafaqi Mohtasib (Ombudsman) Order, 1983", 962), ("body:2", "ORD-XXXV-2000", 934), ("body:2", "Insurance Ordinance, 2000", 962), ("body:2", "ORD-LVII-1962", 726), ("body:2", "ACT-IV-2010", 93), ("body:12", "ORD-V-2003", 750), ("body:21", "ACT-IV-2010", 93)]
def instr_255_defRefs : List (String × String × Nat) :=
  []
def instr_255 : Instr :=
  { code := "ACT-XIV-2013",
    title := "Federal Ombudsmen Institutional Reform Act, 2013",
    year := 2013,
    sections := instr_255_sections,
    defs := instr_255_defs,
    internalRefs := instr_255_internalRefs,
    externalRefs := instr_255_externalRefs,
    defRefs := instr_255_defRefs }
theorem instr_255_missing_sec : internalMissingSectionFaults instr_255 = [] := by decide +kernel
theorem instr_255_omitted_sec : internalOmittedSectionFaults instr_255 = [] := by decide +kernel
theorem instr_255_missing_sub : internalMissingSubFaults instr_255 = [] := by decide +kernel
theorem instr_255_omitted_sub : internalOmittedSubFaults instr_255 = [] := by decide +kernel
theorem instr_255_external : externalFaults statuteIndex statuteIndexTree instr_255 = [("body:2", "Office of Wafaqi Mohtasib (Ombudsman) Order, 1983"), ("body:2", "Insurance Ordinance, 2000")] := by decide +kernel
theorem instr_255_defrefs : defRefFaults instr_255 = [] := by decide +kernel
theorem instr_255_dup_secs : duplicateSectionKeys instr_255 = [] := by decide +kernel
theorem instr_255_dup_subs : duplicateSubPaths instr_255 = [] := by decide +kernel
theorem instr_255_body_gaps : bodySectionGaps instr_255 = [] := by decide +kernel

-- ACT-LXV-2023: Federal Prosecution Service, Act, 2023
def instr_256_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Federal agency", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:FIR", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:prosecutor", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Service", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Special Federal law", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/e/i", .inForce⟩, ⟨"4/e/ii", .inForce⟩, ⟨"4/e/iii", .inForce⟩, ⟨"4/e/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .omitted, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩]
def instr_256_defs : List String :=
  ["Code", "Federal agency", "FIR", "Government", "Prescribed", "prosecutor", "Service", "Special Federal law"]
def instr_256_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "3", 2, 2, "body"⟩, ⟨"body:7", "5", "", 4, 4, "body"⟩, ⟨"body:8", "9", "", 8, 17, "body"⟩, ⟨"body:9", "9", "5", 8, 10, "body"⟩, ⟨"body:11", "8", "", 7, 16, "body"⟩, ⟨"body:12", "9", "", 8, 17, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:20", "9", "", 8, 17, "body"⟩, ⟨"body:20", "12", "", 11, 17, "body"⟩, ⟨"body:20", "2", "b", 1, 2, "body"⟩]
def instr_256_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:2", "the Constitution", 962), ("body:18", "ACT-XLV-1860", 399)]
def instr_256_defRefs : List (String × String × Nat) :=
  []
def instr_256 : Instr :=
  { code := "ACT-LXV-2023",
    title := "Federal Prosecution Service, Act, 2023",
    year := 2023,
    sections := instr_256_sections,
    defs := instr_256_defs,
    internalRefs := instr_256_internalRefs,
    externalRefs := instr_256_externalRefs,
    defRefs := instr_256_defRefs }
theorem instr_256_missing_sec : internalMissingSectionFaults instr_256 = [] := by decide +kernel
theorem instr_256_omitted_sec : internalOmittedSectionFaults instr_256 = [] := by decide +kernel
theorem instr_256_missing_sub : internalMissingSubFaults instr_256 = [] := by decide +kernel
theorem instr_256_omitted_sub : internalOmittedSubFaults instr_256 = [] := by decide +kernel
theorem instr_256_external : externalFaults statuteIndex statuteIndexTree instr_256 = [("body:2", "the Constitution")] := by decide +kernel
theorem instr_256_defrefs : defRefFaults instr_256 = [] := by decide +kernel
theorem instr_256_dup_secs : duplicateSectionKeys instr_256 = [] := by decide +kernel
theorem instr_256_dup_subs : duplicateSubPaths instr_256 = [("body:8", "2"), ("body:8", "3")] := by decide +kernel
theorem instr_256_body_gaps : bodySectionGaps instr_256 = [] := by decide +kernel

-- ACT-XXXIV-2021: Federal Public Service Commission (Validation of Rules) Act, 2021
def instr_257_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_257_defs : List String :=
  []
def instr_257_internalRefs : List InternalRef :=
  [⟨"body:2", "2", "1", 1, 0, "body"⟩]
def instr_257_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XLV-1977", 826)]
def instr_257_defRefs : List (String × String × Nat) :=
  []
def instr_257 : Instr :=
  { code := "ACT-XXXIV-2021",
    title := "Federal Public Service Commission (Validation of Rules) Act, 2021",
    year := 2021,
    sections := instr_257_sections,
    defs := instr_257_defs,
    internalRefs := instr_257_internalRefs,
    externalRefs := instr_257_externalRefs,
    defRefs := instr_257_defRefs }
theorem instr_257_missing_sec : internalMissingSectionFaults instr_257 = [] := by decide +kernel
theorem instr_257_omitted_sec : internalOmittedSectionFaults instr_257 = [] := by decide +kernel
theorem instr_257_missing_sub : internalMissingSubFaults instr_257 = [] := by decide +kernel
theorem instr_257_omitted_sub : internalOmittedSubFaults instr_257 = [] := by decide +kernel
theorem instr_257_external : externalFaults statuteIndex statuteIndexTree instr_257 = [] := by decide +kernel
theorem instr_257_defrefs : defRefFaults instr_257 = [] := by decide +kernel
theorem instr_257_dup_secs : duplicateSectionKeys instr_257 = [] := by decide +kernel
theorem instr_257_dup_subs : duplicateSubPaths instr_257 = [] := by decide +kernel
theorem instr_257_body_gaps : bodySectionGaps instr_257 = [] := by decide +kernel

-- ORD-XLV-1977: Federal Public Service Commission Ordinance (FPSC), 1977
def instr_258_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:member", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"4/b/iii", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4A", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "5A", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1A/b", .inForce⟩, ⟨"1A/b/i", .inForce⟩, ⟨"1A/b/ii", .inForce⟩, ⟨"1A/b/iii", .inForce⟩, ⟨"1A/c", .inForce⟩, ⟨"1A/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ia", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "7A", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .omitted, []⟩]
def instr_258_defs : List String :=
  ["Commission", "member"]
def instr_258_internalRefs : List InternalRef :=
  [⟨"body:9", "9", "1", 11, 0, "body"⟩]
def instr_258_externalRefs : List (String × String × Nat) :=
  [("body:4", "Federal Public Service Commission (Amendment) Act, 2006", 962)]
def instr_258_defRefs : List (String × String × Nat) :=
  []
def instr_258 : Instr :=
  { code := "ORD-XLV-1977",
    title := "Federal Public Service Commission Ordinance (FPSC), 1977",
    year := 1977,
    sections := instr_258_sections,
    defs := instr_258_defs,
    internalRefs := instr_258_internalRefs,
    externalRefs := instr_258_externalRefs,
    defRefs := instr_258_defRefs }
theorem instr_258_missing_sec : internalMissingSectionFaults instr_258 = [] := by decide +kernel
theorem instr_258_omitted_sec : internalOmittedSectionFaults instr_258 = [] := by decide +kernel
theorem instr_258_missing_sub : internalMissingSubFaults instr_258 = [] := by decide +kernel
theorem instr_258_omitted_sub : internalOmittedSubFaults instr_258 = [] := by decide +kernel
theorem instr_258_external : externalFaults statuteIndex statuteIndexTree instr_258 = [("body:4", "Federal Public Service Commission (Amendment) Act, 2006")] := by decide +kernel
theorem instr_258_defrefs : defRefFaults instr_258 = [] := by decide +kernel
theorem instr_258_dup_secs : duplicateSectionKeys instr_258 = [] := by decide +kernel
theorem instr_258_dup_subs : duplicateSubPaths instr_258 = [("body:7", "1"), ("body:7", "2")] := by decide +kernel
theorem instr_258_body_gaps : bodySectionGaps instr_258 = [] := by decide +kernel

-- ACT-X-1976: Federal Supervision of Curricula Text-books and Maintenance of Standards of Education Act, 1976
def instr_259_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Competent Authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:institution", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩]
def instr_259_defs : List String :=
  ["Competent Authority", "institution"]
def instr_259_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 6, "body"⟩, ⟨"body:3", "3", "2/c", 2, 4, "body"⟩, ⟨"body:4", "3", "2/c", 2, 4, "body"⟩]
def instr_259_externalRefs : List (String × String × Nat) :=
  []
def instr_259_defRefs : List (String × String × Nat) :=
  []
def instr_259 : Instr :=
  { code := "ACT-X-1976",
    title := "Federal Supervision of Curricula Text-books and Maintenance of Standards of Education Act, 1976",
    year := 1976,
    sections := instr_259_sections,
    defs := instr_259_defs,
    internalRefs := instr_259_internalRefs,
    externalRefs := instr_259_externalRefs,
    defRefs := instr_259_defRefs }
theorem instr_259_missing_sec : internalMissingSectionFaults instr_259 = [] := by decide +kernel
theorem instr_259_omitted_sec : internalOmittedSectionFaults instr_259 = [] := by decide +kernel
theorem instr_259_missing_sub : internalMissingSubFaults instr_259 = [] := by decide +kernel
theorem instr_259_omitted_sub : internalOmittedSubFaults instr_259 = [] := by decide +kernel
theorem instr_259_external : externalFaults statuteIndex statuteIndexTree instr_259 = [] := by decide +kernel
theorem instr_259_defrefs : defRefFaults instr_259 = [] := by decide +kernel
theorem instr_259_dup_secs : duplicateSectionKeys instr_259 = [] := by decide +kernel
theorem instr_259_dup_subs : duplicateSubPaths instr_259 = [] := by decide +kernel
theorem instr_259_body_gaps : bodySectionGaps instr_259 = [] := by decide +kernel

-- ORD-CXX-2002: Federal Universities Ordinance, 2002
def instr_260_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:affiliated college", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:college", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:constituent college", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:department", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Representation Committees", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Senate", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:teachers", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:University Teacher", .inForce⟩, ⟨"y", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"xxxi", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩]
def instr_260_sections_1 : List Section :=
  [⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/n/i", .inForce⟩, ⟨"1/n/ii", .inForce⟩, ⟨"1/n/iii", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩]
def instr_260_sections : List Section :=
  instr_260_sections_0 ++ (instr_260_sections_1)
def instr_260_defs : List String :=
  ["Academic Council", "affiliated college", "Authority", "Chancellor", "college", "Commission", "constituent college", "Dean", "department", "Director", "Faculty", "Government", "prescribed", "Principal", "Representation Committees", "Review Panel", "Schedule", "Search Committee", "Senate", "Rules", "Syndicate", "teachers", "University", "University Teacher", "Vice-Chancellor"]
def instr_260_internalRefs : List InternalRef :=
  [⟨"body:2", "15", "", 14, 13, "body"⟩, ⟨"body:2", "23", "", 22, 14, "body"⟩, ⟨"body:2", "8", "", 7, 9, "body"⟩, ⟨"body:2", "11", "", 10, 10, "body"⟩, ⟨"body:3", "15", "", 14, 13, "body"⟩, ⟨"body:8", "19", "", 18, 12, "body"⟩, ⟨"body:16", "23", "", 22, 14, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:16", "16", "1/e", 15, 6, "body"⟩, ⟨"body:16", "16", "1/f", 15, 7, "body"⟩, ⟨"body:16", "16", "1/g", 15, 8, "body"⟩, ⟨"body:16", "16", "1/e", 15, 6, "body"⟩, ⟨"body:16", "16", "1/f", 15, 7, "body"⟩, ⟨"body:17", "26", "", 25, 13, "body"⟩, ⟨"body:17", "27", "", 26, 0, "body"⟩, ⟨"body:19", "23", "", 22, 14, "body"⟩, ⟨"body:19", "19", "1/c", 18, 3, "body"⟩, ⟨"body:21", "23", "", 22, 14, "body"⟩, ⟨"body:23", "16", "", 15, 21, "body"⟩, ⟨"body:23", "20", "", 19, 24, "body"⟩, ⟨"body:23", "22", "", 21, 15, "body"⟩, ⟨"body:25", "25", "1/a", 24, 1, "body"⟩, ⟨"body:25", "25", "1/l", 24, 12, "body"⟩, ⟨"body:26", "6", "1", 5, 0, "body"⟩, ⟨"body:40", "40", "1", 39, 0, "body"⟩, ⟨"body:41", "16", "4", 15, 12, "body"⟩, ⟨"body:41", "16", "4", 15, 12, "body"⟩]
def instr_260_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:3", "ORD-LIII-2002", 717), ("body:20", "ACT-II-1882", 23), ("body:33", "the Constitution of the Islamic Republic of Pakistan, 1973", 962), ("body:34", "ACT-XIX-1925", 359)]
def instr_260_defRefs : List (String × String × Nat) :=
  []
def instr_260 : Instr :=
  { code := "ORD-CXX-2002",
    title := "Federal Universities Ordinance, 2002",
    year := 2002,
    sections := instr_260_sections,
    defs := instr_260_defs,
    internalRefs := instr_260_internalRefs,
    externalRefs := instr_260_externalRefs,
    defRefs := instr_260_defRefs }
theorem instr_260_missing_sec : internalMissingSectionFaults instr_260 = [] := by decide +kernel
theorem instr_260_omitted_sec : internalOmittedSectionFaults instr_260 = [] := by decide +kernel
theorem instr_260_missing_sub : internalMissingSubFaults instr_260 = [] := by decide +kernel
theorem instr_260_omitted_sub : internalOmittedSubFaults instr_260 = [] := by decide +kernel
theorem instr_260_external : externalFaults statuteIndex statuteIndexTree instr_260 = [("body:33", "the Constitution of the Islamic Republic of Pakistan, 1973")] := by decide +kernel
theorem instr_260_defrefs : defRefFaults instr_260 = [] := by decide +kernel
theorem instr_260_dup_secs : duplicateSectionKeys instr_260 = [] := by decide +kernel
def instr_260_dup_subs_expected_0 : List (String × String) := [("body:4", "xvi"), ("body:10", "3"), ("body:10", "4")]
theorem instr_260_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_260_sections_0, [], [], [], []⟩ = instr_260_dup_subs_expected_0 := by decide +kernel
def instr_260_dup_subs_expected_1 : List (String × String) := [("body:17", "1/a"), ("body:22", "2/e")]
theorem instr_260_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_260_sections_1, [], [], [], []⟩ = instr_260_dup_subs_expected_1 := by decide +kernel
theorem instr_260_dup_subs : duplicateSubPaths instr_260 = instr_260_dup_subs_expected_0 ++ (instr_260_dup_subs_expected_1) := ((splitDupSub instr_260_sections_0 (instr_260_sections_1)).trans (appEq instr_260_dup_subs_0 instr_260_dup_subs_1))
theorem instr_260_body_gaps : bodySectionGaps instr_260 = [] := by decide +kernel

-- ORD-CXIX-2002: Federal Urdu University of Arts, Sciences and Technology, Islamabad Ordinance, 2002
def instr_261_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:affiliated college", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:college", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:constituent college", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:department", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Nominating Committees", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:Senate", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:teachers", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:University Teacher", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"xxxi", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"7/b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩]
def instr_261_sections_1 : List Section :=
  [⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/o/i", .inForce⟩, ⟨"2/o/ii", .inForce⟩, ⟨"2/o/iii", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_261_sections : List Section :=
  instr_261_sections_0 ++ (instr_261_sections_1)
def instr_261_defs : List String :=
  ["Academic Council", "affiliated college", "Authority", "Chancellor", "college", "Commission", "constituent college", "Dean", "department", "Director", "Faculty", "Government", "Nominating Committees", "prescribed", "Principal", "Review Panel", "Search Committee", "Senate", "Rules", "Syndicate", "teachers", "University", "University Teacher", "Vice-Chancellor"]
def instr_261_internalRefs : List InternalRef :=
  [⟨"body:2", "16", "", 15, 14, "body"⟩, ⟨"body:2", "24", "", 23, 12, "body"⟩, ⟨"body:2", "8", "", 7, 10, "body"⟩, ⟨"body:2", "12", "", 11, 10, "body"⟩, ⟨"body:3", "16", "", 15, 14, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:8", "19", "", 18, 0, "body"⟩, ⟨"body:17", "24", "", 23, 12, "body"⟩, ⟨"body:17", "17", "1/e", 16, 5, "body"⟩, ⟨"body:17", "17", "1/f", 16, 6, "body"⟩, ⟨"body:17", "17", "1/g", 16, 7, "body"⟩, ⟨"body:17", "17", "1/h", 16, 8, "body"⟩, ⟨"body:17", "17", "1/i", 16, 9, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "1/e", 16, 5, "body"⟩, ⟨"body:17", "17", "1/f", 16, 6, "body"⟩, ⟨"body:17", "17", "1/g", 16, 7, "body"⟩, ⟨"body:17", "17", "1/h", 16, 8, "body"⟩, ⟨"body:17", "17", "1/i", 16, 9, "body"⟩, ⟨"body:18", "26", "", 24, 19, "body"⟩, ⟨"body:18", "27", "", 25, 13, "body"⟩, ⟨"body:18", "28", "", 26, 0, "body"⟩, ⟨"body:24", "17", "", 16, 21, "body"⟩, ⟨"body:24", "20", "", 19, 12, "body"⟩, ⟨"body:24", "22", "", 21, 14, "body"⟩, ⟨"body:24", "24", "3/c", 23, 5, "body"⟩, ⟨"body:24", "24", "3/d", 23, 6, "body"⟩, ⟨"body:26", "26", "1/a", 24, 1, "body"⟩, ⟨"body:26", "26", "1/k", 24, 11, "body"⟩, ⟨"body:27", "6", "1", 5, 0, "body"⟩, ⟨"body:41", "17", "4", 16, 14, "body"⟩]
def instr_261_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:3", "ORD-LIII-2002", 717), ("body:21", "ACT-II-1882", 23), ("body:34", "the Constitution of the Islamic Republic of Pakistan, 1973", 962), ("body:35", "ACT-XIX-1925", 359)]
def instr_261_defRefs : List (String × String × Nat) :=
  []
def instr_261 : Instr :=
  { code := "ORD-CXIX-2002",
    title := "Federal Urdu University of Arts, Sciences and Technology, Islamabad Ordinance, 2002",
    year := 2002,
    sections := instr_261_sections,
    defs := instr_261_defs,
    internalRefs := instr_261_internalRefs,
    externalRefs := instr_261_externalRefs,
    defRefs := instr_261_defRefs }
theorem instr_261_missing_sec : internalMissingSectionFaults instr_261 = [] := by decide +kernel
theorem instr_261_omitted_sec : internalOmittedSectionFaults instr_261 = [] := by decide +kernel
theorem instr_261_missing_sub : internalMissingSubFaults instr_261 = [] := by decide +kernel
theorem instr_261_omitted_sub : internalOmittedSubFaults instr_261 = [] := by decide +kernel
theorem instr_261_external : externalFaults statuteIndex statuteIndexTree instr_261 = [("body:34", "the Constitution of the Islamic Republic of Pakistan, 1973")] := by decide +kernel
theorem instr_261_defrefs : defRefFaults instr_261 = [] := by decide +kernel
theorem instr_261_dup_secs : duplicateSectionKeys instr_261 = [] := by decide +kernel
def instr_261_dup_subs_expected_0 : List (String × String) := []
theorem instr_261_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_261_sections_0, [], [], [], []⟩ = instr_261_dup_subs_expected_0 := by decide +kernel
def instr_261_dup_subs_expected_1 : List (String × String) := []
theorem instr_261_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_261_sections_1, [], [], [], []⟩ = instr_261_dup_subs_expected_1 := by decide +kernel
theorem instr_261_dup_subs : duplicateSubPaths instr_261 = instr_261_dup_subs_expected_0 ++ (instr_261_dup_subs_expected_1) := ((splitDupSub instr_261_sections_0 (instr_261_sections_1)).trans (appEq instr_261_dup_subs_0 instr_261_dup_subs_1))
theorem instr_261_body_gaps : bodySectionGaps instr_261 = [25] := by decide +kernel

-- ACT-IV-2024: Federal Ziauddin University Act, 2024
def instr_262_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Affiliated Institute", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Chief Trustee", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Governing Body", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:Pro-Chancellor", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:Professor Emeritus", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:Rector", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:Trust", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:Vice Chancellor", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:University", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"1/v", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"5/g", .inForce⟩, ⟨"5/h", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_262_sections_1 : List Section :=
  [⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/a/iv", .inForce⟩, ⟨"2/a/v", .inForce⟩, ⟨"2/a/vi", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_262_sections : List Section :=
  instr_262_sections_0 ++ (instr_262_sections_1)
def instr_262_defs : List String :=
  ["Academic Council", "Affiliated Institute", "Authority", "Chancellor", "Chief Trustee", "Dean", "Director", "Governing Body", "Government", "Prescribed", "Pro-Chancellor", "Professor Emeritus", "Rector", "Trust", "Vice Chancellor", "University"]
def instr_262_internalRefs : List InternalRef :=
  [⟨"body:2", "16", "", 15, 5, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩]
def instr_262_externalRefs : List (String × String × Nat) :=
  []
def instr_262_defRefs : List (String × String × Nat) :=
  []
def instr_262 : Instr :=
  { code := "ACT-IV-2024",
    title := "Federal Ziauddin University Act, 2024",
    year := 2024,
    sections := instr_262_sections,
    defs := instr_262_defs,
    internalRefs := instr_262_internalRefs,
    externalRefs := instr_262_externalRefs,
    defRefs := instr_262_defRefs }
theorem instr_262_missing_sec : internalMissingSectionFaults instr_262 = [] := by decide +kernel
theorem instr_262_omitted_sec : internalOmittedSectionFaults instr_262 = [] := by decide +kernel
theorem instr_262_missing_sub : internalMissingSubFaults instr_262 = [] := by decide +kernel
theorem instr_262_omitted_sub : internalOmittedSubFaults instr_262 = [] := by decide +kernel
theorem instr_262_external : externalFaults statuteIndex statuteIndexTree instr_262 = [] := by decide +kernel
theorem instr_262_defrefs : defRefFaults instr_262 = [] := by decide +kernel
theorem instr_262_dup_secs : duplicateSectionKeys instr_262 = [] := by decide +kernel
def instr_262_dup_subs_expected_0 : List (String × String) := [("body:23", "2/a"), ("body:23", "2/b"), ("body:23", "2/c"), ("body:23", "2/d")]
theorem instr_262_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_262_sections_0, [], [], [], []⟩ = instr_262_dup_subs_expected_0 := by decide +kernel
def instr_262_dup_subs_expected_1 : List (String × String) := []
theorem instr_262_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_262_sections_1, [], [], [], []⟩ = instr_262_dup_subs_expected_1 := by decide +kernel
theorem instr_262_dup_subs : duplicateSubPaths instr_262 = instr_262_dup_subs_expected_0 ++ (instr_262_dup_subs_expected_1) := ((splitDupSub instr_262_sections_0 (instr_262_sections_1)).trans (appEq instr_262_dup_subs_0 instr_262_dup_subs_1))
theorem instr_262_body_gaps : bodySectionGaps instr_262 = [] := by decide +kernel

-- ACT-LXXVII-1976: Fee-Charging Employment Agencies (Regulation) Act, 1976
def instr_263_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:competent authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:employment agency", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:establishment", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:industry", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:fee-charging employment agency", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:licence", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:public employment service", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:worker", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩]
def instr_263_defs : List String :=
  ["competent authority", "employment agency", "establishment", "industry", "fee-charging employment agency", "licence", "prescribed", "public employment service", "rules", "worker"]
def instr_263_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 6, "body"⟩, ⟨"body:2", "5", "", 4, 9, "body"⟩, ⟨"body:5", "5", "4", 4, 6, "body"⟩, ⟨"body:5", "5", "4", 4, 6, "body"⟩, ⟨"body:5", "5", "5", 4, 7, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:9", "4", "2", 3, 1, "body"⟩]
def instr_263_externalRefs : List (String × String × Nat) :=
  [("body:9", "ACT-XLV-1860", 399), ("body:12", "Merchant Shipping Act, 1923", 962), ("body:12", "ORD-XVIII-1979", 846)]
def instr_263_defRefs : List (String × String × Nat) :=
  []
def instr_263 : Instr :=
  { code := "ACT-LXXVII-1976",
    title := "Fee-Charging Employment Agencies (Regulation) Act, 1976",
    year := 1976,
    sections := instr_263_sections,
    defs := instr_263_defs,
    internalRefs := instr_263_internalRefs,
    externalRefs := instr_263_externalRefs,
    defRefs := instr_263_defRefs }
theorem instr_263_missing_sec : internalMissingSectionFaults instr_263 = [] := by decide +kernel
theorem instr_263_omitted_sec : internalOmittedSectionFaults instr_263 = [] := by decide +kernel
theorem instr_263_missing_sub : internalMissingSubFaults instr_263 = [] := by decide +kernel
theorem instr_263_omitted_sub : internalOmittedSubFaults instr_263 = [] := by decide +kernel
theorem instr_263_external : externalFaults statuteIndex statuteIndexTree instr_263 = [("body:12", "Merchant Shipping Act, 1923")] := by decide +kernel
theorem instr_263_defrefs : defRefFaults instr_263 = [] := by decide +kernel
theorem instr_263_dup_secs : duplicateSectionKeys instr_263 = [] := by decide +kernel
theorem instr_263_dup_subs : duplicateSubPaths instr_263 = [] := by decide +kernel
theorem instr_263_body_gaps : bodySectionGaps instr_263 = [] := by decide +kernel

-- ACT-XVII-1878: Ferries Act, 1878
def instr_264_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, [⟨"def:ferry", .inForce⟩]⟩,
   ⟨"body", "3A", .inForce, [⟨"def:appropriate Government", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "7A", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .repealed, []⟩]
def instr_264_defs : List String :=
  ["ferry", "appropriate Government"]
def instr_264_internalRefs : List InternalRef :=
  [⟨"body:5", "4", "", 4, 6, "body"⟩, ⟨"body:6", "7", "", 7, 0, "body"⟩, ⟨"body:6", "7A", "", 8, 0, "body"⟩, ⟨"body:8", "7", "", 7, 0, "body"⟩, ⟨"body:8", "7A", "", 8, 0, "body"⟩, ⟨"body:12", "8", "", 9, 0, "body"⟩, ⟨"body:15", "8", "", 9, 0, "body"⟩, ⟨"body:20", "15", "", 16, 1, "body"⟩, ⟨"body:21", "16", "", 17, 0, "body"⟩, ⟨"body:21", "16", "", 17, 0, "body"⟩, ⟨"body:21", "12", "", 13, 9, "body"⟩, ⟨"body:23", "12", "", 13, 9, "body"⟩, ⟨"body:23", "19", "", 20, 0, "body"⟩, ⟨"body:24", "23", "", 24, 0, "body"⟩, ⟨"body:24", "21", "", 22, 0, "body"⟩, ⟨"body:24", "22", "", 23, 0, "body"⟩, ⟨"body:26", "13", "", 14, 1, "body"⟩, ⟨"body:27", "25", "", 26, 0, "body"⟩, ⟨"body:27", "26", "", 27, 0, "body"⟩, ⟨"body:27", "17", "", 18, 0, "body"⟩, ⟨"body:29", "25", "", 26, 0, "body"⟩, ⟨"body:29", "28", "", 29, 0, "body"⟩, ⟨"body:31", "28", "", 29, 0, "body"⟩, ⟨"body:32", "11", "", 12, 0, "body"⟩, ⟨"body:32", "24", "", 25, 0, "body"⟩]
def instr_264_externalRefs : List (String × String × Nat) :=
  [("body:30", "ACT-V-1898", 164)]
def instr_264_defRefs : List (String × String × Nat) :=
  []
def instr_264 : Instr :=
  { code := "ACT-XVII-1878",
    title := "Ferries Act, 1878",
    year := 1878,
    sections := instr_264_sections,
    defs := instr_264_defs,
    internalRefs := instr_264_internalRefs,
    externalRefs := instr_264_externalRefs,
    defRefs := instr_264_defRefs }
theorem instr_264_missing_sec : internalMissingSectionFaults instr_264 = [] := by decide +kernel
theorem instr_264_omitted_sec : internalOmittedSectionFaults instr_264 = [] := by decide +kernel
theorem instr_264_missing_sub : internalMissingSubFaults instr_264 = [] := by decide +kernel
theorem instr_264_omitted_sub : internalOmittedSubFaults instr_264 = [] := by decide +kernel
theorem instr_264_external : externalFaults statuteIndex statuteIndexTree instr_264 = [] := by decide +kernel
theorem instr_264_defrefs : defRefFaults instr_264 = [] := by decide +kernel
theorem instr_264_dup_secs : duplicateSectionKeys instr_264 = [] := by decide +kernel
theorem instr_264_dup_subs : duplicateSubPaths instr_264 = [] := by decide +kernel
theorem instr_264_body_gaps : bodySectionGaps instr_264 = [] := by decide +kernel

-- ORD-XXV-2001: Finance Ordinance, 2001
def instr_265_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4BA", .inForce⟩, ⟨"5", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/ia", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/iv/kkk", .inForce⟩, ⟨"1/iv/v", .inForce⟩, ⟨"1/la", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩, ⟨"5", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/a/i", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/e", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/s", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/viiccc", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/viidd", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/e/xxii", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/a/i", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/b/iii", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"6A", .inForce⟩, ⟨"6A/d", .inForce⟩, ⟨"7A", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"10", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"13/aa", .inForce⟩, ⟨"13/b", .inForce⟩, ⟨"13/c", .inForce⟩, ⟨"13/c/iia", .inForce⟩, ⟨"15", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/a/i", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"17", .inForce⟩, ⟨"17/a", .inForce⟩, ⟨"17/b", .inForce⟩, ⟨"18", .inForce⟩, ⟨"18/a", .inForce⟩, ⟨"18/b", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_265_sections_1 : List Section :=
  [⟨"body", "7", .inForce, [⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"1", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/g", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/a/i", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/d/ia", .inForce⟩, ⟨"5/d/i", .inForce⟩, ⟨"5/d/iii", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/b/ia", .inForce⟩, ⟨"5/h", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/a/i", .inForce⟩, ⟨"5/a/ii", .inForce⟩, ⟨"5/a/iii", .inForce⟩, ⟨"5/a/iv", .inForce⟩, ⟨"5/a/v", .inForce⟩, ⟨"5/a/vi", .inForce⟩, ⟨"5/a/vii", .inForce⟩, ⟨"5/a/viii", .inForce⟩, ⟨"5/a/ix", .inForce⟩, ⟨"5/a/i", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/a/ii", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"20", .inForce⟩, ⟨"20/i", .inForce⟩, ⟨"20/i/a", .inForce⟩, ⟨"7F", .inForce⟩, ⟨"7F/prov", .inForce⟩, ⟨"7F/b", .inForce⟩, ⟨"7F/c", .inForce⟩, ⟨"7F/d", .inForce⟩, ⟨"7F/e", .inForce⟩, ⟨"7F/f", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/h", .inForce⟩, ⟨"9/i", .inForce⟩, ⟨"9/k", .inForce⟩, ⟨"5AA", .inForce⟩, ⟨"5AA/prov", .inForce⟩, ⟨"5AA/a", .inForce⟩, ⟨"5AA/b", .inForce⟩, ⟨"5AA/a", .inForce⟩, ⟨"5AA/b", .inForce⟩, ⟨"5AA/b/iv", .inForce⟩, ⟨"5AA/a", .inForce⟩, ⟨"108", .inForce⟩, ⟨"108/b", .inForce⟩, ⟨"108/c", .inForce⟩, ⟨"108/d", .inForce⟩, ⟨"32G", .inForce⟩, ⟨"32G/e", .inForce⟩, ⟨"33A", .inForce⟩, ⟨"33A/i", .inForce⟩, ⟨"21", .inForce⟩, ⟨"21/a", .inForce⟩, ⟨"21/b", .inForce⟩, ⟨"21/b/i", .inForce⟩, ⟨"21/b/ii", .inForce⟩, ⟨"21/a", .inForce⟩, ⟨"21/b", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"22", .inForce⟩, ⟨"22/a", .inForce⟩, ⟨"22/b", .inForce⟩, ⟨"22/a", .inForce⟩, ⟨"22/b", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/ir", .inForce⟩, ⟨"1/rii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"6", .inForce⟩, ⟨"3", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/a", .inForce⟩, ⟨"10/b", .inForce⟩, ⟨"12", .inForce⟩, ⟨"12/a", .inForce⟩, ⟨"13", .inForce⟩, ⟨"13/a", .inForce⟩, ⟨"13/a/iv", .inForce⟩, ⟨"13/b", .inForce⟩, ⟨"13/c", .inForce⟩, ⟨"13/d", .inForce⟩, ⟨"13/e", .inForce⟩, ⟨"13/a", .inForce⟩, ⟨"13/b", .inForce⟩, ⟨"13/f", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/i/a", .inForce⟩, ⟨"2/i/b", .inForce⟩, ⟨"2/i/a", .inForce⟩, ⟨"2/i/b", .inForce⟩, ⟨"2/i/k", .inForce⟩, ⟨"2/i/a", .inForce⟩, ⟨"2/i/b", .inForce⟩, ⟨"2/i/a", .inForce⟩, ⟨"2/i/a/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/ii/b", .inForce⟩, ⟨"2/ii/m", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/a", .inForce⟩]⟩]
def instr_265_sections : List Section :=
  instr_265_sections_0 ++ (instr_265_sections_1)
def instr_265_defs : List String :=
  []
def instr_265_internalRefs : List InternalRef :=
  [⟨"body:1", "5", "", 5, 0, "body"⟩, ⟨"body:2", "4", "", 3, 95, "body"⟩]
def instr_265_externalRefs : List (String × String × Nat) :=
  [("body:7", "Amendments in Salcs Tax Act, 1990", 962), ("body:7", "ACT-VII-1990", 228), ("body:7", "Central Excises Act, 1944", 962), ("body:7", "Central Excises Act, 1944", 962), ("body:7", "First Schodule Customs Act, 1969", 962), ("body:7", "ACT-IV-1969", 87)]
def instr_265_defRefs : List (String × String × Nat) :=
  []
def instr_265 : Instr :=
  { code := "ORD-XXV-2001",
    title := "Finance Ordinance, 2001",
    year := 2001,
    sections := instr_265_sections,
    defs := instr_265_defs,
    internalRefs := instr_265_internalRefs,
    externalRefs := instr_265_externalRefs,
    defRefs := instr_265_defRefs }
theorem instr_265_missing_sec : internalMissingSectionFaults instr_265 = [("body:1", "5")] := by decide +kernel
theorem instr_265_omitted_sec : internalOmittedSectionFaults instr_265 = [] := by decide +kernel
theorem instr_265_missing_sub : internalMissingSubFaults instr_265 = [] := by decide +kernel
theorem instr_265_omitted_sub : internalOmittedSubFaults instr_265 = [] := by decide +kernel
theorem instr_265_external : externalFaults statuteIndex statuteIndexTree instr_265 = [("body:7", "Amendments in Salcs Tax Act, 1990"), ("body:7", "Central Excises Act, 1944"), ("body:7", "Central Excises Act, 1944"), ("body:7", "First Schodule Customs Act, 1969")] := by decide +kernel
theorem instr_265_defrefs : defRefFaults instr_265 = [] := by decide +kernel
theorem instr_265_dup_secs : duplicateSectionKeys instr_265 = [] := by decide +kernel
def instr_265_dup_subs_expected_0 : List (String × String) := [("body:2", "1/a"), ("body:2", "1/b"), ("body:3", "2"), ("body:3", "3"), ("body:4", "5"), ("body:4", "8/a"), ("body:4", "8/a"), ("body:4", "8/b"), ("body:4", "1"), ("body:4", "2"), ("body:4", "3"), ("body:4", "4"), ("body:4", "5"), ("body:4", "3"), ("body:4", "1"), ("body:4", "1/a"), ("body:4", "1/b"), ("body:4", "7"), ("body:4", "7/b"), ("body:4", "8"), ("body:4", "2"), ("body:4", "1"), ("body:4", "1/a"), ("body:4", "1/b"), ("body:4", "3"), ("body:4", "3/a"), ("body:4", "3/b"), ("body:4", "1"), ("body:4", "2")]
theorem instr_265_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_265_sections_0, [], [], [], []⟩ = instr_265_dup_subs_expected_0 := by decide +kernel
def instr_265_dup_subs_expected_1 : List (String × String) := [("body:7", "3"), ("body:7", "4"), ("body:7", "5"), ("body:7", "5/c"), ("body:7", "5/b"), ("body:7", "5/d"), ("body:7", "5/a"), ("body:7", "5/b"), ("body:7", "5/c"), ("body:7", "5/d"), ("body:7", "5/e"), ("body:7", "5/a"), ("body:7", "5/b"), ("body:7", "5/a"), ("body:7", "5/a/i"), ("body:7", "5/a/i"), ("body:7", "5/c"), ("body:7", "5/a"), ("body:7", "5/a/ii"), ("body:7", "5/b"), ("body:7", "5/d"), ("body:7", "5/a"), ("body:7", "5/b"), ("body:7", "3"), ("body:7", "4"), ("body:7", "4/c"), ("body:7", "4/a"), ("body:7", "4/b"), ("body:7", "4/c"), ("body:7", "5AA/a"), ("body:7", "5AA/b"), ("body:7", "5AA/a"), ("body:7", "21/a"), ("body:7", "21/b"), ("body:7", "1"), ("body:7", "22/a"), ("body:7", "22/b"), ("body:7", "1"), ("body:7", "1/a"), ("body:7", "1/a/iii"), ("body:7", "1/b"), ("body:7", "1/a"), ("body:7", "1/a/i"), ("body:7", "1/b"), ("body:7", "1/a"), ("body:7", "1/b"), ("body:7", "1/c"), ("body:7", "6"), ("body:7", "3"), ("body:7", "5"), ("body:7", "6"), ("body:7", "9"), ("body:7", "13/a"), ("body:7", "13/b"), ("body:7", "9"), ("body:7", "9/h"), ("body:7", "2"), ("body:7", "2/i/a"), ("body:7", "2/i/b"), ("body:7", "2/i/a"), ("body:7", "2/i/b"), ("body:7", "2/i/a"), ("body:7", "2/ii"), ("body:7", "2"), ("body:7", "2"), ("body:7", "2/a"), ("body:7", "2/b"), ("body:7", "2"), ("body:7", "2/a"), ("body:7", "2/b"), ("body:7", "2"), ("body:7", "2/a"), ("body:7", "2/b"), ("body:7", "2/a")]
theorem instr_265_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_265_sections_1, [], [], [], []⟩ = instr_265_dup_subs_expected_1 := by decide +kernel
theorem instr_265_dup_subs : duplicateSubPaths instr_265 = instr_265_dup_subs_expected_0 ++ (instr_265_dup_subs_expected_1) := ((splitDupSub instr_265_sections_0 (instr_265_sections_1)).trans (appEq instr_265_dup_subs_0 instr_265_dup_subs_1))
theorem instr_265_body_gaps : bodySectionGaps instr_265 = [5, 6] := by decide +kernel

-- ORD-XLVI-2001: Financial Institutions (Recovery of Finances) Ordinance, 2001
def instr_266_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:financial institution", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Banking Court", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:customer", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:finance", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩, ⟨"d/iv", .inForce⟩, ⟨"d/v", .inForce⟩, ⟨"d/vi", .inForce⟩, ⟨"d/vii", .inForce⟩, ⟨"d/viii", .inForce⟩, ⟨"d/ix", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:obligation", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"e/iii", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Deputy Commissioner", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:housing finance", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:willful default", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"g/ii", .inForce⟩, ⟨"g/iii", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/i", .inForce⟩, ⟨"8/ii", .inForce⟩, ⟨"8/iii", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/expl", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"4/b/iii", .inForce⟩, ⟨"4/b/iv", .inForce⟩, ⟨"4/b/v", .inForce⟩, ⟨"4/b/vi", .inForce⟩, ⟨"4/b/vii", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4/b/viii", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"7/expl", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"13/a", .inForce⟩, ⟨"13/b", .inForce⟩, ⟨"13/c", .inForce⟩, ⟨"13/d", .inForce⟩, ⟨"14", .inForce⟩, ⟨"14/prov", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩]⟩,
   ⟨"body", "15A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"4/b/iii", .inForce⟩, ⟨"4/b/iv", .inForce⟩, ⟨"4/b/v", .inForce⟩, ⟨"4/b/vi", .inForce⟩, ⟨"4/b/vii", .inForce⟩, ⟨"4/b/viii", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"7/expl", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/prov", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"15/a", .inForce⟩, ⟨"15/b", .inForce⟩, ⟨"15/c", .inForce⟩, ⟨"15/d", .inForce⟩, ⟨"16", .inForce⟩, ⟨"16/prov", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/prov", .inForce⟩]⟩]
def instr_266_sections_1 : List Section :=
  [⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_266_sections : List Section :=
  instr_266_sections_0 ++ (instr_266_sections_1)
def instr_266_defs : List String :=
  ["financial institution", "Banking Court", "customer", "finance", "obligation", "rules", "Deputy Commissioner", "housing finance", "willful default"]
def instr_266_internalRefs : List InternalRef :=
  [⟨"body:2", "5", "", 4, 13, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "2", 2, 1, "body"⟩, ⟨"body:6", "5", "", 4, 13, "body"⟩, ⟨"body:6", "5", "", 4, 13, "body"⟩, ⟨"body:7", "7", "4", 6, 6, "body"⟩, ⟨"body:7", "7", "5/a", 6, 8, "body"⟩, ⟨"body:7", "7", "6", 6, 10, "body"⟩, ⟨"body:8", "8", "2", 7, 1, "body"⟩, ⟨"body:10", "9", "5", 8, 7, "body"⟩, ⟨"body:10", "9", "5", 8, 7, "body"⟩, ⟨"body:10", "11", "", 10, 3, "body"⟩, ⟨"body:10", "10", "4/b", 9, 6, "body"⟩, ⟨"body:10", "10", "3", 9, 3, "body"⟩, ⟨"body:10", "10", "4", 9, 4, "body"⟩, ⟨"body:10", "10", "8", 9, 13, "body"⟩, ⟨"body:11", "22", "3", 22, 2, "body"⟩, ⟨"body:11", "10", "4/c", 9, 7, "body"⟩, ⟨"body:11", "3", "", 2, 3, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:12", "10", "1", 9, 0, "body"⟩, ⟨"body:12", "10", "", 9, 19, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:15", "25", "", 25, 0, "body"⟩, ⟨"body:15", "26", "", 26, 0, "body"⟩, ⟨"body:15", "15", "4/a", 14, 9, "body"⟩, ⟨"body:15", "15", "2", 14, 5, "body"⟩, ⟨"body:15", "15", "5", 14, 22, "body"⟩, ⟨"body:15", "15", "2", 14, 5, "body"⟩, ⟨"body:15", "15", "4/b", 14, 10, "body"⟩, ⟨"body:15", "15", "4/b", 14, 10, "body"⟩, ⟨"body:15", "15", "4", 14, 8, "body"⟩, ⟨"body:15", "15", "14", 14, 38, "body"⟩, ⟨"body:15A", "15", "", 14, 43, "body"⟩, ⟨"body:15A", "25", "", 25, 0, "body"⟩, ⟨"body:15A", "26", "", 26, 0, "body"⟩, ⟨"body:15A", "15", "", 14, 43, "body"⟩, ⟨"body:15A", "15A", "2", 15, 1, "body"⟩, ⟨"body:15A", "15A", "2", 15, 1, "body"⟩, ⟨"body:15A", "15A", "2", 15, 1, "body"⟩, ⟨"body:15A", "15A", "4/b", 15, 7, "body"⟩, ⟨"body:15A", "15A", "4/b", 15, 7, "body"⟩, ⟨"body:15A", "15A", "4", 15, 5, "body"⟩, ⟨"body:15A", "15A", "7", 15, 21, "body"⟩, ⟨"body:15A", "15A", "7", 15, 21, "body"⟩, ⟨"body:15A", "15A", "16", 15, 37, "body"⟩, ⟨"body:16", "16", "1", 16, 0, "body"⟩, ⟨"body:16", "16", "1", 16, 0, "body"⟩, ⟨"body:16", "16", "2", 16, 5, "body"⟩, ⟨"body:16", "16", "3", 16, 6, "body"⟩, ⟨"body:17", "3", "", 2, 3, "body"⟩, ⟨"body:17", "16", "1", 16, 0, "body"⟩, ⟨"body:18", "18", "1", 18, 0, "body"⟩, ⟨"body:18", "18", "2", 18, 1, "body"⟩, ⟨"body:19", "22", "", 22, 8, "body"⟩, ⟨"body:19", "15", "5", 14, 22, "body"⟩, ⟨"body:19", "15", "6", 14, 23, "body"⟩, ⟨"body:19", "15", "7", 14, 24, "body"⟩, ⟨"body:19", "15", "8", 14, 27, "body"⟩, ⟨"body:19", "15", "9", 14, 29, "body"⟩, ⟨"body:19", "15", "10", 14, 30, "body"⟩, ⟨"body:19", "15", "11", 14, 31, "body"⟩, ⟨"body:19", "15", "12", 14, 32, "body"⟩, ⟨"body:19", "19", "2", 19, 2, "body"⟩, ⟨"body:19", "19", "3", 19, 4, "body"⟩, ⟨"body:20", "10", "", 9, 19, "body"⟩, ⟨"body:20", "11", "", 10, 3, "body"⟩, ⟨"body:20", "7", "", 6, 12, "body"⟩, ⟨"body:21", "21", "1", 21, 0, "body"⟩, ⟨"body:22", "15", "11", 14, 31, "body"⟩, ⟨"body:22", "15A", "13", 15, 30, "body"⟩, ⟨"body:22", "19", "7", 19, 9, "body"⟩, ⟨"body:22", "22", "2", 22, 1, "body"⟩, ⟨"body:22", "22", "1", 22, 0, "body"⟩, ⟨"body:22", "22", "2", 22, 1, "body"⟩, ⟨"body:23", "9", "5", 8, 7, "body"⟩, ⟨"body:23", "11", "", 10, 3, "body"⟩, ⟨"body:23", "9", "", 8, 8, "body"⟩, ⟨"body:23", "23", "1", 23, 0, "body"⟩, ⟨"body:27", "22", "", 22, 8, "body"⟩]
def instr_266_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-V-1908", 165), ("body:7", "ACT-V-1898", 164), ("body:7", "ACT-V-1908", 165), ("body:7", "ACT-V-1898", 164), ("body:7", "ACT-XLV-1860", 399), ("body:7", "ACT-XLV-1860", 399), ("body:7", "ACT-V-1898", 164), ("body:7", "Banking Companies (Recovery of Loans, Advances, Credits or Finances) Act, 1997", 962), ("body:8", "ACT-IX-1908", 106), ("body:9", "ACT-XVIII-1891", 468), ("body:9", "ACT-V-1908", 165), ("body:9", "ACT-V-1908", 165), ("body:11", "ORD-LVII-1962", 726), ("body:14", "ACT-V-1908", 165), ("body:15", "ACT-XVI-1908", 433), ("body:15A", "ACT-XVI-1908", 433), ("body:16", "ACT-V-1908", 165), ("body:18", "PO-X-1984", 961), ("body:18", "PO-X-1984", 961), ("body:19", "ACT-V-1908", 165), ("body:19", "ACT-V-1908", 165), ("body:22", "ACT-V-1908", 165), ("body:24", "ACT-IX-1908", 106), ("body:29", "Banking Companies (Recovery of Loans, Advances, Credits and Finances) Act, 1997", 962), ("body:29", "(Recovery of Loans, Advances, Credits and Finances) Act, 1997", 962)]
def instr_266_defRefs : List (String × String × Nat) :=
  []
def instr_266 : Instr :=
  { code := "ORD-XLVI-2001",
    title := "Financial Institutions (Recovery of Finances) Ordinance, 2001",
    year := 2001,
    sections := instr_266_sections,
    defs := instr_266_defs,
    internalRefs := instr_266_internalRefs,
    externalRefs := instr_266_externalRefs,
    defRefs := instr_266_defRefs }
theorem instr_266_missing_sec : internalMissingSectionFaults instr_266 = [] := by decide +kernel
theorem instr_266_omitted_sec : internalOmittedSectionFaults instr_266 = [] := by decide +kernel
theorem instr_266_missing_sub : internalMissingSubFaults instr_266 = [("body:8", "8", "2")] := by decide +kernel
theorem instr_266_omitted_sub : internalOmittedSubFaults instr_266 = [] := by decide +kernel
theorem instr_266_external : externalFaults statuteIndex statuteIndexTree instr_266 = [("body:7", "Banking Companies (Recovery of Loans, Advances, Credits or Finances) Act, 1997"), ("body:29", "Banking Companies (Recovery of Loans, Advances, Credits and Finances) Act, 1997"), ("body:29", "(Recovery of Loans, Advances, Credits and Finances) Act, 1997")] := by decide +kernel
theorem instr_266_defrefs : defRefFaults instr_266 = [] := by decide +kernel
theorem instr_266_dup_secs : duplicateSectionKeys instr_266 = [] := by decide +kernel
def instr_266_dup_subs_expected_0 : List (String × String) := []
theorem instr_266_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_266_sections_0, [], [], [], []⟩ = instr_266_dup_subs_expected_0 := by decide +kernel
def instr_266_dup_subs_expected_1 : List (String × String) := []
theorem instr_266_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_266_sections_1, [], [], [], []⟩ = instr_266_dup_subs_expected_1 := by decide +kernel
theorem instr_266_dup_subs : duplicateSubPaths instr_266 = instr_266_dup_subs_expected_0 ++ (instr_266_dup_subs_expected_1) := ((splitDupSub instr_266_sections_0 (instr_266_sections_1)).trans (appEq instr_266_dup_subs_0 instr_266_dup_subs_1))
theorem instr_266_body_gaps : bodySectionGaps instr_266 = [] := by decide +kernel

-- ACT-XXXI-2016: Financial Institutions (Secured Transactions) Act, 2016
def instr_267_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:account debtor", .inForce⟩, ⟨"1/ia", .inForce⟩, ⟨"def:acquisition security interest", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"def:agricultural produce", .inForce⟩, ⟨"1/iii/a", .inForce⟩, ⟨"1/iii/b", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"def:assignee", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:assignment of receivables", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"def:assignor", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"def:collateral", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/xa", .inForce⟩, ⟨"def:Companies Act", .inForce⟩, ⟨"1/xb", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"1/xi/a", .inForce⟩, ⟨"1/xi/b", .inForce⟩, ⟨"1/xii", .inForce⟩, ⟨"def:control agreement", .inForce⟩, ⟨"1/xiii", .inForce⟩, ⟨"1/xiv", .inForce⟩, ⟨"def:deposit account", .inForce⟩, ⟨"1/xv", .inForce⟩, ⟨"def:depository bank", .inForce⟩, ⟨"1/xvi", .inForce⟩, ⟨"1/xvii", .inForce⟩, ⟨"def:entity", .inForce⟩, ⟨"1/xviii", .inForce⟩, ⟨"1/xviii/a", .inForce⟩, ⟨"1/xviii/b", .inForce⟩, ⟨"1/xix", .inForce⟩, ⟨"def:exempted property", .inForce⟩, ⟨"1/xx", .inForce⟩, ⟨"def:financing statement", .inForce⟩, ⟨"1/xxi", .omitted⟩, ⟨"1/xxii", .inForce⟩, ⟨"def:Form 10", .inForce⟩, ⟨"1/xxiii", .inForce⟩, ⟨"def:Form 16", .inForce⟩, ⟨"1/xxiv", .omitted⟩, ⟨"1/xxv", .inForce⟩, ⟨"def:immovable property", .inForce⟩, ⟨"1/xxvi", .inForce⟩, ⟨"1/xxvii", .inForce⟩, ⟨"def:modification statement", .inForce⟩, ⟨"1/xxviii", .inForce⟩, ⟨"1/xxix", .inForce⟩, ⟨"def:movable property", .inForce⟩, ⟨"1/xxx", .inForce⟩, ⟨"1/xxxi", .inForce⟩, ⟨"def:notification", .inForce⟩, ⟨"1/xxxii", .inForce⟩, ⟨"def:perfection", .inForce⟩, ⟨"1/xxxiii", .omitted⟩, ⟨"1/xxxiv", .inForce⟩, ⟨"def:possession", .inForce⟩, ⟨"def:possession of an electronic title document by a person", .inForce⟩, ⟨"1/xxxvi", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/xxxvii", .inForce⟩, ⟨"def:proceeds", .inForce⟩, ⟨"1/xxxvii/b", .inForce⟩, ⟨"1/xxxvii/c", .inForce⟩, ⟨"1/xxxvii/d", .inForce⟩, ⟨"1/xxxviii", .inForce⟩, ⟨"1/xxxviii/a", .inForce⟩, ⟨"1/xxxviii/b", .inForce⟩, ⟨"1/xxxviii/c", .inForce⟩, ⟨"1/xxxviii/d", .inForce⟩, ⟨"1/xxxix", .inForce⟩, ⟨"def:receivables", .inForce⟩, ⟨"1/xl", .inForce⟩, ⟨"def:Recovery Ordinance", .inForce⟩, ⟨"1/xli", .inForce⟩, ⟨"def:register", .inForce⟩, ⟨"1/xlii", .inForce⟩, ⟨"def:registrar", .inForce⟩, ⟨"1/xliii", .inForce⟩, ⟨"1/xliii/a", .inForce⟩, ⟨"1/xliii/b", .inForce⟩, ⟨"1/xliv", .inForce⟩, ⟨"1/xlv", .inForce⟩, ⟨"def:Registry", .inForce⟩, ⟨"1/xlvi", .inForce⟩, ⟨"def:secured creditor", .inForce⟩, ⟨"1/xlvii", .inForce⟩, ⟨"def:security agreement", .inForce⟩, ⟨"1/xlviii", .inForce⟩, ⟨"def:security interest", .inForce⟩, ⟨"1/xlviii/a", .inForce⟩, ⟨"1/xlviii/b", .inForce⟩, ⟨"1/xlviiia", .inForce⟩, ⟨"def:specified", .inForce⟩, ⟨"1/xlix", .inForce⟩, ⟨"def:statement", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:termination statement", .inForce⟩, ⟨"1/li", .inForce⟩, ⟨"def:title document", .inForce⟩, ⟨"1/lii", .inForce⟩, ⟨"1/liii", .inForce⟩, ⟨"def:value", .inForce⟩, ⟨"1/liii/a", .inForce⟩, ⟨"1/liii/b", .inForce⟩, ⟨"1/liii/c", .inForce⟩, ⟨"1/liv", .inForce⟩, ⟨"def:vehicle registration number", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .omitted⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .omitted⟩, ⟨"2/b", .inForce⟩, ⟨"2/ba", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .omitted⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_267_sections_1 : List Section :=
  [⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/i/ia", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .omitted, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .omitted⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .omitted⟩, ⟨"2/b", .inForce⟩, ⟨"2/ba", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .omitted, []⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .omitted⟩, ⟨"4/expl", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "54", .omitted, []⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "56A", .inForce, []⟩,
   ⟨"body", "56B", .inForce, []⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "64", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "65A", .inForce, []⟩,
   ⟨"body", "66", .inForce, []⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, []⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def instr_267_sections : List Section :=
  instr_267_sections_0 ++ (instr_267_sections_1)
def instr_267_defs : List String :=
  ["account debtor", "acquisition security interest", "agricultural produce", "assignee", "assignment of receivables", "assignor", "collateral", "Companies Act", "control agreement", "deposit account", "depository bank", "entity", "exempted property", "financing statement", "Form 10", "Form 16", "immovable property", "modification statement", "movable property", "notification", "perfection", "possession", "possession of an electronic title document by a person", "prescribed", "proceeds", "receivables", "Recovery Ordinance", "register", "registrar", "Registry", "secured creditor", "security agreement", "security interest", "specified", "statement", "termination statement", "title document", "value", "vehicle registration number"]
def instr_267_internalRefs : List InternalRef :=
  [⟨"body:1", "19", "2", 18, 1, "body"⟩, ⟨"body:2", "53", "4", 52, 11, "body"⟩, ⟨"body:2", "4", "2", 3, 1, "body"⟩, ⟨"body:2", "14", "", 13, 12, "body"⟩, ⟨"body:2", "21", "", 20, 14, "body"⟩, ⟨"body:2", "20", "1", 19, 0, "body"⟩, ⟨"body:2", "20", "2", 19, 1, "body"⟩, ⟨"body:2", "22", "1/b", 21, 2, "body"⟩, ⟨"body:2", "19", "", 18, 5, "body"⟩, ⟨"body:2", "22", "1/a", 21, 1, "body"⟩, ⟨"body:2", "2", "1/i", 1, 1, "body"⟩, ⟨"body:4", "4", "2", 3, 1, "body"⟩, ⟨"body:5", "11", "", 10, 3, "body"⟩, ⟨"body:5", "12", "", 11, 3, "body"⟩, ⟨"body:6", "11", "", 10, 3, "body"⟩, ⟨"body:6", "12", "", 11, 3, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:6", "6", "3", 5, 6, "body"⟩, ⟨"body:6", "6", "3", 5, 6, "body"⟩, ⟨"body:6", "6", "3", 5, 6, "body"⟩, ⟨"body:6", "6", "3", 5, 6, "body"⟩, ⟨"body:10", "10", "1A", 9, 1, "body"⟩, ⟨"body:10", "10", "2", 9, 2, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:15", "15", "2", 14, 1, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:20", "21", "", 20, 14, "body"⟩, ⟨"body:21", "23", "", 22, 14, "body"⟩, ⟨"body:21", "24", "", 23, 17, "body"⟩, ⟨"body:21", "26", "", 25, 4, "body"⟩, ⟨"body:21", "28", "", 27, 2, "body"⟩, ⟨"body:21", "29", "", 28, 5, "body"⟩, ⟨"body:21", "33", "", 32, 13, "body"⟩, ⟨"body:21", "33", "3", 32, 8, "body"⟩, ⟨"body:21", "33", "", 32, 13, "body"⟩, ⟨"body:21", "31", "3", 30, 10, "body"⟩, ⟨"body:21", "21", "3", 20, 2, "body"⟩, ⟨"body:22", "22", "1/a", 21, 1, "body"⟩, ⟨"body:24", "24", "2A", 23, 15, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:30", "23", "2", 22, 1, "body"⟩, ⟨"body:30", "24", "1", 23, 0, "body"⟩, ⟨"body:30", "24", "3", 23, 16, "body"⟩, ⟨"body:30", "30", "1/a", 29, 1, "body"⟩, ⟨"body:30", "30", "2/e", 29, 9, "body"⟩, ⟨"body:31", "24", "1", 23, 0, "body"⟩, ⟨"body:31", "26", "1", 25, 0, "body"⟩, ⟨"body:31", "31", "1", 30, 0, "body"⟩, ⟨"body:31", "31", "1", 30, 0, "body"⟩, ⟨"body:31", "31", "3", 30, 10, "body"⟩, ⟨"body:31", "31", "3", 30, 10, "body"⟩, ⟨"body:32", "24", "2A", 23, 15, "body"⟩, ⟨"body:32", "26", "", 25, 4, "body"⟩, ⟨"body:32", "31", "", 30, 14, "body"⟩, ⟨"body:33", "33", "3", 32, 8, "body"⟩, ⟨"body:35", "14", "", 13, 12, "body"⟩, ⟨"body:41", "41", "1", 40, 0, "body"⟩, ⟨"body:46", "46", "2", 45, 1, "body"⟩, ⟨"body:47", "14", "3", 13, 3, "body"⟩, ⟨"body:50", "50", "1/a", 49, 1, "body"⟩, ⟨"body:50", "50", "1A", 49, 4, "body"⟩, ⟨"body:51", "51", "1/a", 50, 2, "body"⟩, ⟨"body:53", "53", "6", 52, 14, "body"⟩, ⟨"body:55", "55", "4", 54, 8, "body"⟩, ⟨"body:55", "55", "1", 54, 0, "body"⟩, ⟨"body:55", "55", "1", 54, 0, "body"⟩, ⟨"body:55", "55", "1", 54, 0, "body"⟩, ⟨"body:55", "55", "1", 54, 0, "body"⟩, ⟨"body:55", "55", "1", 54, 0, "body"⟩, ⟨"body:57", "58", "", 59, 3, "body"⟩, ⟨"body:57", "59", "", 60, 15, "body"⟩, ⟨"body:59", "59", "1", 60, 0, "body"⟩, ⟨"body:62", "62", "1", 63, 0, "body"⟩, ⟨"body:64", "64", "1", 65, 0, "body"⟩, ⟨"body:64", "64", "1", 65, 0, "body"⟩, ⟨"body:64", "64", "1", 65, 0, "body"⟩, ⟨"body:64", "64", "1", 65, 0, "body"⟩, ⟨"body:65", "65", "1", 66, 0, "body"⟩, ⟨"body:66", "65A", "", 67, 0, "body"⟩, ⟨"body:73", "19", "2", 18, 1, "body"⟩, ⟨"body:73", "73", "2", 75, 4, "body"⟩]
def instr_267_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XIX-1997", 371), ("body:2", "ACT-XIX-2017", 374), ("body:2", "ACT-XLII-1997", 389), ("body:2", "ORD-LI-2002", 712), ("body:2", "ORD-XLVI-1961", 830), ("body:2", "ACT-VII-1925", 220), ("body:2", "ACT-XXI-1860", 494), ("body:2", "ACT-II-1882", 23), ("body:2", "ACT-V-1908", 165), ("body:2", "ACT-XIX-2017", 374), ("body:2", "ACT-XIX-2017", 374), ("body:2", "ACT-X-1897", 260), ("body:2", "ACT-IV-1882", 76), ("body:2", "ACT-XVI-1908", 433), ("body:2", "ORD-LI-2002", 712), ("body:2", "ORD-XIX-1965", 807), ("body:2", "ACT-X-1897", 260), ("body:2", "ACT-IV-1882", 76), ("body:2", "ACT-XVI-1908", 433), ("body:2", "ORD-XLVI-2001", 832), ("body:2", "ACT-XIX-2017", 374), ("body:2", "ORD-XIX-1965", 807), ("body:3", "ACT-III-1930", 56), ("body:3", "ACT-IX-1872", 102), ("body:3", "ORD-XXXII-1960", 915), ("body:3", "ORD-LII-2001", 715), ("body:10", "ACT-IX-1872", 102), ("body:12", "ACT-XXVI-1881", 561), ("body:18", "ACT-XIX-2017", 374), ("body:43", "ACT-IX-1872", 102), ("body:44", "ACT-III-1930", 56), ("body:45", "ACT-IX-1872", 102), ("body:49", "ACT-XXVI-1881", 561), ("body:53", "ACT-XIX-2017", 374), ("body:56", "ACT-IV-1882", 76), ("body:56", "ACT-IV-1882", 76), ("body:56", "ACT-IV-1882", 76), ("body:56", "ACT-IV-1882", 76), ("body:61", "ACT-XIX-2017", 374), ("body:61", "ACT-XIX-2017", 374), ("body:63", "ACT-IX-1872", 102), ("body:68", "ACT-XIX-2017", 374), ("body:68", "ACT-IX-1872", 102), ("body:68", "ACT-IV-1882", 76), ("body:68", "ACT-I-1877", 1), ("body:68", "ACT-III-1930", 56), ("body:68", "ACT-X-1897", 260), ("body:71", "ACT-XLV-1860", 399)]
def instr_267_defRefs : List (String × String × Nat) :=
  []
def instr_267 : Instr :=
  { code := "ACT-XXXI-2016",
    title := "Financial Institutions (Secured Transactions) Act, 2016",
    year := 2016,
    sections := instr_267_sections,
    defs := instr_267_defs,
    internalRefs := instr_267_internalRefs,
    externalRefs := instr_267_externalRefs,
    defRefs := instr_267_defRefs }
theorem instr_267_missing_sec : internalMissingSectionFaults instr_267 = [] := by decide +kernel
theorem instr_267_omitted_sec : internalOmittedSectionFaults instr_267 = [] := by decide +kernel
theorem instr_267_missing_sub : internalMissingSubFaults instr_267 = [("body:30", "30", "2/e")] := by decide +kernel
theorem instr_267_omitted_sub : internalOmittedSubFaults instr_267 = [("body:2", "53", "4")] := by decide +kernel
theorem instr_267_external : externalFaults statuteIndex statuteIndexTree instr_267 = [] := by decide +kernel
theorem instr_267_defrefs : defRefFaults instr_267 = [] := by decide +kernel
theorem instr_267_dup_secs : duplicateSectionKeys instr_267 = [] := by decide +kernel
def instr_267_dup_subs_expected_0 : List (String × String) := []
theorem instr_267_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_267_sections_0, [], [], [], []⟩ = instr_267_dup_subs_expected_0 := by decide +kernel
def instr_267_dup_subs_expected_1 : List (String × String) := [("body:55", "1"), ("body:55", "2"), ("body:55", "3")]
theorem instr_267_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_267_sections_1, [], [], [], []⟩ = instr_267_dup_subs_expected_1 := by decide +kernel
theorem instr_267_dup_subs : duplicateSubPaths instr_267 = instr_267_dup_subs_expected_0 ++ (instr_267_dup_subs_expected_1) := ((splitDupSub instr_267_sections_0 (instr_267_sections_1)).trans (appEq instr_267_dup_subs_0 instr_267_dup_subs_1))
theorem instr_267_body_gaps : bodySectionGaps instr_267 = [] := by decide +kernel

-- ACT-VI-2005: Fiscal Responsibility and Debt Limitation Act, 2005
def instr_268_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:annual budget statement", .inForce⟩, ⟨"b", .omitted⟩, ⟨"c", .inForce⟩, ⟨"def:debt reduction path", .inForce⟩, ⟨"ca", .inForce⟩, ⟨"def:debt-to-GDP ratio", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:economic policy statements", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:fiscal indicators", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:guarantee", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Minister", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:office", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:principles of sound fiscal and debt management", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Federal fiscal deficit", .inForce⟩, ⟨"1", .omitted⟩, ⟨"1/m", .inForce⟩, ⟨"def:total expenditure", .inForce⟩, ⟨"1/n", .omitted⟩, ⟨"1/o", .inForce⟩, ⟨"def:total public debt", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:total revenue", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:total net revenue of Federal Government", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"4/b/iii", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .omitted⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩]⟩,
   ⟨"body", "7A", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"3", .omitted⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_268_defs : List String :=
  ["annual budget statement", "debt reduction path", "debt-to-GDP ratio", "economic policy statements", "fiscal indicators", "guarantee", "Minister", "office", "prescribed", "principles of sound fiscal and debt management", "Federal fiscal deficit", "total expenditure", "total public debt", "total revenue", "total net revenue of Federal Government"]
def instr_268_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "1", 3, 0, "body"⟩, ⟨"body:2", "12", "", 12, 9, "body"⟩, ⟨"body:2", "3", "", 2, 15, "body"⟩, ⟨"body:3", "3", "4", 2, 9, "body"⟩, ⟨"body:3", "3", "3", 2, 2, "body"⟩, ⟨"body:4", "5", "", 4, 5, "body"⟩, ⟨"body:4", "6", "", 5, 15, "body"⟩, ⟨"body:4", "7", "", 6, 10, "body"⟩, ⟨"body:4", "4", "2", 3, 5, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "6", "2", 5, 1, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩, ⟨"body:6", "5", "", 4, 5, "body"⟩, ⟨"body:7", "7", "2", 6, 1, "body"⟩, ⟨"body:8", "8", "3", 8, 2, "body"⟩, ⟨"body:8", "8", "1", 8, 0, "body"⟩, ⟨"body:8", "8", "1", 8, 0, "body"⟩, ⟨"body:8", "8", "2", 8, 1, "body"⟩, ⟨"body:9", "3", "4", 2, 9, "body"⟩, ⟨"body:10", "5", "", 4, 5, "body"⟩, ⟨"body:10", "6", "", 5, 15, "body"⟩, ⟨"body:10", "7", "", 6, 10, "body"⟩, ⟨"body:10", "8", "3", 8, 2, "body"⟩, ⟨"body:10", "8", "3", 8, 2, "body"⟩, ⟨"body:10", "10", "1/a", 10, 1, "body"⟩, ⟨"body:11", "11", "1", 11, 0, "body"⟩, ⟨"body:12", "12", "5", 12, 8, "body"⟩, ⟨"body:13", "13", "2", 13, 1, "body"⟩, ⟨"body:14", "4", "", 3, 7, "body"⟩, ⟨"body:14", "14", "1", 14, 0, "body"⟩, ⟨"body:17", "4", "", 3, 7, "body"⟩, ⟨"body:18", "18", "1", 18, 0, "body"⟩]
def instr_268_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:12", "Fiscal Responsibility and Debt Limitation (Amendment) Act, 2022", 962)]
def instr_268_defRefs : List (String × String × Nat) :=
  []
def instr_268 : Instr :=
  { code := "ACT-VI-2005",
    title := "Fiscal Responsibility and Debt Limitation Act, 2005",
    year := 2005,
    sections := instr_268_sections,
    defs := instr_268_defs,
    internalRefs := instr_268_internalRefs,
    externalRefs := instr_268_externalRefs,
    defRefs := instr_268_defRefs }
theorem instr_268_missing_sec : internalMissingSectionFaults instr_268 = [] := by decide +kernel
theorem instr_268_omitted_sec : internalOmittedSectionFaults instr_268 = [] := by decide +kernel
theorem instr_268_missing_sub : internalMissingSubFaults instr_268 = [] := by decide +kernel
theorem instr_268_omitted_sub : internalOmittedSubFaults instr_268 = [] := by decide +kernel
theorem instr_268_external : externalFaults statuteIndex statuteIndexTree instr_268 = [("body:2", "the Constitution"), ("body:12", "Fiscal Responsibility and Debt Limitation (Amendment) Act, 2022")] := by decide +kernel
theorem instr_268_defrefs : defRefFaults instr_268 = [] := by decide +kernel
theorem instr_268_dup_secs : duplicateSectionKeys instr_268 = [] := by decide +kernel
theorem instr_268_dup_subs : duplicateSubPaths instr_268 = [("body:1", "1")] := by decide +kernel
theorem instr_268_body_gaps : bodySectionGaps instr_268 = [] := by decide +kernel

-- ACT-IV-1897: Fisheries Act, 1897
def instr_269_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"def:fish", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:fixed engine", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:private water", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/b/i", .inForce⟩, ⟨"5/b/ii", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩]
def instr_269_defs : List String :=
  ["fish", "fixed engine", "private water"]
def instr_269_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:7", "4", "", 3, 2, "body"⟩, ⟨"body:7", "5", "", 4, 2, "body"⟩, ⟨"body:7", "6", "a", 5, 13, "body"⟩]
def instr_269_externalRefs : List (String × String × Nat) :=
  [("body:2", "General Clauses Act, 1887", 962)]
def instr_269_defRefs : List (String × String × Nat) :=
  []
def instr_269 : Instr :=
  { code := "ACT-IV-1897",
    title := "Fisheries Act, 1897",
    year := 1897,
    sections := instr_269_sections,
    defs := instr_269_defs,
    internalRefs := instr_269_internalRefs,
    externalRefs := instr_269_externalRefs,
    defRefs := instr_269_defRefs }
theorem instr_269_missing_sec : internalMissingSectionFaults instr_269 = [] := by decide +kernel
theorem instr_269_omitted_sec : internalOmittedSectionFaults instr_269 = [] := by decide +kernel
theorem instr_269_missing_sub : internalMissingSubFaults instr_269 = [("body:7", "6", "a")] := by decide +kernel
theorem instr_269_omitted_sub : internalOmittedSubFaults instr_269 = [] := by decide +kernel
theorem instr_269_external : externalFaults statuteIndex statuteIndexTree instr_269 = [("body:2", "General Clauses Act, 1887")] := by decide +kernel
theorem instr_269_defrefs : defRefFaults instr_269 = [] := by decide +kernel
theorem instr_269_dup_secs : duplicateSectionKeys instr_269 = [] := by decide +kernel
theorem instr_269_dup_subs : duplicateSubPaths instr_269 = [] := by decide +kernel
theorem instr_269_body_gaps : bodySectionGaps instr_269 = [] := by decide +kernel

-- ORD-XXIX-1977: Flour Milling Control and Development (Repeal) Ordinance, 1977
def instr_270_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Present Value", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:repealed Act", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩]
def instr_270_defs : List String :=
  ["Present Value", "repealed Act"]
def instr_270_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:5", "7", "", 6, 2, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:8", "3", "", 2, 9, "body"⟩]
def instr_270_externalRefs : List (String × String × Nat) :=
  [("body:2", "Flour Milling Control and Development Act, 1976", 962), ("body:3", "ACT-IX-1908", 106), ("body:7", "Industrial Development Bank of Pakistan Ordinance, 1961", 962), ("body:7", "Industrial Development Bank of Pakistan Ordinance, 1961", 962), ("body:7", "Industrial Development Bank of Pakistan Ordinance, 1961", 962), ("body:14", "Flour Milling Control and Development Act, 1976", 962)]
def instr_270_defRefs : List (String × String × Nat) :=
  []
def instr_270 : Instr :=
  { code := "ORD-XXIX-1977",
    title := "Flour Milling Control and Development (Repeal) Ordinance, 1977",
    year := 1977,
    sections := instr_270_sections,
    defs := instr_270_defs,
    internalRefs := instr_270_internalRefs,
    externalRefs := instr_270_externalRefs,
    defRefs := instr_270_defRefs }
theorem instr_270_missing_sec : internalMissingSectionFaults instr_270 = [] := by decide +kernel
theorem instr_270_omitted_sec : internalOmittedSectionFaults instr_270 = [] := by decide +kernel
theorem instr_270_missing_sub : internalMissingSubFaults instr_270 = [] := by decide +kernel
theorem instr_270_omitted_sub : internalOmittedSubFaults instr_270 = [] := by decide +kernel
theorem instr_270_external : externalFaults statuteIndex statuteIndexTree instr_270 = [("body:2", "Flour Milling Control and Development Act, 1976"), ("body:7", "Industrial Development Bank of Pakistan Ordinance, 1961"), ("body:7", "Industrial Development Bank of Pakistan Ordinance, 1961"), ("body:7", "Industrial Development Bank of Pakistan Ordinance, 1961"), ("body:14", "Flour Milling Control and Development Act, 1976")] := by decide +kernel
theorem instr_270_defrefs : defRefFaults instr_270 = [] := by decide +kernel
theorem instr_270_dup_secs : duplicateSectionKeys instr_270 = [] := by decide +kernel
theorem instr_270_dup_subs : duplicateSubPaths instr_270 = [] := by decide +kernel
theorem instr_270_body_gaps : bodySectionGaps instr_270 = [] := by decide +kernel

-- ORD-XXVII-1978: Flying Clubs (Appointment of Administrators) Ordinance, 1978
def instr_271_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Club", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩]
def instr_271_defs : List String :=
  ["Club"]
def instr_271_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 5, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩]
def instr_271_externalRefs : List (String × String × Nat) :=
  [("body:3", "Companies Act, 1913", 962)]
def instr_271_defRefs : List (String × String × Nat) :=
  []
def instr_271 : Instr :=
  { code := "ORD-XXVII-1978",
    title := "Flying Clubs (Appointment of Administrators) Ordinance, 1978",
    year := 1978,
    sections := instr_271_sections,
    defs := instr_271_defs,
    internalRefs := instr_271_internalRefs,
    externalRefs := instr_271_externalRefs,
    defRefs := instr_271_defRefs }
theorem instr_271_missing_sec : internalMissingSectionFaults instr_271 = [] := by decide +kernel
theorem instr_271_omitted_sec : internalOmittedSectionFaults instr_271 = [] := by decide +kernel
theorem instr_271_missing_sub : internalMissingSubFaults instr_271 = [] := by decide +kernel
theorem instr_271_omitted_sub : internalOmittedSubFaults instr_271 = [] := by decide +kernel
theorem instr_271_external : externalFaults statuteIndex statuteIndexTree instr_271 = [("body:3", "Companies Act, 1913")] := by decide +kernel
theorem instr_271_defrefs : defRefFaults instr_271 = [] := by decide +kernel
theorem instr_271_dup_secs : duplicateSectionKeys instr_271 = [] := by decide +kernel
theorem instr_271_dup_subs : duplicateSubPaths instr_271 = [] := by decide +kernel
theorem instr_271_body_gaps : bodySectionGaps instr_271 = [] := by decide +kernel

-- ACT-XXX-2018: Foreign Assets (Declaration and Repatriation) Act, 2018
def instr_272_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:cost of acquisition of the mortgaged asset", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:court of law", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:declarant", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:fair market value", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:foreign assets", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:government security", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:liquid assets", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:holder of public office", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/i/ii", .inForce⟩, ⟨"1/i/iii", .inForce⟩, ⟨"1/i/iv", .inForce⟩, ⟨"1/i/v", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/i/vi", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"def:Vice Chairman", .inForce⟩, ⟨"1/i/vii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩]
def instr_272_defs : List String :=
  ["cost of acquisition of the mortgaged asset", "court of law", "declarant", "fair market value", "foreign assets", "government security", "liquid assets", "holder of public office", "Vice Chairman"]
def instr_272_internalRefs : List InternalRef :=
  [⟨"body:2", "5", "", 4, 6, "body"⟩, ⟨"body:4", "8", "", 7, 2, "body"⟩, ⟨"body:4", "4", "1/a", 3, 1, "body"⟩, ⟨"body:5", "6", "", 5, 0, "body"⟩, ⟨"body:5", "2", "", 1, 28, "body"⟩, ⟨"body:5", "6", "", 5, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "3", 4, 2, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "5", "", 4, 6, "body"⟩, ⟨"body:8", "7", "", 6, 1, "body"⟩, ⟨"body:8", "6", "", 5, 0, "body"⟩, ⟨"body:8", "5", "", 4, 6, "body"⟩, ⟨"body:9", "5", "2", 4, 1, "body"⟩, ⟨"body:9", "8", "", 7, 2, "body"⟩, ⟨"body:9", "6", "", 5, 0, "body"⟩, ⟨"body:9", "8", "", 7, 2, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:11", "8", "", 7, 2, "body"⟩, ⟨"body:11", "5", "", 4, 6, "body"⟩, ⟨"body:12", "7", "", 6, 1, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:14", "5", "", 4, 6, "body"⟩, ⟨"sch1:4", "5", "4", 4, 3, "body"⟩]
def instr_272_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-VII-1970", 764), ("body:2", "ORD-XLIX-2001", 824), ("body:8", "ORD-XLIX-2001", 824), ("body:11", "ORD-XLIX-2001", 824), ("body:13", "ORD-XLIX-2001", 824), ("body:13", "ACT-XXXIV-2017", 625), ("body:14", "ORD-XLIX-2001", 824)]
def instr_272_defRefs : List (String × String × Nat) :=
  []
def instr_272 : Instr :=
  { code := "ACT-XXX-2018",
    title := "Foreign Assets (Declaration and Repatriation) Act, 2018",
    year := 2018,
    sections := instr_272_sections,
    defs := instr_272_defs,
    internalRefs := instr_272_internalRefs,
    externalRefs := instr_272_externalRefs,
    defRefs := instr_272_defRefs }
theorem instr_272_missing_sec : internalMissingSectionFaults instr_272 = [] := by decide +kernel
theorem instr_272_omitted_sec : internalOmittedSectionFaults instr_272 = [] := by decide +kernel
theorem instr_272_missing_sub : internalMissingSubFaults instr_272 = [] := by decide +kernel
theorem instr_272_omitted_sub : internalOmittedSubFaults instr_272 = [] := by decide +kernel
theorem instr_272_external : externalFaults statuteIndex statuteIndexTree instr_272 = [] := by decide +kernel
theorem instr_272_defrefs : defRefFaults instr_272 = [] := by decide +kernel
theorem instr_272_dup_secs : duplicateSectionKeys instr_272 = ["sch1:1", "sch1:2", "sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:5", "sch1:6"] := by decide +kernel
theorem instr_272_dup_subs : duplicateSubPaths instr_272 = [] := by decide +kernel
theorem instr_272_body_gaps : bodySectionGaps instr_272 = [] := by decide +kernel

-- ACT-LXXIX-1975: Foreign Cultural Associations (Regulation of Functioning) Act, 1975
def instr_273_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:foreign cultural association", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "17", .omitted, []⟩]
def instr_273_defs : List String :=
  ["foreign cultural association", "prescribed"]
def instr_273_internalRefs : List InternalRef :=
  [⟨"body:2", "15", "", 14, 0, "body"⟩, ⟨"body:5", "3", "", 2, 5, "body"⟩, ⟨"body:5", "5", "2", 4, 2, "body"⟩, ⟨"body:5", "5", "3", 4, 3, "body"⟩, ⟨"body:5", "5", "2", 4, 2, "body"⟩, ⟨"body:5", "5", "2", 4, 2, "body"⟩, ⟨"body:5", "5", "4", 4, 4, "body"⟩, ⟨"body:5", "5", "3", 4, 3, "body"⟩, ⟨"body:13", "3", "", 2, 5, "body"⟩]
def instr_273_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-XXXIII-1956", 617)]
def instr_273_defRefs : List (String × String × Nat) :=
  []
def instr_273 : Instr :=
  { code := "ACT-LXXIX-1975",
    title := "Foreign Cultural Associations (Regulation of Functioning) Act, 1975",
    year := 1975,
    sections := instr_273_sections,
    defs := instr_273_defs,
    internalRefs := instr_273_internalRefs,
    externalRefs := instr_273_externalRefs,
    defRefs := instr_273_defRefs }
theorem instr_273_missing_sec : internalMissingSectionFaults instr_273 = [] := by decide +kernel
theorem instr_273_omitted_sec : internalOmittedSectionFaults instr_273 = [] := by decide +kernel
theorem instr_273_missing_sub : internalMissingSubFaults instr_273 = [] := by decide +kernel
theorem instr_273_omitted_sub : internalOmittedSubFaults instr_273 = [] := by decide +kernel
theorem instr_273_external : externalFaults statuteIndex statuteIndexTree instr_273 = [] := by decide +kernel
theorem instr_273_defrefs : defRefFaults instr_273 = [] := by decide +kernel
theorem instr_273_dup_secs : duplicateSectionKeys instr_273 = [] := by decide +kernel
theorem instr_273_dup_subs : duplicateSubPaths instr_273 = [] := by decide +kernel
theorem instr_273_body_gaps : bodySectionGaps instr_273 = [] := by decide +kernel

-- ORD-L-2001: Foreign Currency Accounts (Protection) Ordinance, 2001
def instr_274_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:authorised dealer", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:foreign currency", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:foreign currency accounts", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:State Bank", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_274_defs : List String :=
  ["authorised dealer", "foreign currency", "foreign currency accounts", "State Bank"]
def instr_274_internalRefs : List InternalRef :=
  [⟨"body:5", "5", "2", 4, 1, "body"⟩]
def instr_274_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-VII-1947", 222), ("body:2", "ACT-XXXIII-1956", 617), ("body:5", "ACT-VII-1947", 222), ("body:5", "ACT-IV-1969", 87), ("body:5", "Income Tax Ordinance, 1979", 962), ("body:5", "ACT-XII-1992", 310)]
def instr_274_defRefs : List (String × String × Nat) :=
  []
def instr_274 : Instr :=
  { code := "ORD-L-2001",
    title := "Foreign Currency Accounts (Protection) Ordinance, 2001",
    year := 2001,
    sections := instr_274_sections,
    defs := instr_274_defs,
    internalRefs := instr_274_internalRefs,
    externalRefs := instr_274_externalRefs,
    defRefs := instr_274_defRefs }
theorem instr_274_missing_sec : internalMissingSectionFaults instr_274 = [] := by decide +kernel
theorem instr_274_omitted_sec : internalOmittedSectionFaults instr_274 = [] := by decide +kernel
theorem instr_274_missing_sub : internalMissingSubFaults instr_274 = [] := by decide +kernel
theorem instr_274_omitted_sub : internalOmittedSubFaults instr_274 = [] := by decide +kernel
theorem instr_274_external : externalFaults statuteIndex statuteIndexTree instr_274 = [("body:5", "Income Tax Ordinance, 1979")] := by decide +kernel
theorem instr_274_defrefs : defRefFaults instr_274 = [] := by decide +kernel
theorem instr_274_dup_secs : duplicateSectionKeys instr_274 = [] := by decide +kernel
theorem instr_274_dup_subs : duplicateSubPaths instr_274 = [] := by decide +kernel
theorem instr_274_body_gaps : bodySectionGaps instr_274 = [] := by decide +kernel

-- ACT-XXII-1972: Foreign Exchange (Prevention of Payments) Act, 1972
def instr_275_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .omitted, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "6A", .inForce, []⟩,
   ⟨"body", "7", .omitted, []⟩]
def instr_275_defs : List String :=
  []
def instr_275_internalRefs : List InternalRef :=
  [⟨"body:2", "2", "2", 1, 3, "body"⟩, ⟨"body:2", "2", "3", 1, 4, "body"⟩, ⟨"body:2", "2", "1", 1, 0, "body"⟩, ⟨"body:2", "2", "3", 1, 4, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩]
def instr_275_externalRefs : List (String × String × Nat) :=
  [("body:2", "Foreign Exchange Repatriation Regulation, 1972", 962), ("body:6A", "Foreign Exchange (Repatriation) Regulation, 1972", 962)]
def instr_275_defRefs : List (String × String × Nat) :=
  []
def instr_275 : Instr :=
  { code := "ACT-XXII-1972",
    title := "Foreign Exchange (Prevention of Payments) Act, 1972",
    year := 1972,
    sections := instr_275_sections,
    defs := instr_275_defs,
    internalRefs := instr_275_internalRefs,
    externalRefs := instr_275_externalRefs,
    defRefs := instr_275_defRefs }
theorem instr_275_missing_sec : internalMissingSectionFaults instr_275 = [] := by decide +kernel
theorem instr_275_omitted_sec : internalOmittedSectionFaults instr_275 = [] := by decide +kernel
theorem instr_275_missing_sub : internalMissingSubFaults instr_275 = [] := by decide +kernel
theorem instr_275_omitted_sub : internalOmittedSubFaults instr_275 = [] := by decide +kernel
theorem instr_275_external : externalFaults statuteIndex statuteIndexTree instr_275 = [("body:2", "Foreign Exchange Repatriation Regulation, 1972"), ("body:6A", "Foreign Exchange (Repatriation) Regulation, 1972")] := by decide +kernel
theorem instr_275_defrefs : defRefFaults instr_275 = [] := by decide +kernel
theorem instr_275_dup_secs : duplicateSectionKeys instr_275 = [] := by decide +kernel
theorem instr_275_dup_subs : duplicateSubPaths instr_275 = [] := by decide +kernel
theorem instr_275_body_gaps : bodySectionGaps instr_275 = [] := by decide +kernel

-- ACT-IV-1998: Foreign Exchange (Temporary Restrictions) Act, 1998
def instr_276_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_276_defs : List String :=
  []
def instr_276_internalRefs : List InternalRef :=
  [⟨"body:4", "2", "", 1, 2, "body"⟩, ⟨"body:4", "2", "", 1, 2, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩]
def instr_276_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XII-1992", 310), ("body:3", "ACT-XII-1992", 310), ("body:5", "Foreign Exchange (Temporary Restrictions) Ordinance, 1998", 962)]
def instr_276_defRefs : List (String × String × Nat) :=
  []
def instr_276 : Instr :=
  { code := "ACT-IV-1998",
    title := "Foreign Exchange (Temporary Restrictions) Act, 1998",
    year := 1998,
    sections := instr_276_sections,
    defs := instr_276_defs,
    internalRefs := instr_276_internalRefs,
    externalRefs := instr_276_externalRefs,
    defRefs := instr_276_defRefs }
theorem instr_276_missing_sec : internalMissingSectionFaults instr_276 = [] := by decide +kernel
theorem instr_276_omitted_sec : internalOmittedSectionFaults instr_276 = [] := by decide +kernel
theorem instr_276_missing_sub : internalMissingSubFaults instr_276 = [] := by decide +kernel
theorem instr_276_omitted_sub : internalOmittedSubFaults instr_276 = [] := by decide +kernel
theorem instr_276_external : externalFaults statuteIndex statuteIndexTree instr_276 = [("body:5", "Foreign Exchange (Temporary Restrictions) Ordinance, 1998")] := by decide +kernel
theorem instr_276_defrefs : defRefFaults instr_276 = [] := by decide +kernel
theorem instr_276_dup_secs : duplicateSectionKeys instr_276 = [] := by decide +kernel
theorem instr_276_dup_subs : duplicateSubPaths instr_276 = [] := by decide +kernel
theorem instr_276_body_gaps : bodySectionGaps instr_276 = [] := by decide +kernel

-- ACT-VII-1947: Foreign Exchange Regulation Act, 1947
def instr_277_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Appellate Board", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"def:authorised dealer", .inForce⟩, ⟨"ab", .inForce⟩, ⟨"def:authorized money changer", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:currency", .inForce⟩, ⟨"ba", .inForce⟩, ⟨"def:exchange company", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:foreign currency", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:foreign exchange", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:foreign security", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:gold", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:security", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:silver", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:transfer", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .omitted⟩]⟩,
   ⟨"body", "3A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "3AA", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "3B", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/e/i", .inForce⟩, ⟨"1/e/ii", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"3B", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "19A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"3B", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "23B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .omitted⟩, ⟨"6", .omitted⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"8/prov", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩]⟩]
def instr_277_sections_1 : List Section :=
  [⟨"body", "23C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "23D", .inForce, []⟩,
   ⟨"body", "23E", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩]⟩,
   ⟨"body", "23F", .inForce, []⟩,
   ⟨"body", "23G", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23H", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "23I", .inForce, [⟨"prov", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "23J", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23K", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩]
def instr_277_sections : List Section :=
  instr_277_sections_0 ++ (instr_277_sections_1)
def instr_277_defs : List String :=
  ["Appellate Board", "authorised dealer", "authorized money changer", "currency", "exchange company", "foreign currency", "foreign exchange", "foreign security", "gold", "prescribed", "security", "silver", "transfer"]
def instr_277_internalRefs : List InternalRef :=
  [⟨"body:2", "23C", "1", 29, 0, "body"⟩, ⟨"body:2", "3", "", 2, 7, "body"⟩, ⟨"body:2", "3A", "", 3, 4, "body"⟩, ⟨"body:2", "3AA", "", 4, 7, "body"⟩, ⟨"body:3A", "3A", "1", 3, 0, "body"⟩, ⟨"body:3AA", "3AA", "1", 4, 0, "body"⟩, ⟨"body:3AA", "3AA", "1", 4, 0, "body"⟩, ⟨"body:3AA", "3AA", "1", 4, 0, "body"⟩, ⟨"body:5", "4", "", 6, 4, "body"⟩, ⟨"body:5", "5", "1/e", 7, 5, "body"⟩, ⟨"body:5", "5", "1", 7, 0, "body"⟩, ⟨"body:6", "5", "", 7, 14, "body"⟩, ⟨"body:8", "23", "", 26, 7, "body"⟩, ⟨"body:8", "8", "1", 10, 0, "body"⟩, ⟨"body:8", "8", "2", 10, 2, "body"⟩, ⟨"body:10", "10", "1", 12, 0, "body"⟩, ⟨"body:12", "12", "1", 14, 0, "body"⟩, ⟨"body:12", "12", "3", 14, 5, "body"⟩, ⟨"body:12", "12", "1", 14, 0, "body"⟩, ⟨"body:14", "14", "1", 16, 0, "body"⟩, ⟨"body:14", "14", "1", 16, 0, "body"⟩, ⟨"body:14", "14", "1", 16, 0, "body"⟩, ⟨"body:14", "14", "1", 16, 0, "body"⟩, ⟨"body:19", "23", "", 26, 7, "body"⟩, ⟨"body:19", "19", "3", 21, 3, "body"⟩, ⟨"body:19", "19", "3", 21, 3, "body"⟩, ⟨"body:19", "19", "3A", 21, 7, "body"⟩, ⟨"body:19", "19", "2", 21, 2, "body"⟩, ⟨"body:19A", "19", "", 21, 12, "body"⟩, ⟨"body:19A", "19A", "1", 22, 0, "body"⟩, ⟨"body:20", "20", "1/a", 23, 1, "body"⟩, ⟨"body:22", "19", "", 21, 12, "body"⟩, ⟨"body:23", "3", "", 2, 7, "body"⟩, ⟨"body:23", "3A", "", 3, 4, "body"⟩, ⟨"body:23", "3AA", "", 4, 7, "body"⟩, ⟨"body:23", "3B", "", 5, 1, "body"⟩, ⟨"body:23", "4", "2", 6, 1, "body"⟩, ⟨"body:23", "4", "3", 6, 2, "body"⟩, ⟨"body:23", "12", "1", 14, 0, "body"⟩, ⟨"body:23", "20", "3", 23, 7, "body"⟩, ⟨"body:23", "3", "", 2, 7, "body"⟩, ⟨"body:23", "3A", "", 3, 4, "body"⟩, ⟨"body:23", "3AA", "", 4, 7, "body"⟩, ⟨"body:23", "23", "1/c", 26, 7, "body"⟩, ⟨"body:23", "23", "3", 26, 2, "body"⟩, ⟨"body:23A", "23", "", 26, 7, "body"⟩, ⟨"body:23B", "4", "3", 6, 2, "body"⟩, ⟨"body:23B", "12", "1", 14, 0, "body"⟩, ⟨"body:23B", "20", "3", 23, 7, "body"⟩, ⟨"body:23B", "23C", "", 29, 9, "body"⟩, ⟨"body:23B", "23B", "8", 28, 15, "body"⟩, ⟨"body:23B", "23B", "9", 28, 20, "body"⟩, ⟨"body:23B", "23B", "7/a", 28, 12, "body"⟩, ⟨"body:23B", "23B", "7/a", 28, 12, "body"⟩, ⟨"body:23B", "23B", "4", 28, 8, "body"⟩, ⟨"body:23B", "23B", "7/a", 28, 12, "body"⟩, ⟨"body:23B", "23B", "7/a", 28, 12, "body"⟩, ⟨"body:23B", "23B", "4", 28, 8, "body"⟩, ⟨"body:23C", "23B", "4", 28, 8, "body"⟩, ⟨"body:23C", "23B", "5", 28, 9, "body"⟩, ⟨"body:23C", "23B", "6", 28, 10, "body"⟩, ⟨"body:23C", "23C", "3", 29, 2, "body"⟩, ⟨"body:23G", "23B", "", 28, 24, "body"⟩, ⟨"body:23G", "23G", "1", 33, 0, "body"⟩, ⟨"body:23H", "23B", "", 28, 24, "body"⟩, ⟨"body:23J", "23C", "", 29, 9, "body"⟩, ⟨"body:23J", "23J", "1/i", 36, 1, "body"⟩, ⟨"body:23J", "23J", "1/ii", 36, 2, "body"⟩, ⟨"body:23J", "23J", "1/iii", 36, 3, "body"⟩, ⟨"body:23J", "23J", "1", 36, 0, "body"⟩, ⟨"body:23J", "23J", "1", 36, 0, "body"⟩, ⟨"body:23J", "23J", "1/i", 36, 1, "body"⟩, ⟨"body:23J", "23J", "1/ii", 36, 2, "body"⟩, ⟨"body:23K", "3", "", 2, 7, "body"⟩, ⟨"body:23K", "3A", "", 3, 4, "body"⟩, ⟨"body:23K", "3AA", "", 4, 7, "body"⟩, ⟨"body:23K", "4", "2", 6, 1, "body"⟩, ⟨"body:23K", "23K", "3", 37, 4, "body"⟩, ⟨"body:24", "5", "1/c", 7, 3, "body"⟩, ⟨"body:24", "9", "a", 11, 0, "body"⟩]
def instr_277_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIII-1956", 617), ("body:3AA", "Companies Ordinance, 1984", 962), ("body:8", "ACT-IV-1969", 87), ("body:19", "ACT-V-1898", 164), ("body:19", "Income Tax Ordinance, 1979", 962), ("body:19", "Income Tax Ordinance, 1979", 962), ("body:19", "Income Tax Ordinance, 1979", 962), ("body:19", "Income Tax Ordinance, 1979", 962), ("body:21", "ACT-XXVI-1881", 561), ("body:23", "ACT-V-1898", 164), ("body:23", "ACT-V-1898", 164), ("body:23", "Income Tax Ordinance, 1979", 962), ("body:23", "Income Tax Ordinance, 1979", 962), ("body:23", "ACT-XLV-1860", 399), ("body:23A", "ACT-V-1898", 164), ("body:23A", "ACT-V-1898", 164), ("body:23A", "ACT-XLV-1860", 399), ("body:23A", "ACT-XLV-1860", 399), ("body:23A", "ACT-V-1898", 164), ("body:23E", "ACT-V-1908", 165), ("body:23F", "ACT-XLV-1860", 399), ("body:23F", "ACT-XLV-1860", 399), ("body:23F", "ACT-V-1898", 164), ("body:23F", "ACT-V-1898", 164), ("body:23G", "ACT-III-1909", 52), ("body:23G", "ACT-V-1920", 169), ("body:23J", "ORD-LVII-1962", 726), ("body:23J", "Companies Ordinance 1984", 962)]
def instr_277_defRefs : List (String × String × Nat) :=
  []
def instr_277 : Instr :=
  { code := "ACT-VII-1947",
    title := "Foreign Exchange Regulation Act, 1947",
    year := 1947,
    sections := instr_277_sections,
    defs := instr_277_defs,
    internalRefs := instr_277_internalRefs,
    externalRefs := instr_277_externalRefs,
    defRefs := instr_277_defRefs }
theorem instr_277_missing_sec : internalMissingSectionFaults instr_277 = [] := by decide +kernel
theorem instr_277_omitted_sec : internalOmittedSectionFaults instr_277 = [] := by decide +kernel
theorem instr_277_missing_sub : internalMissingSubFaults instr_277 = [("body:23", "23", "1/c")] := by decide +kernel
theorem instr_277_omitted_sub : internalOmittedSubFaults instr_277 = [("body:23C", "23B", "5"), ("body:23C", "23B", "6")] := by decide +kernel
theorem instr_277_external : externalFaults statuteIndex statuteIndexTree instr_277 = [("body:3AA", "Companies Ordinance, 1984"), ("body:19", "Income Tax Ordinance, 1979"), ("body:19", "Income Tax Ordinance, 1979"), ("body:19", "Income Tax Ordinance, 1979"), ("body:19", "Income Tax Ordinance, 1979"), ("body:23", "Income Tax Ordinance, 1979"), ("body:23", "Income Tax Ordinance, 1979"), ("body:23J", "Companies Ordinance 1984")] := by decide +kernel
theorem instr_277_defrefs : defRefFaults instr_277 = [] := by decide +kernel
theorem instr_277_dup_secs : duplicateSectionKeys instr_277 = [] := by decide +kernel
def instr_277_dup_subs_expected_0 : List (String × String) := []
theorem instr_277_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_277_sections_0, [], [], [], []⟩ = instr_277_dup_subs_expected_0 := by decide +kernel
def instr_277_dup_subs_expected_1 : List (String × String) := []
theorem instr_277_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_277_sections_1, [], [], [], []⟩ = instr_277_dup_subs_expected_1 := by decide +kernel
theorem instr_277_dup_subs : duplicateSubPaths instr_277 = instr_277_dup_subs_expected_0 ++ (instr_277_dup_subs_expected_1) := ((splitDupSub instr_277_sections_0 (instr_277_sections_1)).trans (appEq instr_277_dup_subs_0 instr_277_dup_subs_1))
theorem instr_277_body_gaps : bodySectionGaps instr_277 = [] := by decide +kernel

-- ACT-XXXV-2022: Foreign Investment (Promotion and Protection) Act, 2022
def instr_278_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:concerned Government", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:enterprise", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:export processing zone", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Federal Government", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:Federal Government entity", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:financial institution", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:Government servant", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:ICT", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:investment", .inForce⟩, ⟨"1/i/i", .inForce⟩, ⟨"1/i/ii", .inForce⟩, ⟨"1/i/iii", .inForce⟩, ⟨"1/i/iv", .inForce⟩, ⟨"1/i/v", .inForce⟩, ⟨"1/i/vi", .inForce⟩, ⟨"1/i/vii", .inForce⟩, ⟨"1/i/viii", .inForce⟩, ⟨"1/i/ix", .inForce⟩, ⟨"1/i/x", .inForce⟩, ⟨"1/i/xi", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:investment agreement", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:investment incentive", .inForce⟩, ⟨"1/k/i", .inForce⟩, ⟨"1/k/ii", .inForce⟩, ⟨"1/k/iii", .inForce⟩, ⟨"1/k/iv", .inForce⟩, ⟨"1/k/v", .inForce⟩, ⟨"1/k/vi", .inForce⟩, ⟨"1/k/vii", .inForce⟩, ⟨"1/k/viii", .inForce⟩, ⟨"1/k/ix", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:investor", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:protected account", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:protected benefit", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:Provincial Government", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:Provincial Government entity", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:qualified investment", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:Schedule", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"13/prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch2", "8A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch2", "16A", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch2", "partVII", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/3", .inForce⟩]⟩,
   ⟨"sch2", "partVII/1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"sch2", "partVII/2", .inForce, [⟨"prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch3", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩, ⟨"u", .inForce⟩, ⟨"v", .inForce⟩, ⟨"w", .inForce⟩, ⟨"x", .inForce⟩]⟩,
   ⟨"sch3", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch3", "3", .inForce, [⟨"a", .inForce⟩]⟩,
   ⟨"sch3", "4", .inForce, [⟨"a", .inForce⟩]⟩,
   ⟨"sch3", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩]
def instr_278_defs : List String :=
  ["concerned Government", "enterprise", "export processing zone", "Federal Government", "Federal Government entity", "financial institution", "Government servant", "ICT", "investment", "investment agreement", "investment incentive", "investor", "protected account", "protected benefit", "Provincial Government", "Provincial Government entity", "qualified investment", "Schedule"]
def instr_278_internalRefs : List InternalRef :=
  [⟨"body:2", "2", "1/i", 1, 17, "body"⟩, ⟨"body:2", "2", "3", 1, 58, "body"⟩, ⟨"body:2", "2", "1/i", 1, 17, "body"⟩, ⟨"body:6", "5", "", 4, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:13", "13", "5", 12, 5, "body"⟩, ⟨"body:14", "14", "2", 13, 1, "body"⟩, ⟨"sch2:8A", "3", "", 2, 16, "body"⟩, ⟨"sch2:partVII/2", "6", "", 5, 0, "body"⟩]
def instr_278_externalRefs_0 : List (String × String × Nat) :=
  [("body:2", "ORD-IV-1980", 694), ("body:2", "ACT-XIX-2017", 374), ("body:2", "ACT-LXXI-1973", 151), ("body:2", "ACT-XIX-2017", 374), ("body:4", "ORD-XLIX-2001", 824), ("body:4", "ACT-VII-1990", 228), ("body:4", "Finance Act, 2022", 962), ("body:4", "ACT-IV-1969", 87), ("body:4", "ORD-LVII-1962", 726), ("body:4", "ACT-VII-1947", 222), ("body:4", "ORD-IV-1980", 694), ("body:12", "ACT-XIV-2013", 348), ("body:13", "ORD-V-2003", 750), ("sch2:8A", "ORD-XXXVI-1971", 935), ("sch2:8A", "ORD-XXXVI-1971", 935), ("sch2:16A", "ACT-IV-1969", 87), ("sch2:16A", "ACT-IV-1969", 87), ("sch2:16A", "ACT-IV-1969", 87), ("sch2:partVII/1", "ACT-IV-1969", 87), ("sch2:partVII/2", "ORD-XLIX-2001", 824), ("sch2:partVII/2", "Sindh Companies Profits (Worker's Participation) Act, 2015", 962), ("sch2:partVII/2", "Sindh Companies Profits (Worker's Participation) Act, 2015", 962), ("sch2:partVII/2", "ORD-XLIX-2001", 824), ("sch2:partVII/2", "Sindh Workers Welfare Fund Act, 2014", 962), ("sch2:partVII/2", "Sindh Workers Welfare Fund Act, 2014", 962), ("sch2:partVII/2", "Sindh Development and Maintenance of Infrastructure Cess Act, 2017", 962), ("sch2:partVII/2", "Sindh Development and Maintenance of Infrastructure Cess Act, 2017", 962), ("sch2:partVII/2", "Balochistan Development and Maintenance of Infrastructure Cess Act, 2021", 962), ("sch2:partVII/2", "Balochistan Development and Maintenance of Infrastructure Cess Act, 2021", 962), ("sch2:partVII/2", "Balochistan Workers Welfare Fund Act, 2022", 962), ("sch2:partVII/2", "Balochistan Workers Welfare Fund Act, 2022", 962), ("sch2:partVII/2", "Balochistan Excise Duty on Minerals (Labour Welfare) Act, 1967", 962), ("sch2:partVII/2", "Balochistan Excise Duty on Minerals (Labour Welfare) Act, 1967", 962), ("sch2:partVII/2", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 950), ("sch2:partVII/2", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 950), ("sch2:partVII/2", "ORD-XLIX-2001", 824), ("sch2:partVII/2", "ORD-XLIX-2001", 824), ("sch3:1", "ORD-XLIX-2001", 824), ("sch3:1", "ORD-XLIX-2001", 824), ("sch3:1", "ORD-XLIX-2001", 824), ("sch3:1", "Applicability of the Foreign Exchange Regulations Act, 1947", 962), ("sch3:1", "ORD-LVII-1962", 726), ("sch3:1", "Export Processing Zones from Foreign Exchange Regulations Act, 1947", 962), ("sch3:1", "Export Processing Zones from the Insurance Act, 1938", 962), ("sch3:1", "Pakistan Insurance Corporation Act, 1957", 962), ("sch3:1", "ORD-IV-1980", 694), ("sch3:1", "Balochistan Development and Maintenance of Infrastructure Cess Act, 2021", 962), ("sch3:1", "Sindh Development and Maintenance of Infrastructure Cess Act, 2017", 962), ("sch3:1", "WWF Ordinance, 1971", 962), ("sch3:1", "Balochistan Companies Profits (Workers Participation) Act, 2022", 962), ("sch3:1", "Balochistan Excise Duty on Minerals (Labour Welfare) Act, 1967", 962), ("sch3:1", "Balochistan Workers Welfare Fund Act, 2022", 962), ("sch3:1", "ACT-XXXI-1946", 598), ("sch3:1", "ACT-II-1899", 26)]
def instr_278_externalRefs_1 : List (String × String × Nat) :=
  [("sch3:1", "ACT-XVI-1908", 433), ("sch3:1", "Sindh Workers Welfare Fund Act, 2014", 962), ("sch3:1", "ACT-II-1899", 26), ("sch3:1", "Regulation of Mines and Oilfields and Mineral Development (Government Control) Act, 1948", 962), ("sch3:1", "Finance Act, 2022", 962), ("sch3:2", "ORD-XLIX-2001", 824), ("sch3:2", "Balochistan Sales Tax on Services Act, 2015", 962), ("sch3:2", "Sales Tax on Services Act, 2011", 962), ("sch3:3", "ORD-XLIX-2001", 824), ("sch3:3", "ACT-XII-1968", 309), ("sch3:4", "ORD-XLIX-2001", 824), ("sch3:4", "ACT-II-1899", 26), ("sch3:5", "ORD-XLIX-2001", 824)]
def instr_278_externalRefs : List (String × String × Nat) :=
  instr_278_externalRefs_0 ++ (instr_278_externalRefs_1)
def instr_278_defRefs : List (String × String × Nat) :=
  []
def instr_278 : Instr :=
  { code := "ACT-XXXV-2022",
    title := "Foreign Investment (Promotion and Protection) Act, 2022",
    year := 2022,
    sections := instr_278_sections,
    defs := instr_278_defs,
    internalRefs := instr_278_internalRefs,
    externalRefs := instr_278_externalRefs,
    defRefs := instr_278_defRefs }
theorem instr_278_missing_sec : internalMissingSectionFaults instr_278 = [] := by decide +kernel
theorem instr_278_omitted_sec : internalOmittedSectionFaults instr_278 = [] := by decide +kernel
theorem instr_278_missing_sub : internalMissingSubFaults instr_278 = [("body:2", "2", "3")] := by decide +kernel
theorem instr_278_omitted_sub : internalOmittedSubFaults instr_278 = [] := by decide +kernel
def instr_278_external_expected_0 : List (String × String) :=
  [("body:4", "Finance Act, 2022"), ("sch2:partVII/2", "Sindh Companies Profits (Worker's Participation) Act, 2015"), ("sch2:partVII/2", "Sindh Companies Profits (Worker's Participation) Act, 2015"), ("sch2:partVII/2", "Sindh Workers Welfare Fund Act, 2014"), ("sch2:partVII/2", "Sindh Workers Welfare Fund Act, 2014"), ("sch2:partVII/2", "Sindh Development and Maintenance of Infrastructure Cess Act, 2017"), ("sch2:partVII/2", "Sindh Development and Maintenance of Infrastructure Cess Act, 2017"), ("sch2:partVII/2", "Balochistan Development and Maintenance of Infrastructure Cess Act, 2021"), ("sch2:partVII/2", "Balochistan Development and Maintenance of Infrastructure Cess Act, 2021"), ("sch2:partVII/2", "Balochistan Workers Welfare Fund Act, 2022"), ("sch2:partVII/2", "Balochistan Workers Welfare Fund Act, 2022"), ("sch2:partVII/2", "Balochistan Excise Duty on Minerals (Labour Welfare) Act, 1967"), ("sch2:partVII/2", "Balochistan Excise Duty on Minerals (Labour Welfare) Act, 1967"), ("sch3:1", "Applicability of the Foreign Exchange Regulations Act, 1947"), ("sch3:1", "Export Processing Zones from Foreign Exchange Regulations Act, 1947"), ("sch3:1", "Export Processing Zones from the Insurance Act, 1938"), ("sch3:1", "Pakistan Insurance Corporation Act, 1957"), ("sch3:1", "Balochistan Development and Maintenance of Infrastructure Cess Act, 2021"), ("sch3:1", "Sindh Development and Maintenance of Infrastructure Cess Act, 2017"), ("sch3:1", "WWF Ordinance, 1971"), ("sch3:1", "Balochistan Companies Profits (Workers Participation) Act, 2022"), ("sch3:1", "Balochistan Excise Duty on Minerals (Labour Welfare) Act, 1967"), ("sch3:1", "Balochistan Workers Welfare Fund Act, 2022")]
theorem instr_278_external_0 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_278_externalRefs_0, []⟩ = instr_278_external_expected_0 := by decide +kernel
def instr_278_external_expected_1 : List (String × String) :=
  [("sch3:1", "Sindh Workers Welfare Fund Act, 2014"), ("sch3:1", "Regulation of Mines and Oilfields and Mineral Development (Government Control) Act, 1948"), ("sch3:1", "Finance Act, 2022"), ("sch3:2", "Balochistan Sales Tax on Services Act, 2015"), ("sch3:2", "Sales Tax on Services Act, 2011")]
theorem instr_278_external_1 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_278_externalRefs_1, []⟩ = instr_278_external_expected_1 := by decide +kernel
theorem instr_278_external : externalFaults statuteIndex statuteIndexTree instr_278 = instr_278_external_expected_0 ++ (instr_278_external_expected_1) :=
  ((splitExternal statuteIndex statuteIndexTree instr_278 instr_278_externalRefs_0 (instr_278_externalRefs_1) rfl).trans
    (appEq instr_278_external_0 instr_278_external_1))
theorem instr_278_defrefs : defRefFaults instr_278 = [] := by decide +kernel
theorem instr_278_dup_secs : duplicateSectionKeys instr_278 = [] := by decide +kernel
theorem instr_278_dup_subs : duplicateSubPaths instr_278 = [] := by decide +kernel
theorem instr_278_body_gaps : bodySectionGaps instr_278 = [] := by decide +kernel

-- ACT-XLII-1976: Foreign Private Investment (Promotion and Protection) Act, 1976
def instr_279_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:foreign capital", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:foreign private investment", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:industrial undertaking", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"c/iv", .inForce⟩, ⟨"c/v", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .omitted, []⟩]
def instr_279_defs : List String :=
  ["foreign capital", "foreign private investment", "industrial undertaking"]
def instr_279_internalRefs : List InternalRef :=
  [⟨"body:6", "6", "a", 5, 0, "body"⟩]
def instr_279_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Act, 1913", 962), ("body:6", "ACT-VII-1947", 222)]
def instr_279_defRefs : List (String × String × Nat) :=
  []
def instr_279 : Instr :=
  { code := "ACT-XLII-1976",
    title := "Foreign Private Investment (Promotion and Protection) Act, 1976",
    year := 1976,
    sections := instr_279_sections,
    defs := instr_279_defs,
    internalRefs := instr_279_internalRefs,
    externalRefs := instr_279_externalRefs,
    defRefs := instr_279_defRefs }
theorem instr_279_missing_sec : internalMissingSectionFaults instr_279 = [] := by decide +kernel
theorem instr_279_omitted_sec : internalOmittedSectionFaults instr_279 = [] := by decide +kernel
theorem instr_279_missing_sub : internalMissingSubFaults instr_279 = [] := by decide +kernel
theorem instr_279_omitted_sub : internalOmittedSubFaults instr_279 = [] := by decide +kernel
theorem instr_279_external : externalFaults statuteIndex statuteIndexTree instr_279 = [("body:2", "Companies Act, 1913")] := by decide +kernel
theorem instr_279_defrefs : defRefFaults instr_279 = [] := by decide +kernel
theorem instr_279_dup_secs : duplicateSectionKeys instr_279 = [] := by decide +kernel
theorem instr_279_dup_subs : duplicateSubPaths instr_279 = [] := by decide +kernel
theorem instr_279_body_gaps : bodySectionGaps instr_279 = [] := by decide +kernel

-- ACT-XXXI-1946: Foreigners Act, 1946
def instr_280_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:foreigner", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:specified", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/e/i", .inForce⟩, ⟨"2/e/ii", .inForce⟩, ⟨"2/e/iii", .inForce⟩, ⟨"2/e/iv", .inForce⟩, ⟨"2/e/v", .inForce⟩, ⟨"2/e/vi", .inForce⟩, ⟨"2/e/vii", .inForce⟩, ⟨"2/e/viii", .inForce⟩, ⟨"2/e/ix", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13A", .inForce, []⟩,
   ⟨"body", "13B", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14A", .inForce, []⟩,
   ⟨"body", "14B", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "14C", .inForce, []⟩,
   ⟨"body", "14D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_280_defs : List String :=
  ["foreigner", "prescribed", "specified"]
def instr_280_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "2", 2, 1, "body"⟩, ⟨"body:4", "3", "2/g", 2, 17, "body"⟩, ⟨"body:4", "3", "2/e", 2, 6, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "2", 6, 2, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:9", "8", "", 7, 4, "body"⟩, ⟨"body:13", "3", "", 2, 20, "body"⟩, ⟨"body:14", "3", "2/f", 2, 16, "body"⟩]
def instr_280_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XXXV-1952", 636), ("body:9", "Evidence Act, 1872", 962), ("body:14A", "ACT-V-1898", 164), ("body:14D", "ORD-VIII-2000", 771), ("body:16", "ACT-XVI-1939", 436), ("body:16", "ACT-XX-1974", 487), ("body:17", "Alien Registration Authority (Composition and Functions) Order, 2001", 962), ("body:17", "ORD-VIII-2000", 771)]
def instr_280_defRefs : List (String × String × Nat) :=
  []
def instr_280 : Instr :=
  { code := "ACT-XXXI-1946",
    title := "Foreigners Act, 1946",
    year := 1946,
    sections := instr_280_sections,
    defs := instr_280_defs,
    internalRefs := instr_280_internalRefs,
    externalRefs := instr_280_externalRefs,
    defRefs := instr_280_defRefs }
theorem instr_280_missing_sec : internalMissingSectionFaults instr_280 = [] := by decide +kernel
theorem instr_280_omitted_sec : internalOmittedSectionFaults instr_280 = [] := by decide +kernel
theorem instr_280_missing_sub : internalMissingSubFaults instr_280 = [] := by decide +kernel
theorem instr_280_omitted_sub : internalOmittedSubFaults instr_280 = [] := by decide +kernel
theorem instr_280_external : externalFaults statuteIndex statuteIndexTree instr_280 = [("body:9", "Evidence Act, 1872"), ("body:17", "Alien Registration Authority (Composition and Functions) Order, 2001")] := by decide +kernel
theorem instr_280_defrefs : defRefFaults instr_280 = [] := by decide +kernel
theorem instr_280_dup_secs : duplicateSectionKeys instr_280 = [] := by decide +kernel
theorem instr_280_dup_subs : duplicateSubPaths instr_280 = [] := by decide +kernel
theorem instr_280_body_gaps : bodySectionGaps instr_280 = [] := by decide +kernel

end PkLaw.Gen
