-- shard-weight: 11941 heavy=false
-- Generated shard pk-acts-28 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-LXIII-1973, PK-1976-REPRESENTATION-OF-PEOPLE-ACT-1976, ORD-II-1969, ORD-XXXIII-1977, ORD-XXI-1965, ACT-I-1890, ACT-VIII-1992, ORD-XXX-1977, ACT-XXXIV-2017, ACT-XXIV-2012, ORD-III-1947, ORD-LXXVI-2002, ORD-XXVIII-1961, ACT-XXIV-1950-2, PK-1972-RULERS-OF-ACCEDING-STATES-ABOLITION-OF-PRIVY-PURSES-AND-PRIVILEGES-ORDER-1972, ACT-XXIV-1937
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

-- ACT-LXIII-1973: Removal of Accused Persons Act, 1973
def instr_777_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .omitted, []⟩]
def instr_777_defs : List String :=
  []
def instr_777_internalRefs : List InternalRef :=
  []
def instr_777_externalRefs : List (String × String × Nat) :=
  []
def instr_777_defRefs : List (String × String × Nat) :=
  []
def instr_777 : Instr :=
  { code := "ACT-LXIII-1973",
    title := "Removal of Accused Persons Act, 1973",
    year := 1973,
    sections := instr_777_sections,
    defs := instr_777_defs,
    internalRefs := instr_777_internalRefs,
    externalRefs := instr_777_externalRefs,
    defRefs := instr_777_defRefs }
theorem instr_777_missing_sec : internalMissingSectionFaults instr_777 = [] := by decide +kernel
theorem instr_777_omitted_sec : internalOmittedSectionFaults instr_777 = [] := by decide +kernel
theorem instr_777_missing_sub : internalMissingSubFaults instr_777 = [] := by decide +kernel
theorem instr_777_omitted_sub : internalOmittedSubFaults instr_777 = [] := by decide +kernel
theorem instr_777_external : externalFaults statuteIndex statuteIndexTree instr_777 = [] := by decide +kernel
theorem instr_777_defrefs : defRefFaults instr_777 = [] := by decide +kernel
theorem instr_777_dup_secs : duplicateSectionKeys instr_777 = [] := by decide +kernel
theorem instr_777_dup_subs : duplicateSubPaths instr_777 = [] := by decide +kernel
theorem instr_777_body_gaps : bodySectionGaps instr_777 = [] := by decide +kernel

-- PK-1976-REPRESENTATION-OF-PEOPLE-ACT-1976: Representation Of People Act, 1976
def instr_778_sections : List Section :=
  []
def instr_778_defs : List String :=
  []
def instr_778_internalRefs : List InternalRef :=
  []
def instr_778_externalRefs : List (String × String × Nat) :=
  []
def instr_778_defRefs : List (String × String × Nat) :=
  []
def instr_778 : Instr :=
  { code := "PK-1976-REPRESENTATION-OF-PEOPLE-ACT-1976",
    title := "Representation Of People Act, 1976",
    year := 1976,
    sections := instr_778_sections,
    defs := instr_778_defs,
    internalRefs := instr_778_internalRefs,
    externalRefs := instr_778_externalRefs,
    defRefs := instr_778_defRefs }
theorem instr_778_missing_sec : internalMissingSectionFaults instr_778 = [] := by decide +kernel
theorem instr_778_omitted_sec : internalOmittedSectionFaults instr_778 = [] := by decide +kernel
theorem instr_778_missing_sub : internalMissingSubFaults instr_778 = [] := by decide +kernel
theorem instr_778_omitted_sub : internalOmittedSubFaults instr_778 = [] := by decide +kernel
theorem instr_778_external : externalFaults statuteIndex statuteIndexTree instr_778 = [] := by decide +kernel
theorem instr_778_defrefs : defRefFaults instr_778 = [] := by decide +kernel
theorem instr_778_dup_secs : duplicateSectionKeys instr_778 = [] := by decide +kernel
theorem instr_778_dup_subs : duplicateSubPaths instr_778 = [] := by decide +kernel
theorem instr_778_body_gaps : bodySectionGaps instr_778 = [] := by decide +kernel

-- ORD-II-1969: Requisitioned Land (Continuance of Powers) Ordinance, 1969
def instr_779_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:appropriate Government", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:requisitioned land", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/e/i", .inForce⟩, ⟨"2/e/ii", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩]
def instr_779_defs : List String :=
  ["appropriate Government", "requisitioned land"]
def instr_779_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "3", 3, 2, "body"⟩, ⟨"body:5", "3", "", 2, 1, "body"⟩, ⟨"body:5", "5", "3", 4, 2, "body"⟩, ⟨"body:5", "5", "3", 4, 2, "body"⟩, ⟨"body:5", "5", "3/a", 4, 3, "body"⟩, ⟨"body:6", "5", "", 4, 7, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "3", "", 2, 1, "body"⟩, ⟨"body:7", "6", "", 5, 15, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩]
def instr_779_externalRefs : List (String × String × Nat) :=
  [("body:1", "Defence of Pakistan Ordinance, 1965", 962), ("body:1", "the Constitution", 962), ("body:2", "Defence of Pakistan Ordinance, 1965", 962), ("body:3", "Defence of Pakistan Ordinance, 1965", 962), ("body:6", "Defence of Pakistan Ordinance, 1965", 962), ("body:6", "ACT-I-1894", 5), ("body:6", "Defence of Pakistan Ordinance, 1965", 962), ("body:6", "ACT-I-1894", 5), ("body:6", "Defence of Pakistan Ordinance, 1965", 962), ("body:7", "ACT-XLV-1860", 399), ("body:7", "ACT-XLV-1860", 399), ("body:10", "Defence of Pakistan Ordinance, 1965", 962)]
def instr_779_defRefs : List (String × String × Nat) :=
  []
def instr_779 : Instr :=
  { code := "ORD-II-1969",
    title := "Requisitioned Land (Continuance of Powers) Ordinance, 1969",
    year := 1969,
    sections := instr_779_sections,
    defs := instr_779_defs,
    internalRefs := instr_779_internalRefs,
    externalRefs := instr_779_externalRefs,
    defRefs := instr_779_defRefs }
theorem instr_779_missing_sec : internalMissingSectionFaults instr_779 = [] := by decide +kernel
theorem instr_779_omitted_sec : internalOmittedSectionFaults instr_779 = [] := by decide +kernel
theorem instr_779_missing_sub : internalMissingSubFaults instr_779 = [] := by decide +kernel
theorem instr_779_omitted_sub : internalOmittedSubFaults instr_779 = [] := by decide +kernel
theorem instr_779_external : externalFaults statuteIndex statuteIndexTree instr_779 = [("body:1", "Defence of Pakistan Ordinance, 1965"), ("body:1", "the Constitution"), ("body:2", "Defence of Pakistan Ordinance, 1965"), ("body:3", "Defence of Pakistan Ordinance, 1965"), ("body:6", "Defence of Pakistan Ordinance, 1965"), ("body:6", "Defence of Pakistan Ordinance, 1965"), ("body:6", "Defence of Pakistan Ordinance, 1965"), ("body:10", "Defence of Pakistan Ordinance, 1965")] := by decide +kernel
theorem instr_779_defrefs : defRefFaults instr_779 = [] := by decide +kernel
theorem instr_779_dup_secs : duplicateSectionKeys instr_779 = [] := by decide +kernel
theorem instr_779_dup_subs : duplicateSubPaths instr_779 = [] := by decide +kernel
theorem instr_779_body_gaps : bodySectionGaps instr_779 = [] := by decide +kernel

-- ORD-XXXIII-1977: Requisitioned Land (Continuanceof Powers) Ordinance, 1977
def instr_780_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:requisitioned land", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩]
def instr_780_defs : List String :=
  ["requisitioned land"]
def instr_780_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "3", 3, 2, "body"⟩, ⟨"body:6", "3", "", 2, 1, "body"⟩, ⟨"body:6", "5", "", 4, 1, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩]
def instr_780_externalRefs : List (String × String × Nat) :=
  [("body:2", "Defence of Pakistan Ordinance, 1971", 962), ("body:3", "Defence of Pakistan Ordinance, 1971", 962), ("body:6", "ACT-XLV-1860", 399), ("body:6", "ACT-XLV-1860", 399), ("body:9", "Defence of Pakistan Ordinance, 1971", 962)]
def instr_780_defRefs : List (String × String × Nat) :=
  []
def instr_780 : Instr :=
  { code := "ORD-XXXIII-1977",
    title := "Requisitioned Land (Continuanceof Powers) Ordinance, 1977",
    year := 1977,
    sections := instr_780_sections,
    defs := instr_780_defs,
    internalRefs := instr_780_internalRefs,
    externalRefs := instr_780_externalRefs,
    defRefs := instr_780_defRefs }
theorem instr_780_missing_sec : internalMissingSectionFaults instr_780 = [] := by decide +kernel
theorem instr_780_omitted_sec : internalOmittedSectionFaults instr_780 = [] := by decide +kernel
theorem instr_780_missing_sub : internalMissingSubFaults instr_780 = [] := by decide +kernel
theorem instr_780_omitted_sub : internalOmittedSubFaults instr_780 = [] := by decide +kernel
theorem instr_780_external : externalFaults statuteIndex statuteIndexTree instr_780 = [("body:2", "Defence of Pakistan Ordinance, 1971"), ("body:3", "Defence of Pakistan Ordinance, 1971"), ("body:9", "Defence of Pakistan Ordinance, 1971")] := by decide +kernel
theorem instr_780_defrefs : defRefFaults instr_780 = [] := by decide +kernel
theorem instr_780_dup_secs : duplicateSectionKeys instr_780 = [] := by decide +kernel
theorem instr_780_dup_subs : duplicateSubPaths instr_780 = [] := by decide +kernel
theorem instr_780_body_gaps : bodySectionGaps instr_780 = [] := by decide +kernel

-- ORD-XXI-1965: Reservists (Reinstatement in Civil Employment) Ordinance, 1965
def instr_781_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:employer", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4A", .inForce, [⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩]
def instr_781_defs : List String :=
  ["employer"]
def instr_781_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "2", 2, 2, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "3", 2, 3, "body"⟩]
def instr_781_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLVII-1950", 406), ("body:2", "ACT-XXXIX-1952", 632), ("body:2", "ACT-VI-1953", 199), ("body:2", "ORD-XXXV-1961", 933), ("body:4A", "ACT-V-1898", 164)]
def instr_781_defRefs : List (String × String × Nat) :=
  []
def instr_781 : Instr :=
  { code := "ORD-XXI-1965",
    title := "Reservists (Reinstatement in Civil Employment) Ordinance, 1965",
    year := 1965,
    sections := instr_781_sections,
    defs := instr_781_defs,
    internalRefs := instr_781_internalRefs,
    externalRefs := instr_781_externalRefs,
    defRefs := instr_781_defRefs }
theorem instr_781_missing_sec : internalMissingSectionFaults instr_781 = [] := by decide +kernel
theorem instr_781_omitted_sec : internalOmittedSectionFaults instr_781 = [] := by decide +kernel
theorem instr_781_missing_sub : internalMissingSubFaults instr_781 = [] := by decide +kernel
theorem instr_781_omitted_sub : internalOmittedSubFaults instr_781 = [] := by decide +kernel
theorem instr_781_external : externalFaults statuteIndex statuteIndexTree instr_781 = [] := by decide +kernel
theorem instr_781_defrefs : defRefFaults instr_781 = [] := by decide +kernel
theorem instr_781_dup_secs : duplicateSectionKeys instr_781 = [] := by decide +kernel
theorem instr_781_dup_subs : duplicateSubPaths instr_781 = [] := by decide +kernel
theorem instr_781_body_gaps : bodySectionGaps instr_781 = [] := by decide +kernel

-- ACT-I-1890: Revenue Recovery Act, 1890
def instr_782_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:Collector", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:defaulter", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .omitted, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .omitted, []⟩]
def instr_782_defs : List String :=
  ["Collector", "defaulter"]
def instr_782_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1", 3, 0, "body"⟩]
def instr_782_externalRefs : List (String × String × Nat) :=
  []
def instr_782_defRefs : List (String × String × Nat) :=
  []
def instr_782 : Instr :=
  { code := "ACT-I-1890",
    title := "Revenue Recovery Act, 1890",
    year := 1890,
    sections := instr_782_sections,
    defs := instr_782_defs,
    internalRefs := instr_782_internalRefs,
    externalRefs := instr_782_externalRefs,
    defRefs := instr_782_defRefs }
theorem instr_782_missing_sec : internalMissingSectionFaults instr_782 = [] := by decide +kernel
theorem instr_782_omitted_sec : internalOmittedSectionFaults instr_782 = [] := by decide +kernel
theorem instr_782_missing_sub : internalMissingSubFaults instr_782 = [] := by decide +kernel
theorem instr_782_omitted_sub : internalOmittedSubFaults instr_782 = [] := by decide +kernel
theorem instr_782_external : externalFaults statuteIndex statuteIndexTree instr_782 = [] := by decide +kernel
theorem instr_782_defrefs : defRefFaults instr_782 = [] := by decide +kernel
theorem instr_782_dup_secs : duplicateSectionKeys instr_782 = [] := by decide +kernel
theorem instr_782_dup_subs : duplicateSubPaths instr_782 = [] := by decide +kernel
theorem instr_782_body_gaps : bodySectionGaps instr_782 = [] := by decide +kernel

-- ACT-VIII-1992: Revocation of Privileges Act, 1992
def instr_783_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩]
def instr_783_defs : List String :=
  []
def instr_783_internalRefs : List InternalRef :=
  []
def instr_783_externalRefs : List (String × String × Nat) :=
  []
def instr_783_defRefs : List (String × String × Nat) :=
  []
def instr_783 : Instr :=
  { code := "ACT-VIII-1992",
    title := "Revocation of Privileges Act, 1992",
    year := 1992,
    sections := instr_783_sections,
    defs := instr_783_defs,
    internalRefs := instr_783_internalRefs,
    externalRefs := instr_783_externalRefs,
    defRefs := instr_783_defRefs }
theorem instr_783_missing_sec : internalMissingSectionFaults instr_783 = [] := by decide +kernel
theorem instr_783_omitted_sec : internalOmittedSectionFaults instr_783 = [] := by decide +kernel
theorem instr_783_missing_sub : internalMissingSubFaults instr_783 = [] := by decide +kernel
theorem instr_783_omitted_sub : internalOmittedSubFaults instr_783 = [] := by decide +kernel
theorem instr_783_external : externalFaults statuteIndex statuteIndexTree instr_783 = [] := by decide +kernel
theorem instr_783_defrefs : defRefFaults instr_783 = [] := by decide +kernel
theorem instr_783_dup_secs : duplicateSectionKeys instr_783 = [] := by decide +kernel
theorem instr_783_dup_subs : duplicateSubPaths instr_783 = [] := by decide +kernel
theorem instr_783_body_gaps : bodySectionGaps instr_783 = [] := by decide +kernel

-- ORD-XXX-1977: Rice Milling Control and Development (Repeal) Ordinance, 1977
def instr_784_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:repealed Act", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩]
def instr_784_defs : List String :=
  ["repealed Act"]
def instr_784_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:6", "8", "", 7, 2, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:9", "3", "", 2, 9, "body"⟩, ⟨"body:12", "5", "", 4, 3, "body"⟩]
def instr_784_externalRefs : List (String × String × Nat) :=
  [("body:2", "Rice Milling Control and Development Act, 1976", 962), ("body:3", "ACT-IX-1908", 106), ("body:8", "Industrial Development Bank of Pakistan Ordinance, 1961", 962), ("body:8", "Industrial Development Bank of Pakistan Ordinance, 1961", 962), ("body:8", "Industrial Development Bank of Pakistan Ordinance, 1961", 962), ("body:15", "Rice Milling Control and Development Act, 1976", 962)]
def instr_784_defRefs : List (String × String × Nat) :=
  []
def instr_784 : Instr :=
  { code := "ORD-XXX-1977",
    title := "Rice Milling Control and Development (Repeal) Ordinance, 1977",
    year := 1977,
    sections := instr_784_sections,
    defs := instr_784_defs,
    internalRefs := instr_784_internalRefs,
    externalRefs := instr_784_externalRefs,
    defRefs := instr_784_defRefs }
theorem instr_784_missing_sec : internalMissingSectionFaults instr_784 = [] := by decide +kernel
theorem instr_784_omitted_sec : internalOmittedSectionFaults instr_784 = [] := by decide +kernel
theorem instr_784_missing_sub : internalMissingSubFaults instr_784 = [] := by decide +kernel
theorem instr_784_omitted_sub : internalOmittedSubFaults instr_784 = [] := by decide +kernel
theorem instr_784_external : externalFaults statuteIndex statuteIndexTree instr_784 = [("body:2", "Rice Milling Control and Development Act, 1976"), ("body:8", "Industrial Development Bank of Pakistan Ordinance, 1961"), ("body:8", "Industrial Development Bank of Pakistan Ordinance, 1961"), ("body:8", "Industrial Development Bank of Pakistan Ordinance, 1961"), ("body:15", "Rice Milling Control and Development Act, 1976")] := by decide +kernel
theorem instr_784_defrefs : defRefFaults instr_784 = [] := by decide +kernel
theorem instr_784_dup_secs : duplicateSectionKeys instr_784 = [] := by decide +kernel
theorem instr_784_dup_subs : duplicateSubPaths instr_784 = [] := by decide +kernel
theorem instr_784_body_gaps : bodySectionGaps instr_784 = [] := by decide +kernel

-- ACT-XXXIV-2017: Right of Access to Information Act, 2017
def instr_785_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:appeal", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:applicant", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:designated official", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Information Commission", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:information", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:national security", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:principal officer", .inForce⟩, ⟨"viii/a", .inForce⟩, ⟨"viii/b", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:public body", .inForce⟩, ⟨"ix/a", .inForce⟩, ⟨"ix/b", .inForce⟩, ⟨"ix/c", .inForce⟩, ⟨"ix/d", .inForce⟩, ⟨"ix/e", .inForce⟩, ⟨"ix/f", .inForce⟩, ⟨"ix/g", .inForce⟩, ⟨"ix/h", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:record", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:request", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:right of access to information", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩, ⟨"2/b/iv", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/d/iii", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/e/i", .inForce⟩, ⟨"1/e/ii", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/g/i", .inForce⟩, ⟨"1/g/ii", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/i/i", .inForce⟩, ⟨"1/i/ii", .inForce⟩, ⟨"1/i/iii", .inForce⟩, ⟨"1/i/iv", .inForce⟩, ⟨"1/i/v", .inForce⟩, ⟨"1/i/vi", .inForce⟩, ⟨"1/i/i", .inForce⟩, ⟨"1/i/ii", .inForce⟩, ⟨"1/i/iii", .inForce⟩, ⟨"1/i/iv", .inForce⟩, ⟨"1/i/v", .inForce⟩, ⟨"1/i/vi", .inForce⟩, ⟨"1/k", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩]
def instr_785_defs : List String :=
  ["appeal", "applicant", "designated official", "Information Commission", "information", "national security", "prescribed", "principal officer", "public body", "record", "request", "right of access to information"]
def instr_785_internalRefs : List InternalRef :=
  [⟨"body:2", "17", "", 16, 4, "body"⟩, ⟨"body:2", "9", "", 8, 1, "body"⟩, ⟨"body:2", "6", "", 5, 5, "body"⟩, ⟨"body:6", "7", "", 6, 9, "body"⟩, ⟨"body:7", "6", "", 5, 5, "body"⟩, ⟨"body:8", "5", "", 4, 13, "body"⟩, ⟨"body:11", "11", "3", 10, 2, "body"⟩, ⟨"body:13", "10", "2", 9, 1, "body"⟩, ⟨"body:13", "7", "", 6, 9, "body"⟩, ⟨"body:13", "16", "", 15, 41, "body"⟩, ⟨"body:13", "13", "2/a", 12, 2, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:16", "16", "", 15, 41, "body"⟩, ⟨"body:17", "18", "", 17, 13, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:18", "18", "3", 17, 2, "body"⟩, ⟨"body:19", "5", "", 4, 13, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:20", "6", "", 5, 5, "body"⟩, ⟨"body:20", "20", "1/e", 19, 7, "body"⟩, ⟨"body:20", "20", "1/f", 19, 8, "body"⟩, ⟨"body:27", "26", "", 25, 0, "body"⟩]
def instr_785_externalRefs : List (String × String × Nat) :=
  [("body:24", "ORD-XLV-1977", 826), ("body:29", "Freedom of Information Ordinance, 2002", 962)]
def instr_785_defRefs : List (String × String × Nat) :=
  []
def instr_785 : Instr :=
  { code := "ACT-XXXIV-2017",
    title := "Right of Access to Information Act, 2017",
    year := 2017,
    sections := instr_785_sections,
    defs := instr_785_defs,
    internalRefs := instr_785_internalRefs,
    externalRefs := instr_785_externalRefs,
    defRefs := instr_785_defRefs }
theorem instr_785_missing_sec : internalMissingSectionFaults instr_785 = [] := by decide +kernel
theorem instr_785_omitted_sec : internalOmittedSectionFaults instr_785 = [] := by decide +kernel
theorem instr_785_missing_sub : internalMissingSubFaults instr_785 = [] := by decide +kernel
theorem instr_785_omitted_sub : internalOmittedSubFaults instr_785 = [] := by decide +kernel
theorem instr_785_external : externalFaults statuteIndex statuteIndexTree instr_785 = [("body:29", "Freedom of Information Ordinance, 2002")] := by decide +kernel
theorem instr_785_defrefs : defRefFaults instr_785 = [] := by decide +kernel
theorem instr_785_dup_secs : duplicateSectionKeys instr_785 = [] := by decide +kernel
theorem instr_785_dup_subs : duplicateSubPaths instr_785 = [("body:16", "1/i/i"), ("body:16", "1/i/ii"), ("body:16", "1/i/iii"), ("body:16", "1/i/iv"), ("body:16", "1/i/v"), ("body:16", "1/i/vi")] := by decide +kernel
theorem instr_785_body_gaps : bodySectionGaps instr_785 = [] := by decide +kernel

-- ACT-XXIV-2012: Right to Free and Compulsory Education Act, 2012
def instr_786_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Appropriate Government", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:capitation fee", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:child", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:disadvantaged child", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:education", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Education Advisory Council", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:free education", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:notification", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:parent", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:School", .inForce⟩, ⟨"k/i", .inForce⟩, ⟨"k/ii", .inForce⟩, ⟨"k/iii", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:screening procedure", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:special education", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/k", .inForce⟩, ⟨"3/l", .inForce⟩, ⟨"3/m", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩]⟩]
def instr_786_defs : List String :=
  ["Appropriate Government", "capitation fee", "child", "disadvantaged child", "education", "Education Advisory Council", "free education", "notification", "parent", "prescribed", "School", "screening procedure", "special education"]
def instr_786_internalRefs : List InternalRef :=
  [⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:10", "2", "k/i", 1, 24, "body"⟩, ⟨"body:10", "2", "k/ii", 1, 25, "body"⟩, ⟨"body:10", "2", "k/iii", 1, 26, "body"⟩, ⟨"body:10", "10", "b", 9, 1, "body"⟩, ⟨"body:10", "10", "a", 9, 0, "body"⟩, ⟨"body:10", "10", "b", 9, 1, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:16", "2", "k/iii", 1, 26, "body"⟩, ⟨"body:16", "16", "4", 15, 10, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:20", "20", "2", 19, 3, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩]
def instr_786_externalRefs : List (String × String × Nat) :=
  [("body:28", "Islamabad Capital Territory Compulsory Primary Education Ordinance, 2002", 962)]
def instr_786_defRefs : List (String × String × Nat) :=
  []
def instr_786 : Instr :=
  { code := "ACT-XXIV-2012",
    title := "Right to Free and Compulsory Education Act, 2012",
    year := 2012,
    sections := instr_786_sections,
    defs := instr_786_defs,
    internalRefs := instr_786_internalRefs,
    externalRefs := instr_786_externalRefs,
    defRefs := instr_786_defRefs }
theorem instr_786_missing_sec : internalMissingSectionFaults instr_786 = [] := by decide +kernel
theorem instr_786_omitted_sec : internalOmittedSectionFaults instr_786 = [] := by decide +kernel
theorem instr_786_missing_sub : internalMissingSubFaults instr_786 = [] := by decide +kernel
theorem instr_786_omitted_sub : internalOmittedSubFaults instr_786 = [] := by decide +kernel
theorem instr_786_external : externalFaults statuteIndex statuteIndexTree instr_786 = [("body:28", "Islamabad Capital Territory Compulsory Primary Education Ordinance, 2002")] := by decide +kernel
theorem instr_786_defrefs : defRefFaults instr_786 = [] := by decide +kernel
theorem instr_786_dup_secs : duplicateSectionKeys instr_786 = [] := by decide +kernel
theorem instr_786_dup_subs : duplicateSubPaths instr_786 = [] := by decide +kernel
theorem instr_786_body_gaps : bodySectionGaps instr_786 = [] := by decide +kernel

-- ORD-III-1947: Riot and Civil Commotion Risks Insurance Ordinance, 1947
def instr_787_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:factory", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:factory buildings", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:the Fund", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:Riot and Civil Commotion Risks", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩]⟩,
   ⟨"body", "5", .repealed, []⟩,
   ⟨"body", "6", .repealed, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .repealed, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .repealed, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩]
def instr_787_defs : List String :=
  ["factory", "factory buildings", "the Fund", "Riot and Civil Commotion Risks", "prescribed"]
def instr_787_internalRefs : List InternalRef :=
  [⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:11", "15", "", 14, 0, "body"⟩, ⟨"body:13", "3", "2", 2, 1, "body"⟩, ⟨"body:13", "7", "", 6, 0, "body"⟩, ⟨"body:15", "8", "2", 7, 0, "body"⟩, ⟨"body:17", "6", "2", 5, 0, "body"⟩, ⟨"body:17", "7", "", 6, 0, "body"⟩, ⟨"body:17", "9", "", 8, 2, "body"⟩, ⟨"body:17", "11", "4", 10, 3, "body"⟩]
def instr_787_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXV-1934", 550), ("body:11", "ACT-V-1898", 164)]
def instr_787_defRefs : List (String × String × Nat) :=
  []
def instr_787 : Instr :=
  { code := "ORD-III-1947",
    title := "Riot and Civil Commotion Risks Insurance Ordinance, 1947",
    year := 1947,
    sections := instr_787_sections,
    defs := instr_787_defs,
    internalRefs := instr_787_internalRefs,
    externalRefs := instr_787_externalRefs,
    defRefs := instr_787_defRefs }
theorem instr_787_missing_sec : internalMissingSectionFaults instr_787 = [] := by decide +kernel
theorem instr_787_omitted_sec : internalOmittedSectionFaults instr_787 = [("body:15", "8"), ("body:17", "6")] := by decide +kernel
theorem instr_787_missing_sub : internalMissingSubFaults instr_787 = [] := by decide +kernel
theorem instr_787_omitted_sub : internalOmittedSubFaults instr_787 = [] := by decide +kernel
theorem instr_787_external : externalFaults statuteIndex statuteIndexTree instr_787 = [] := by decide +kernel
theorem instr_787_defrefs : defRefFaults instr_787 = [] := by decide +kernel
theorem instr_787_dup_secs : duplicateSectionKeys instr_787 = [] := by decide +kernel
theorem instr_787_dup_subs : duplicateSubPaths instr_787 = [] := by decide +kernel
theorem instr_787_body_gaps : bodySectionGaps instr_787 = [] := by decide +kernel

-- ORD-LXXVI-2002: Riphah International University Ordinance, 2002
def instr_788_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Head", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Patron", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:teacher", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:teaching department", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Trust", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Vice Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"3/vi", .inForce⟩, ⟨"3/vii", .inForce⟩, ⟨"3/viii", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_788_sections_1 : List Section :=
  [⟨"sch1", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"sch1", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch1", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩]
def instr_788_sections : List Section :=
  instr_788_sections_0 ++ (instr_788_sections_1)
def instr_788_defs : List String :=
  ["Academic Council", "Authority", "Board", "Chairman", "Chancellor", "Dean", "Faculty", "Head", "Patron", "Prescribed", "Registrar", "Rules", "teacher", "teaching department", "Trust", "University", "Vice Chancellor"]
def instr_788_internalRefs : List InternalRef :=
  [⟨"body:2", "7", "", 6, 6, "body"⟩, ⟨"body:26", "23", "", 22, 10, "body"⟩]
def instr_788_externalRefs : List (String × String × Nat) :=
  []
def instr_788_defRefs : List (String × String × Nat) :=
  []
def instr_788 : Instr :=
  { code := "ORD-LXXVI-2002",
    title := "Riphah International University Ordinance, 2002",
    year := 2002,
    sections := instr_788_sections,
    defs := instr_788_defs,
    internalRefs := instr_788_internalRefs,
    externalRefs := instr_788_externalRefs,
    defRefs := instr_788_defRefs }
theorem instr_788_missing_sec : internalMissingSectionFaults instr_788 = [] := by decide +kernel
theorem instr_788_omitted_sec : internalOmittedSectionFaults instr_788 = [] := by decide +kernel
theorem instr_788_missing_sub : internalMissingSubFaults instr_788 = [] := by decide +kernel
theorem instr_788_omitted_sub : internalOmittedSubFaults instr_788 = [] := by decide +kernel
theorem instr_788_external : externalFaults statuteIndex statuteIndexTree instr_788 = [] := by decide +kernel
theorem instr_788_defrefs : defRefFaults instr_788 = [] := by decide +kernel
theorem instr_788_dup_secs : duplicateSectionKeys instr_788 = [] := by decide +kernel
def instr_788_dup_subs_expected_0 : List (String × String) := []
theorem instr_788_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_788_sections_0, [], [], [], []⟩ = instr_788_dup_subs_expected_0 := by decide +kernel
def instr_788_dup_subs_expected_1 : List (String × String) := []
theorem instr_788_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_788_sections_1, [], [], [], []⟩ = instr_788_dup_subs_expected_1 := by decide +kernel
theorem instr_788_dup_subs : duplicateSubPaths instr_788 = instr_788_dup_subs_expected_0 ++ (instr_788_dup_subs_expected_1) := ((splitDupSub instr_788_sections_0 (instr_788_sections_1)).trans (appEq instr_788_dup_subs_0 instr_788_dup_subs_1))
theorem instr_788_body_gaps : bodySectionGaps instr_788 = [] := by decide +kernel

-- ORD-XXVIII-1961: Road Transport Workers Ordinance, 1961
def instr_789_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:day", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:employer", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:hours of work", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:public place", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:road transport service", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:vehicle", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:week", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:worker", .inForce⟩, ⟨"11", .inForce⟩, ⟨"def:year", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6B", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩]
def instr_789_defs : List String :=
  ["day", "employer", "Government", "hours of work", "prescribed", "public place", "road transport service", "vehicle", "week", "worker", "year"]
def instr_789_internalRefs : List InternalRef :=
  [⟨"body:4", "10", "", 12, 0, "body"⟩, ⟨"body:4", "10", "", 12, 0, "body"⟩, ⟨"body:4", "4", "1", 4, 0, "body"⟩, ⟨"body:4", "4", "2", 4, 5, "body"⟩, ⟨"body:4", "4", "2", 4, 5, "body"⟩, ⟨"body:4", "4", "1", 4, 0, "body"⟩, ⟨"body:4", "4", "5", 4, 12, "body"⟩, ⟨"body:6", "6", "1", 6, 0, "body"⟩, ⟨"body:11", "8", "", 10, 2, "body"⟩, ⟨"body:11", "8", "", 10, 2, "body"⟩]
def instr_789_externalRefs : List (String × String × Nat) :=
  [("body:3A", "Road Transport Workers (Amendment) Act, 1975", 962), ("body:6A", "Road Transport Workers (Amendment) Act, 1975", 962), ("body:7", "ORD-VI-1968", 755), ("body:7", "Road Transport Worwers (Amendment) Act, 1975", 962)]
def instr_789_defRefs : List (String × String × Nat) :=
  []
def instr_789 : Instr :=
  { code := "ORD-XXVIII-1961",
    title := "Road Transport Workers Ordinance, 1961",
    year := 1961,
    sections := instr_789_sections,
    defs := instr_789_defs,
    internalRefs := instr_789_internalRefs,
    externalRefs := instr_789_externalRefs,
    defRefs := instr_789_defRefs }
theorem instr_789_missing_sec : internalMissingSectionFaults instr_789 = [] := by decide +kernel
theorem instr_789_omitted_sec : internalOmittedSectionFaults instr_789 = [] := by decide +kernel
theorem instr_789_missing_sub : internalMissingSubFaults instr_789 = [] := by decide +kernel
theorem instr_789_omitted_sub : internalOmittedSubFaults instr_789 = [] := by decide +kernel
theorem instr_789_external : externalFaults statuteIndex statuteIndexTree instr_789 = [("body:3A", "Road Transport Workers (Amendment) Act, 1975"), ("body:6A", "Road Transport Workers (Amendment) Act, 1975"), ("body:7", "Road Transport Worwers (Amendment) Act, 1975")] := by decide +kernel
theorem instr_789_defrefs : defRefFaults instr_789 = [] := by decide +kernel
theorem instr_789_dup_secs : duplicateSectionKeys instr_789 = [] := by decide +kernel
theorem instr_789_dup_subs : duplicateSubPaths instr_789 = [("body:11", "a"), ("body:11", "b")] := by decide +kernel
theorem instr_789_body_gaps : bodySectionGaps instr_789 = [] := by decide +kernel

-- ACT-XXIV-1950-2: Royal Pakistan Navy (Extension of Service) Act, 1950
def instr_790_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_790_defs : List String :=
  []
def instr_790_internalRefs : List InternalRef :=
  []
def instr_790_externalRefs : List (String × String × Nat) :=
  []
def instr_790_defRefs : List (String × String × Nat) :=
  []
def instr_790 : Instr :=
  { code := "ACT-XXIV-1950-2",
    title := "Royal Pakistan Navy (Extension of Service) Act, 1950",
    year := 1950,
    sections := instr_790_sections,
    defs := instr_790_defs,
    internalRefs := instr_790_internalRefs,
    externalRefs := instr_790_externalRefs,
    defRefs := instr_790_defRefs }
theorem instr_790_missing_sec : internalMissingSectionFaults instr_790 = [] := by decide +kernel
theorem instr_790_omitted_sec : internalOmittedSectionFaults instr_790 = [] := by decide +kernel
theorem instr_790_missing_sub : internalMissingSubFaults instr_790 = [] := by decide +kernel
theorem instr_790_omitted_sub : internalOmittedSubFaults instr_790 = [] := by decide +kernel
theorem instr_790_external : externalFaults statuteIndex statuteIndexTree instr_790 = [] := by decide +kernel
theorem instr_790_defrefs : defRefFaults instr_790 = [] := by decide +kernel
theorem instr_790_dup_secs : duplicateSectionKeys instr_790 = [] := by decide +kernel
theorem instr_790_dup_subs : duplicateSubPaths instr_790 = [] := by decide +kernel
theorem instr_790_body_gaps : bodySectionGaps instr_790 = [] := by decide +kernel

-- PK-1972-RULERS-OF-ACCEDING-STATES-ABOLITION-OF-PRIVY-PURSES-AND-PRIVILEGES-ORDER-1972: Rulers of Acceding States (Abolition of Privy Purses and Privileges) Order, 1972
def instr_791_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"def:Acceding State", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Privy purse", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Ruler", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩]
def instr_791_defs : List String :=
  ["Acceding State", "Privy purse", "Ruler"]
def instr_791_internalRefs : List InternalRef :=
  [⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "2", 4, 3, "body"⟩]
def instr_791_externalRefs : List (String × String × Nat) :=
  [("body:3", "Rulers (Recognition of Successors) Order, 1960", 962)]
def instr_791_defRefs : List (String × String × Nat) :=
  []
def instr_791 : Instr :=
  { code := "PK-1972-RULERS-OF-ACCEDING-STATES-ABOLITION-OF-PRIVY-PURSES-AND-PRIVILEGES-ORDER-1972",
    title := "Rulers of Acceding States (Abolition of Privy Purses and Privileges) Order, 1972",
    year := 1972,
    sections := instr_791_sections,
    defs := instr_791_defs,
    internalRefs := instr_791_internalRefs,
    externalRefs := instr_791_externalRefs,
    defRefs := instr_791_defRefs }
theorem instr_791_missing_sec : internalMissingSectionFaults instr_791 = [] := by decide +kernel
theorem instr_791_omitted_sec : internalOmittedSectionFaults instr_791 = [] := by decide +kernel
theorem instr_791_missing_sub : internalMissingSubFaults instr_791 = [] := by decide +kernel
theorem instr_791_omitted_sub : internalOmittedSubFaults instr_791 = [] := by decide +kernel
theorem instr_791_external : externalFaults statuteIndex statuteIndexTree instr_791 = [("body:3", "Rulers (Recognition of Successors) Order, 1960")] := by decide +kernel
theorem instr_791_defrefs : defRefFaults instr_791 = [] := by decide +kernel
theorem instr_791_dup_secs : duplicateSectionKeys instr_791 = [] := by decide +kernel
theorem instr_791_dup_subs : duplicateSubPaths instr_791 = [] := by decide +kernel
theorem instr_791_body_gaps : bodySectionGaps instr_791 = [] := by decide +kernel

-- ACT-XXIV-1937: Rules and Regulations Continuance Act, 1937
def instr_792_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, []⟩]
def instr_792_defs : List String :=
  []
def instr_792_internalRefs : List InternalRef :=
  []
def instr_792_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IX-1910", 107), ("body:2", "Boilers Act, 1923", 962), ("body:2", "Governor General in Council by the Indian Electricity (Amendment) Act, 1937", 962), ("body:2", "Indian Boilers (Amendment) Act, 1937", 962)]
def instr_792_defRefs : List (String × String × Nat) :=
  []
def instr_792 : Instr :=
  { code := "ACT-XXIV-1937",
    title := "Rules and Regulations Continuance Act, 1937",
    year := 1937,
    sections := instr_792_sections,
    defs := instr_792_defs,
    internalRefs := instr_792_internalRefs,
    externalRefs := instr_792_externalRefs,
    defRefs := instr_792_defRefs }
theorem instr_792_missing_sec : internalMissingSectionFaults instr_792 = [] := by decide +kernel
theorem instr_792_omitted_sec : internalOmittedSectionFaults instr_792 = [] := by decide +kernel
theorem instr_792_missing_sub : internalMissingSubFaults instr_792 = [] := by decide +kernel
theorem instr_792_omitted_sub : internalOmittedSubFaults instr_792 = [] := by decide +kernel
theorem instr_792_external : externalFaults statuteIndex statuteIndexTree instr_792 = [("body:2", "Boilers Act, 1923"), ("body:2", "Governor General in Council by the Indian Electricity (Amendment) Act, 1937"), ("body:2", "Indian Boilers (Amendment) Act, 1937")] := by decide +kernel
theorem instr_792_defrefs : defRefFaults instr_792 = [] := by decide +kernel
theorem instr_792_dup_secs : duplicateSectionKeys instr_792 = [] := by decide +kernel
theorem instr_792_dup_subs : duplicateSubPaths instr_792 = [] := by decide +kernel
theorem instr_792_body_gaps : bodySectionGaps instr_792 = [] := by decide +kernel

end PkLaw.Gen
