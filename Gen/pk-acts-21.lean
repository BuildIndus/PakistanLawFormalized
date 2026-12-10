-- shard-weight: 19325 heavy=false
-- Generated shard pk-acts-21 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ORD-VII-1980, ACT-I-2023, ACT-XXII-2023, ORD-XXXVI-2000, ACT-II-2008, ACT-XXXVIII-2026, ORD-III-2026, ACT-XV-2016, ACT-XXXVI-1953, ACT-XXV-2025, ORD-XL-2001, ORD-XXII-1980, ACT-XVIII-2023, ACT-IV-2023, ACT-XXXIII-2020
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

-- ORD-VII-1980: Pakistan Institute of International Affairs (Administration) Ordinance, 1980
def instr_623_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Administrator", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Managing Committee", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩]
def instr_623_defs : List String :=
  ["Administrator", "Institute", "Managing Committee"]
def instr_623_internalRefs : List InternalRef :=
  [⟨"body:2", "5", "", 4, 6, "body"⟩, ⟨"body:2", "5", "", 4, 6, "body"⟩]
def instr_623_externalRefs : List (String × String × Nat) :=
  []
def instr_623_defRefs : List (String × String × Nat) :=
  []
def instr_623 : Instr :=
  { code := "ORD-VII-1980",
    title := "Pakistan Institute of International Affairs (Administration) Ordinance, 1980",
    year := 1980,
    sections := instr_623_sections,
    defs := instr_623_defs,
    internalRefs := instr_623_internalRefs,
    externalRefs := instr_623_externalRefs,
    defRefs := instr_623_defRefs }
theorem instr_623_missing_sec : internalMissingSectionFaults instr_623 = [] := by decide +kernel
theorem instr_623_omitted_sec : internalOmittedSectionFaults instr_623 = [] := by decide +kernel
theorem instr_623_missing_sub : internalMissingSubFaults instr_623 = [] := by decide +kernel
theorem instr_623_omitted_sub : internalOmittedSubFaults instr_623 = [] := by decide +kernel
theorem instr_623_external : externalFaults statuteIndex statuteIndexTree instr_623 = [] := by decide +kernel
theorem instr_623_defrefs : defRefFaults instr_623 = [] := by decide +kernel
theorem instr_623_dup_secs : duplicateSectionKeys instr_623 = [] := by decide +kernel
theorem instr_623_dup_subs : duplicateSubPaths instr_623 = [] := by decide +kernel
theorem instr_623_body_gaps : bodySectionGaps instr_623 = [] := by decide +kernel

-- ACT-I-2023: Pakistan Institute of Medical Sciences (PIMS) Act, 2023
def instr_624_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Division concerned", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:hospital", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:super specialty", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩]
def instr_624_defs : List String :=
  ["Division concerned", "Government", "hospital", "prescribed", "super specialty"]
def instr_624_internalRefs : List InternalRef :=
  []
def instr_624_externalRefs : List (String × String × Nat) :=
  [("body:1", "Federal Medical Teaching Institutes Act, 2021", 962), ("body:2", "ACT-LXXI-1973", 151), ("body:5", "Shaheed Zulfiqar Ali Bhutto Medical University Islamabad (Amendment) Act, 2018", 962), ("body:5", "Shaheed Zulfiqar Ali Bhutto Medical University Islamabad (Amendment) Act, 2018", 962), ("body:5", "Shaheed Zulfiqar Ali Bhutto Medical University Islamabad (Amendment) Act, 2018", 962), ("body:6", "Federal Medical Teaching Institutes Act, 2021", 962), ("body:6", "Shaheed Zulfiqar Ali Bhutto Medical University Islamabad (Amendment) Act, 2018", 962), ("body:6", "Pakistan Institute of Medical Sciences Shaheed Zulfiqar Ali Bhutto Medical University Islamabad (Amendment) Act, 2018", 962), ("body:6", "Shaheed Zulfiqar Ali Bhutto Medical University Islamabad (Amendment) Act, 2018", 962)]
def instr_624_defRefs : List (String × String × Nat) :=
  []
def instr_624 : Instr :=
  { code := "ACT-I-2023",
    title := "Pakistan Institute of Medical Sciences (PIMS) Act, 2023",
    year := 2023,
    sections := instr_624_sections,
    defs := instr_624_defs,
    internalRefs := instr_624_internalRefs,
    externalRefs := instr_624_externalRefs,
    defRefs := instr_624_defRefs }
theorem instr_624_missing_sec : internalMissingSectionFaults instr_624 = [] := by decide +kernel
theorem instr_624_omitted_sec : internalOmittedSectionFaults instr_624 = [] := by decide +kernel
theorem instr_624_missing_sub : internalMissingSubFaults instr_624 = [] := by decide +kernel
theorem instr_624_omitted_sub : internalOmittedSubFaults instr_624 = [] := by decide +kernel
theorem instr_624_external : externalFaults statuteIndex statuteIndexTree instr_624 = [("body:1", "Federal Medical Teaching Institutes Act, 2021"), ("body:5", "Shaheed Zulfiqar Ali Bhutto Medical University Islamabad (Amendment) Act, 2018"), ("body:5", "Shaheed Zulfiqar Ali Bhutto Medical University Islamabad (Amendment) Act, 2018"), ("body:5", "Shaheed Zulfiqar Ali Bhutto Medical University Islamabad (Amendment) Act, 2018"), ("body:6", "Federal Medical Teaching Institutes Act, 2021"), ("body:6", "Shaheed Zulfiqar Ali Bhutto Medical University Islamabad (Amendment) Act, 2018"), ("body:6", "Pakistan Institute of Medical Sciences Shaheed Zulfiqar Ali Bhutto Medical University Islamabad (Amendment) Act, 2018"), ("body:6", "Shaheed Zulfiqar Ali Bhutto Medical University Islamabad (Amendment) Act, 2018")] := by decide +kernel
theorem instr_624_defrefs : defRefFaults instr_624 = [] := by decide +kernel
theorem instr_624_dup_secs : duplicateSectionKeys instr_624 = [] := by decide +kernel
theorem instr_624_dup_subs : duplicateSubPaths instr_624 = [] := by decide +kernel
theorem instr_624_body_gaps : bodySectionGaps instr_624 = [] := by decide +kernel

-- ACT-XXII-2023: Pakistan Institute of Research and Registration of Quality Assurance Act, 2023
def instr_625_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:College", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Company", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Institute Teacher", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Officer", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Patron", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Professor Emeritus", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Representation Committees", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"y", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"z", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"za", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"zb", .inForce⟩, ⟨"def:Teacher", .inForce⟩, ⟨"zc", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩, ⟨"u", .inForce⟩, ⟨"v", .inForce⟩, ⟨"w", .inForce⟩, ⟨"x", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"1/b/viii", .inForce⟩, ⟨"1/b/ix", .inForce⟩]⟩]
def instr_625_sections_1 : List Section :=
  [⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/n/i", .inForce⟩, ⟨"2/n/ii", .inForce⟩, ⟨"2/n/iii", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩, ⟨"4/iv", .inForce⟩, ⟨"4/v", .inForce⟩, ⟨"4/vi", .inForce⟩, ⟨"4/vii", .inForce⟩, ⟨"4/viii", .inForce⟩, ⟨"4/ix", .inForce⟩, ⟨"4/x", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"3/vi", .inForce⟩, ⟨"3/vii", .inForce⟩, ⟨"3/viii", .inForce⟩, ⟨"3/viii/a", .inForce⟩, ⟨"3/viii/b", .inForce⟩, ⟨"3/viii/c", .inForce⟩, ⟨"3/viii/d", .inForce⟩, ⟨"3/viii/e", .inForce⟩, ⟨"3/viii/f", .inForce⟩, ⟨"3/viii/g", .inForce⟩, ⟨"3/viii/h", .inForce⟩, ⟨"3/viii/i", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"3/vi", .inForce⟩, ⟨"3/vii", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩]
def instr_625_sections_2 : List Section :=
  [⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, []⟩]
def instr_625_sections : List Section :=
  instr_625_sections_0 ++ (instr_625_sections_1 ++ (instr_625_sections_2))
def instr_625_defs : List String :=
  ["Academic Council", "Authority", "Board", "Chancellor", "College", "Commission", "Company", "Dean", "Department", "Director", "Institute Teacher", "Faculty", "Government", "Institute", "Officer", "Patron", "Prescribed", "Principal", "Professor Emeritus", "Registrar", "Representation Committees", "Review Panel", "Schedule", "Search Committee", "Rules", "Syndicate", "Teacher", "Vice-Chancellor"]
def instr_625_internalRefs : List InternalRef :=
  [⟨"body:2", "18", "", 17, 15, "body"⟩, ⟨"body:2", "28", "", 27, 14, "body"⟩, ⟨"body:19", "28", "", 27, 14, "body"⟩, ⟨"body:19", "19", "1/e", 18, 5, "body"⟩, ⟨"body:19", "19", "1/f", 18, 6, "body"⟩, ⟨"body:19", "19", "1/g", 18, 7, "body"⟩, ⟨"body:19", "19", "1/e", 18, 5, "body"⟩, ⟨"body:19", "19", "1/f", 18, 6, "body"⟩, ⟨"body:20", "27", "", 26, 14, "body"⟩, ⟨"body:20", "28", "", 27, 14, "body"⟩, ⟨"body:21", "28", "", 27, 14, "body"⟩, ⟨"body:21", "21", "1/c", 20, 3, "body"⟩, ⟨"body:28", "21", "", 20, 13, "body"⟩, ⟨"body:28", "26", "", 25, 15, "body"⟩, ⟨"body:31", "6", "1", 5, 0, "body"⟩, ⟨"body:31", "31", "1/g", 30, 7, "body"⟩, ⟨"body:31", "31", "1/i", 30, 9, "body"⟩, ⟨"body:44", "19", "4", 18, 14, "body"⟩]
def instr_625_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:3", "ORD-LIII-2002", 717), ("body:22", "ACT-II-1882", 23), ("body:39", "ACT-XIX-1925", 359)]
def instr_625_defRefs : List (String × String × Nat) :=
  []
def instr_625 : Instr :=
  { code := "ACT-XXII-2023",
    title := "Pakistan Institute of Research and Registration of Quality Assurance Act, 2023",
    year := 2023,
    sections := instr_625_sections,
    defs := instr_625_defs,
    internalRefs := instr_625_internalRefs,
    externalRefs := instr_625_externalRefs,
    defRefs := instr_625_defRefs }
theorem instr_625_missing_sec : internalMissingSectionFaults instr_625 = [] := by decide +kernel
theorem instr_625_omitted_sec : internalOmittedSectionFaults instr_625 = [] := by decide +kernel
theorem instr_625_missing_sub : internalMissingSubFaults instr_625 = [] := by decide +kernel
theorem instr_625_omitted_sub : internalOmittedSubFaults instr_625 = [] := by decide +kernel
theorem instr_625_external : externalFaults statuteIndex statuteIndexTree instr_625 = [] := by decide +kernel
theorem instr_625_defrefs : defRefFaults instr_625 = [] := by decide +kernel
theorem instr_625_dup_secs : duplicateSectionKeys instr_625 = [] := by decide +kernel
def instr_625_dup_subs_expected_0 : List (String × String) := []
theorem instr_625_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_625_sections_0, [], [], [], []⟩ = instr_625_dup_subs_expected_0 := by decide +kernel
def instr_625_dup_subs_expected_1 : List (String × String) := [("body:30", "1/l")]
theorem instr_625_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_625_sections_1, [], [], [], []⟩ = instr_625_dup_subs_expected_1 := by decide +kernel
def instr_625_dup_subs_expected_2 : List (String × String) := []
theorem instr_625_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_625_sections_2, [], [], [], []⟩ = instr_625_dup_subs_expected_2 := by decide +kernel
theorem instr_625_dup_subs : duplicateSubPaths instr_625 = instr_625_dup_subs_expected_0 ++ (instr_625_dup_subs_expected_1 ++ (instr_625_dup_subs_expected_2)) := ((splitDupSub instr_625_sections_0 (instr_625_sections_1 ++ (instr_625_sections_2))).trans (appEq instr_625_dup_subs_0 ((splitDupSub instr_625_sections_1 (instr_625_sections_2)).trans (appEq instr_625_dup_subs_1 instr_625_dup_subs_2))))
theorem instr_625_body_gaps : bodySectionGaps instr_625 = [] := by decide +kernel

-- ORD-XXXVI-2000: Pakistan Insurance Corporation (Re-Organization) Ordinance, 2000
def instr_626_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Company", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Corporation", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:effective date", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:shareholder", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/expl", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩]
def instr_626_defs : List String :=
  ["Company", "Corporation", "effective date", "shareholder"]
def instr_626_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 20, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "2", 3, 2, "body"⟩]
def instr_626_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Pakistan Insurance Corporation Act, 1952", 962), ("body:3", "Pakistan Insurance Corporation Act, 1952", 962), ("body:3", "Insurance Ordinance, 2000", 962), ("body:3", "Companies Ordinance, 1984", 962), ("body:7", "Pakistan Insurance Corporation Act, 1952", 962)]
def instr_626_defRefs : List (String × String × Nat) :=
  []
def instr_626 : Instr :=
  { code := "ORD-XXXVI-2000",
    title := "Pakistan Insurance Corporation (Re-Organization) Ordinance, 2000",
    year := 2000,
    sections := instr_626_sections,
    defs := instr_626_defs,
    internalRefs := instr_626_internalRefs,
    externalRefs := instr_626_externalRefs,
    defRefs := instr_626_defRefs }
theorem instr_626_missing_sec : internalMissingSectionFaults instr_626 = [] := by decide +kernel
theorem instr_626_omitted_sec : internalOmittedSectionFaults instr_626 = [] := by decide +kernel
theorem instr_626_missing_sub : internalMissingSubFaults instr_626 = [] := by decide +kernel
theorem instr_626_omitted_sub : internalOmittedSubFaults instr_626 = [] := by decide +kernel
theorem instr_626_external : externalFaults statuteIndex statuteIndexTree instr_626 = [("body:2", "Companies Ordinance, 1984"), ("body:2", "Pakistan Insurance Corporation Act, 1952"), ("body:3", "Pakistan Insurance Corporation Act, 1952"), ("body:3", "Insurance Ordinance, 2000"), ("body:3", "Companies Ordinance, 1984"), ("body:7", "Pakistan Insurance Corporation Act, 1952")] := by decide +kernel
theorem instr_626_defrefs : defRefFaults instr_626 = [] := by decide +kernel
theorem instr_626_dup_secs : duplicateSectionKeys instr_626 = [] := by decide +kernel
theorem instr_626_dup_subs : duplicateSubPaths instr_626 = [] := by decide +kernel
theorem instr_626_body_gaps : bodySectionGaps instr_626 = [] := by decide +kernel

-- ACT-II-2008: Pakistan International Airline Corporation (Suspension of Trade Unions and Existing Agreements) Order (Repeal) Act, 2008
def instr_627_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_627_defs : List String :=
  []
def instr_627_internalRefs : List InternalRef :=
  []
def instr_627_externalRefs : List (String × String × Nat) :=
  [("body:2", "Pakistan International Airline Corporation (Suspension of Trade Unions and Existing Agreements) Order 2001", 962), ("body:2", "ACT-X-1897", 260), ("body:2", "ACT-X-1897", 260)]
def instr_627_defRefs : List (String × String × Nat) :=
  []
def instr_627 : Instr :=
  { code := "ACT-II-2008",
    title := "Pakistan International Airline Corporation (Suspension of Trade Unions and Existing Agreements) Order (Repeal) Act, 2008",
    year := 2008,
    sections := instr_627_sections,
    defs := instr_627_defs,
    internalRefs := instr_627_internalRefs,
    externalRefs := instr_627_externalRefs,
    defRefs := instr_627_defRefs }
theorem instr_627_missing_sec : internalMissingSectionFaults instr_627 = [] := by decide +kernel
theorem instr_627_omitted_sec : internalOmittedSectionFaults instr_627 = [] := by decide +kernel
theorem instr_627_missing_sub : internalMissingSubFaults instr_627 = [] := by decide +kernel
theorem instr_627_omitted_sub : internalOmittedSubFaults instr_627 = [] := by decide +kernel
theorem instr_627_external : externalFaults statuteIndex statuteIndexTree instr_627 = [("body:2", "Pakistan International Airline Corporation (Suspension of Trade Unions and Existing Agreements) Order 2001")] := by decide +kernel
theorem instr_627_defrefs : defRefFaults instr_627 = [] := by decide +kernel
theorem instr_627_dup_secs : duplicateSectionKeys instr_627 = [] := by decide +kernel
theorem instr_627_dup_subs : duplicateSubPaths instr_627 = [] := by decide +kernel
theorem instr_627_body_gaps : bodySectionGaps instr_627 = [] := by decide +kernel

-- ACT-XXXVIII-2026: Pakistan International Airlines Corporation (Conversion) (Repeal) Act, 2026
def instr_628_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_628_defs : List String :=
  []
def instr_628_internalRefs : List InternalRef :=
  []
def instr_628_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XV-2016", 424), ("body:2", "ACT-XV-2016", 424), ("body:2", "ACT-X-1897", 260)]
def instr_628_defRefs : List (String × String × Nat) :=
  []
def instr_628 : Instr :=
  { code := "ACT-XXXVIII-2026",
    title := "Pakistan International Airlines Corporation (Conversion) (Repeal) Act, 2026",
    year := 2026,
    sections := instr_628_sections,
    defs := instr_628_defs,
    internalRefs := instr_628_internalRefs,
    externalRefs := instr_628_externalRefs,
    defRefs := instr_628_defRefs }
theorem instr_628_missing_sec : internalMissingSectionFaults instr_628 = [] := by decide +kernel
theorem instr_628_omitted_sec : internalOmittedSectionFaults instr_628 = [] := by decide +kernel
theorem instr_628_missing_sub : internalMissingSubFaults instr_628 = [] := by decide +kernel
theorem instr_628_omitted_sub : internalOmittedSubFaults instr_628 = [] := by decide +kernel
theorem instr_628_external : externalFaults statuteIndex statuteIndexTree instr_628 = [] := by decide +kernel
theorem instr_628_defrefs : defRefFaults instr_628 = [] := by decide +kernel
theorem instr_628_dup_secs : duplicateSectionKeys instr_628 = [] := by decide +kernel
theorem instr_628_dup_subs : duplicateSubPaths instr_628 = [] := by decide +kernel
theorem instr_628_body_gaps : bodySectionGaps instr_628 = [] := by decide +kernel

-- ORD-III-2026: Pakistan International Airlines Corporation (Conversion) (Repeal) Ordinance, 2026
def instr_629_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_629_defs : List String :=
  []
def instr_629_internalRefs : List InternalRef :=
  []
def instr_629_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XV-2016", 424), ("body:2", "ACT-XV-2016", 424), ("body:2", "ACT-X-1897", 260)]
def instr_629_defRefs : List (String × String × Nat) :=
  []
def instr_629 : Instr :=
  { code := "ORD-III-2026",
    title := "Pakistan International Airlines Corporation (Conversion) (Repeal) Ordinance, 2026",
    year := 2026,
    sections := instr_629_sections,
    defs := instr_629_defs,
    internalRefs := instr_629_internalRefs,
    externalRefs := instr_629_externalRefs,
    defRefs := instr_629_defRefs }
theorem instr_629_missing_sec : internalMissingSectionFaults instr_629 = [] := by decide +kernel
theorem instr_629_omitted_sec : internalOmittedSectionFaults instr_629 = [] := by decide +kernel
theorem instr_629_missing_sub : internalMissingSubFaults instr_629 = [] := by decide +kernel
theorem instr_629_omitted_sub : internalOmittedSubFaults instr_629 = [] := by decide +kernel
theorem instr_629_external : externalFaults statuteIndex statuteIndexTree instr_629 = [] := by decide +kernel
theorem instr_629_defrefs : defRefFaults instr_629 = [] := by decide +kernel
theorem instr_629_dup_secs : duplicateSectionKeys instr_629 = [] := by decide +kernel
theorem instr_629_dup_subs : duplicateSubPaths instr_629 = [] := by decide +kernel
theorem instr_629_body_gaps : bodySectionGaps instr_629 = [] := by decide +kernel

-- ACT-XV-2016: Pakistan International Airlines Corporation - PIA (Conversion) Act, 2016
def instr_630_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:arrangement", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:assets", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Company", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Companies Ordinance", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Company request", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:commencing date", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Corporation", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:liabilities", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:order", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:PIAC Act", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:proceedings", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:relevant entity", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:specified assets", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:undertakings", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:validity period", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"6/ii", .inForce⟩, ⟨"6/iii", .inForce⟩, ⟨"6/iv", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_630_defs : List String :=
  ["arrangement", "assets", "Company", "Companies Ordinance", "Company request", "commencing date", "Corporation", "liabilities", "order", "PIAC Act", "proceedings", "relevant entity", "specified assets", "undertakings", "validity period"]
def instr_630_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 6, "body"⟩, ⟨"body:2", "4", "", 3, 6, "body"⟩, ⟨"body:2", "4", "1", 3, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩]
def instr_630_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Pakistan International Airlines Corporation Act, 1956", 962), ("body:4", "ORD-XXII-2002", 873), ("body:8", "ORD-XLIX-2001", 824)]
def instr_630_defRefs : List (String × String × Nat) :=
  []
def instr_630 : Instr :=
  { code := "ACT-XV-2016",
    title := "Pakistan International Airlines Corporation - PIA (Conversion) Act, 2016",
    year := 2016,
    sections := instr_630_sections,
    defs := instr_630_defs,
    internalRefs := instr_630_internalRefs,
    externalRefs := instr_630_externalRefs,
    defRefs := instr_630_defRefs }
theorem instr_630_missing_sec : internalMissingSectionFaults instr_630 = [] := by decide +kernel
theorem instr_630_omitted_sec : internalOmittedSectionFaults instr_630 = [] := by decide +kernel
theorem instr_630_missing_sub : internalMissingSubFaults instr_630 = [] := by decide +kernel
theorem instr_630_omitted_sub : internalOmittedSubFaults instr_630 = [] := by decide +kernel
theorem instr_630_external : externalFaults statuteIndex statuteIndexTree instr_630 = [("body:2", "Companies Ordinance, 1984"), ("body:2", "Pakistan International Airlines Corporation Act, 1956")] := by decide +kernel
theorem instr_630_defrefs : defRefFaults instr_630 = [] := by decide +kernel
theorem instr_630_dup_secs : duplicateSectionKeys instr_630 = [] := by decide +kernel
theorem instr_630_dup_subs : duplicateSubPaths instr_630 = [] := by decide +kernel
theorem instr_630_body_gaps : bodySectionGaps instr_630 = [] := by decide +kernel

-- ACT-XXXVI-1953: Pakistan Junior Cadet Corps Act, 1953
def instr_631_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:cadet", .inForce⟩, ⟨"b", .omitted⟩, ⟨"c", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/ii", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩]
def instr_631_defs : List String :=
  ["cadet", "prescribed"]
def instr_631_internalRefs : List InternalRef :=
  [⟨"body:2", "5", "1", 4, 0, "body"⟩, ⟨"body:3", "4", "", 3, 2, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "4", "1", 3, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:8", "7", "", 6, 0, "body"⟩, ⟨"body:9", "7", "", 6, 0, "body"⟩, ⟨"body:10", "4", "1", 3, 0, "body"⟩, ⟨"body:12", "4", "1", 3, 0, "body"⟩, ⟨"body:12", "12", "2", 11, 1, "body"⟩]
def instr_631_externalRefs : List (String × String × Nat) :=
  [("body:6", "Government of India Act, 1935", 962), ("body:6", "the Constitution", 962), ("body:8", "ACT-XXXIX-1952", 632)]
def instr_631_defRefs : List (String × String × Nat) :=
  []
def instr_631 : Instr :=
  { code := "ACT-XXXVI-1953",
    title := "Pakistan Junior Cadet Corps Act, 1953",
    year := 1953,
    sections := instr_631_sections,
    defs := instr_631_defs,
    internalRefs := instr_631_internalRefs,
    externalRefs := instr_631_externalRefs,
    defRefs := instr_631_defRefs }
theorem instr_631_missing_sec : internalMissingSectionFaults instr_631 = [] := by decide +kernel
theorem instr_631_omitted_sec : internalOmittedSectionFaults instr_631 = [] := by decide +kernel
theorem instr_631_missing_sub : internalMissingSubFaults instr_631 = [] := by decide +kernel
theorem instr_631_omitted_sub : internalOmittedSubFaults instr_631 = [] := by decide +kernel
theorem instr_631_external : externalFaults statuteIndex statuteIndexTree instr_631 = [("body:6", "Government of India Act, 1935"), ("body:6", "the Constitution")] := by decide +kernel
theorem instr_631_defrefs : defRefFaults instr_631 = [] := by decide +kernel
theorem instr_631_dup_secs : duplicateSectionKeys instr_631 = [] := by decide +kernel
theorem instr_631_dup_subs : duplicateSubPaths instr_631 = [] := by decide +kernel
theorem instr_631_body_gaps : bodySectionGaps instr_631 = [] := by decide +kernel

-- ACT-XXV-2025: Pakistan Land Port Authority Act, 2025
def instr_632_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Administrative Division", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Adjudication Board", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:border control", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:border crossing point", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:Controller", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:goods", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:Governing Council", .inForce⟩, ⟨"def:Government Agencies", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:infrastructure", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:land", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:land port", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:land customs station", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:land port operations", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:land port operator", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:Managing Director", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:Management Board", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:Person", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"def:President", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:Regulations", .inForce⟩, ⟨"1/w", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"def:Secretary", .inForce⟩, ⟨"1/y", .inForce⟩, ⟨"def:Service Provider", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩]
def instr_632_sections_1 : List Section :=
  [⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, []⟩]
def instr_632_sections : List Section :=
  instr_632_sections_0 ++ (instr_632_sections_1)
def instr_632_defs : List String :=
  ["Administrative Division", "Adjudication Board", "Authority", "border control", "border crossing point", "Controller", "goods", "Governing Council", "Government Agencies", "infrastructure", "land", "land port", "land customs station", "land port operations", "land port operator", "Managing Director", "Member", "Management Board", "Person", "prescribed", "President", "Regulations", "Rules", "Secretary", "Service Provider"]
def instr_632_internalRefs : List InternalRef :=
  [⟨"body:2", "38", "", 37, 20, "body"⟩, ⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:2", "4", "", 3, 18, "body"⟩, ⟨"body:2", "18", "", 17, 1, "body"⟩, ⟨"body:2", "10", "", 9, 0, "body"⟩, ⟨"body:2", "20", "", 19, 11, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:14", "14", "2", 13, 1, "body"⟩, ⟨"body:14", "14", "6", 13, 5, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:19", "3", "", 2, 3, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:22", "22", "1", 21, 0, "body"⟩, ⟨"body:22", "22", "2", 21, 1, "body"⟩, ⟨"body:24", "23", "", 22, 7, "body"⟩, ⟨"body:25", "25", "1", 24, 0, "body"⟩, ⟨"body:25", "25", "2", 24, 6, "body"⟩, ⟨"body:29", "29", "1/a", 28, 1, "body"⟩, ⟨"body:29", "29", "1/b", 28, 2, "body"⟩, ⟨"body:30", "29", "", 28, 8, "body"⟩, ⟨"body:31", "32", "", 31, 1, "body"⟩, ⟨"body:31", "31", "3", 30, 9, "body"⟩, ⟨"body:35", "35", "1", 34, 0, "body"⟩, ⟨"body:41", "41", "1", 40, 0, "body"⟩]
def instr_632_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1969", 87), ("body:2", "ACT-IV-1969", 87), ("body:2", "ACT-IV-1969", 87), ("body:13", "ACT-XLV-1860", 399), ("body:18", "ACT-IV-1969", 87), ("body:23", "ACT-IV-1969", 87), ("body:23", "ACT-VIII-2017", 254), ("body:23", "ORD-XXII-2002", 873), ("body:26", "ACT-V-1898", 164), ("body:38", "ACT-V-1908", 165), ("body:42", "ACT-I-1894", 5), ("body:46", "ACT-X-2012", 273)]
def instr_632_defRefs : List (String × String × Nat) :=
  []
def instr_632 : Instr :=
  { code := "ACT-XXV-2025",
    title := "Pakistan Land Port Authority Act, 2025",
    year := 2025,
    sections := instr_632_sections,
    defs := instr_632_defs,
    internalRefs := instr_632_internalRefs,
    externalRefs := instr_632_externalRefs,
    defRefs := instr_632_defRefs }
theorem instr_632_missing_sec : internalMissingSectionFaults instr_632 = [] := by decide +kernel
theorem instr_632_omitted_sec : internalOmittedSectionFaults instr_632 = [] := by decide +kernel
theorem instr_632_missing_sub : internalMissingSubFaults instr_632 = [] := by decide +kernel
theorem instr_632_omitted_sub : internalOmittedSubFaults instr_632 = [] := by decide +kernel
theorem instr_632_external : externalFaults statuteIndex statuteIndexTree instr_632 = [] := by decide +kernel
theorem instr_632_defrefs : defRefFaults instr_632 = [] := by decide +kernel
theorem instr_632_dup_secs : duplicateSectionKeys instr_632 = [] := by decide +kernel
def instr_632_dup_subs_expected_0 : List (String × String) := []
theorem instr_632_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_632_sections_0, [], [], [], []⟩ = instr_632_dup_subs_expected_0 := by decide +kernel
def instr_632_dup_subs_expected_1 : List (String × String) := []
theorem instr_632_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_632_sections_1, [], [], [], []⟩ = instr_632_dup_subs_expected_1 := by decide +kernel
theorem instr_632_dup_subs : duplicateSubPaths instr_632 = instr_632_dup_subs_expected_0 ++ (instr_632_dup_subs_expected_1) := ((splitDupSub instr_632_sections_0 (instr_632_sections_1)).trans (appEq instr_632_dup_subs_0 instr_632_dup_subs_1))
theorem instr_632_body_gaps : bodySectionGaps instr_632 = [] := by decide +kernel

-- ORD-XL-2001: Pakistan Madrasah Education (Establishment and Affiliation of Model Dini Madaris) Board Ordinance, 2001
def instr_633_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:affiliated dini madaris", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Controlling Authority", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Dini Madaris", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Federal Government", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:general education system", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Model Madrassah or Model Darul-Uloom", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Nazim or Sadr", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:qualifications", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:students", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:syllabii", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"1/xii", .inForce⟩, ⟨"1/xiii", .inForce⟩, ⟨"1/xiv", .inForce⟩, ⟨"1/xv", .inForce⟩, ⟨"1/xvi", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩]
def instr_633_defs : List String :=
  ["Academic council", "affiliated dini madaris", "Board", "Controlling Authority", "Dini Madaris", "Federal Government", "general education system", "member", "Model Madrassah or Model Darul-Uloom", "Nazim or Sadr", "prescribed", "qualifications", "regulations", "rules", "students", "syllabii"]
def instr_633_internalRefs : List InternalRef :=
  [⟨"body:2", "10", "", 9, 11, "body"⟩, ⟨"body:2", "3", "", 2, 4, "body"⟩, ⟨"body:11", "12", "", 11, 2, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩]
def instr_633_externalRefs : List (String × String × Nat) :=
  [("body:14", "ACT-XLV-1860", 399), ("body:18", "ORD-X-1961", 775)]
def instr_633_defRefs : List (String × String × Nat) :=
  []
def instr_633 : Instr :=
  { code := "ORD-XL-2001",
    title := "Pakistan Madrasah Education (Establishment and Affiliation of Model Dini Madaris) Board Ordinance, 2001",
    year := 2001,
    sections := instr_633_sections,
    defs := instr_633_defs,
    internalRefs := instr_633_internalRefs,
    externalRefs := instr_633_externalRefs,
    defRefs := instr_633_defRefs }
theorem instr_633_missing_sec : internalMissingSectionFaults instr_633 = [] := by decide +kernel
theorem instr_633_omitted_sec : internalOmittedSectionFaults instr_633 = [] := by decide +kernel
theorem instr_633_missing_sub : internalMissingSubFaults instr_633 = [] := by decide +kernel
theorem instr_633_omitted_sub : internalOmittedSubFaults instr_633 = [] := by decide +kernel
theorem instr_633_external : externalFaults statuteIndex statuteIndexTree instr_633 = [] := by decide +kernel
theorem instr_633_defrefs : defRefFaults instr_633 = [] := by decide +kernel
theorem instr_633_dup_secs : duplicateSectionKeys instr_633 = [] := by decide +kernel
theorem instr_633_dup_subs : duplicateSubPaths instr_633 = [("body:10", "1"), ("body:10", "2"), ("body:10", "3")] := by decide +kernel
theorem instr_633_body_gaps : bodySectionGaps instr_633 = [] := by decide +kernel

-- ORD-XXII-1980: Pakistan Maritime Shipping (Transfer of Managed Establishments) Ordinance, 1980
def instr_634_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, [⟨"1", .inForce⟩, ⟨"def:rule", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:financial institutions", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:Act", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"2/c/iii", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_634_defs : List String :=
  ["rule", "financial institutions", "Act"]
def instr_634_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "4", "1", 3, 0, "body"⟩, ⟨"body:6", "5", "", 4, 0, "body"⟩, ⟨"body:6", "4", "3", 3, 3, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:8", "6", "1", 5, 0, "body"⟩, ⟨"body:9", "6", "1", 5, 0, "body"⟩, ⟨"body:10", "6", "1", 5, 0, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"sch1:3", "4", "1", 3, 0, "body"⟩, ⟨"sch1:3", "4", "1", 3, 0, "body"⟩]
def instr_634_externalRefs : List (String × String × Nat) :=
  [("body:2", "Pakistan Maritime Shipping (Regulation and Control) Act, 1974", 962), ("body:5", "Companies (Managing Agency and Election of Directors) Order, 1972", 962), ("sch1:1", "Pakistan Maritime Shipping (Regulation and Control) Act, 1974", 962)]
def instr_634_defRefs : List (String × String × Nat) :=
  []
def instr_634 : Instr :=
  { code := "ORD-XXII-1980",
    title := "Pakistan Maritime Shipping (Transfer of Managed Establishments) Ordinance, 1980",
    year := 1980,
    sections := instr_634_sections,
    defs := instr_634_defs,
    internalRefs := instr_634_internalRefs,
    externalRefs := instr_634_externalRefs,
    defRefs := instr_634_defRefs }
theorem instr_634_missing_sec : internalMissingSectionFaults instr_634 = [] := by decide +kernel
theorem instr_634_omitted_sec : internalOmittedSectionFaults instr_634 = [] := by decide +kernel
theorem instr_634_missing_sub : internalMissingSubFaults instr_634 = [] := by decide +kernel
theorem instr_634_omitted_sub : internalOmittedSubFaults instr_634 = [] := by decide +kernel
theorem instr_634_external : externalFaults statuteIndex statuteIndexTree instr_634 = [("body:2", "Pakistan Maritime Shipping (Regulation and Control) Act, 1974"), ("body:5", "Companies (Managing Agency and Election of Directors) Order, 1972"), ("sch1:1", "Pakistan Maritime Shipping (Regulation and Control) Act, 1974")] := by decide +kernel
theorem instr_634_defrefs : defRefFaults instr_634 = [] := by decide +kernel
theorem instr_634_dup_secs : duplicateSectionKeys instr_634 = [] := by decide +kernel
theorem instr_634_dup_subs : duplicateSubPaths instr_634 = [] := by decide +kernel
theorem instr_634_body_gaps : bodySectionGaps instr_634 = [] := by decide +kernel

-- ACT-XVIII-2023: Pakistan Maritime Zones Act, 2023
def instr_635_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:baseline", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:convention", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Federal government", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:maritime zones", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:NM", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩, ⟨"3/b/iii", .inForce⟩, ⟨"3/b/iv", .inForce⟩, ⟨"3/b/v", .inForce⟩, ⟨"3/b/vi", .inForce⟩, ⟨"3/b/vii", .inForce⟩, ⟨"3/b/viii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"4/b/iii", .inForce⟩, ⟨"4/b/iv", .inForce⟩, ⟨"4/b/v", .inForce⟩, ⟨"4/b/vi", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"4/b/iii", .inForce⟩, ⟨"4/b/iv", .inForce⟩, ⟨"4/b/v", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/a/i", .inForce⟩, ⟨"3/a/ii", .inForce⟩, ⟨"3/a/iii", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/expl", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_635_defs : List String :=
  ["baseline", "convention", "Federal government", "maritime zones", "NM", "prescribed"]
def instr_635_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "3", 2, 2, "body"⟩, ⟨"body:6", "6", "5", 5, 25, "body"⟩, ⟨"body:6", "6", "6", 5, 26, "body"⟩, ⟨"body:7", "7", "2", 6, 1, "body"⟩, ⟨"body:8", "9", "6", 8, 20, "body"⟩, ⟨"body:9", "3", "3", 2, 2, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:12", "3", "3", 2, 2, "body"⟩, ⟨"body:12", "11", "", 10, 2, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:16", "16", "1/d", 15, 4, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:17", "14", "", 13, 1, "body"⟩, ⟨"body:17", "15", "", 14, 6, "body"⟩, ⟨"body:17", "27", "", 26, 2, "body"⟩, ⟨"body:17", "27", "", 26, 2, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:18", "14", "", 13, 1, "body"⟩, ⟨"body:18", "15", "", 14, 6, "body"⟩, ⟨"body:22", "27", "", 26, 2, "body"⟩, ⟨"body:25", "23", "", 22, 0, "body"⟩, ⟨"body:26", "23", "", 22, 0, "body"⟩, ⟨"body:28", "28", "a", 27, 0, "body"⟩, ⟨"body:28", "28", "b", 27, 3, "body"⟩, ⟨"body:30", "27", "", 26, 2, "body"⟩, ⟨"body:31", "27", "", 26, 2, "body"⟩]
def instr_635_externalRefs : List (String × String × Nat) :=
  [("body:22", "Pakistan Maritime Sectirity Agency Act, 1994", 962), ("body:23", "ACT-V-1898", 164), ("body:25", "ACT-V-1898", 164), ("body:34", "Territorial Waters and Maritime Zones Act, 1976", 962)]
def instr_635_defRefs : List (String × String × Nat) :=
  []
def instr_635 : Instr :=
  { code := "ACT-XVIII-2023",
    title := "Pakistan Maritime Zones Act, 2023",
    year := 2023,
    sections := instr_635_sections,
    defs := instr_635_defs,
    internalRefs := instr_635_internalRefs,
    externalRefs := instr_635_externalRefs,
    defRefs := instr_635_defRefs }
theorem instr_635_missing_sec : internalMissingSectionFaults instr_635 = [] := by decide +kernel
theorem instr_635_omitted_sec : internalOmittedSectionFaults instr_635 = [] := by decide +kernel
theorem instr_635_missing_sub : internalMissingSubFaults instr_635 = [] := by decide +kernel
theorem instr_635_omitted_sub : internalOmittedSubFaults instr_635 = [] := by decide +kernel
theorem instr_635_external : externalFaults statuteIndex statuteIndexTree instr_635 = [("body:22", "Pakistan Maritime Sectirity Agency Act, 1994"), ("body:34", "Territorial Waters and Maritime Zones Act, 1976")] := by decide +kernel
theorem instr_635_defrefs : defRefFaults instr_635 = [] := by decide +kernel
theorem instr_635_dup_secs : duplicateSectionKeys instr_635 = [] := by decide +kernel
theorem instr_635_dup_subs : duplicateSubPaths instr_635 = [] := by decide +kernel
theorem instr_635_body_gaps : bodySectionGaps instr_635 = [] := by decide +kernel

-- ACT-IV-2023: Pakistan Medical and Dental Council Act, 2022
def instr_636_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:approved hospital or institution", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:council", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:continuous professional development", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:committee", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:continuous professional development opportunity provider", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:dental institution", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:division concerned", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:full registration", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:house job or foundation year or internship", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:medical institution", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:medicine", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:MDCAT", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:NEB", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:NRE", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:Pakistan university", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:President", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:provisional registration", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:recognized medical qualification", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"def:recognized dental qualification", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"def:recognized additional medical or dental qualification", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:register", .inForce⟩, ⟨"1/w", .inForce⟩, ⟨"def:registered medical practitioner", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"def:registered dental practitioner", .inForce⟩, ⟨"1/y", .inForce⟩, ⟨"def:regulations and rules", .inForce⟩, ⟨"1/z", .inForce⟩, ⟨"def:registerable qualifications", .inForce⟩, ⟨"1/za", .inForce⟩, ⟨"def:specialists boards", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩]
def instr_636_sections_1 : List Section :=
  [⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, []⟩]
def instr_636_sections : List Section :=
  instr_636_sections_0 ++ (instr_636_sections_1)
def instr_636_defs : List String :=
  ["approved hospital or institution", "council", "continuous professional development", "committee", "continuous professional development opportunity provider", "dental institution", "division concerned", "full registration", "house job or foundation year or internship", "medical institution", "medicine", "MDCAT", "NEB", "NRE", "Pakistan university", "President", "provisional registration", "prescribed", "recognized medical qualification", "recognized dental qualification", "recognized additional medical or dental qualification", "register", "registered medical practitioner", "registered dental practitioner", "regulations and rules", "registerable qualifications", "specialists boards"]
def instr_636_internalRefs : List InternalRef :=
  [⟨"body:2", "17", "", 16, 7, "body"⟩, ⟨"body:2", "19", "", 18, 3, "body"⟩, ⟨"body:2", "18", "", 17, 5, "body"⟩, ⟨"body:2", "36", "", 35, 2, "body"⟩, ⟨"body:2", "37", "", 36, 2, "body"⟩, ⟨"body:2", "36", "", 35, 2, "body"⟩, ⟨"body:2", "37", "", 36, 2, "body"⟩, ⟨"body:3", "5", "4", 4, 4, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1/b", 2, 5, "body"⟩, ⟨"body:3", "3", "1/b", 2, 5, "body"⟩, ⟨"body:5", "3", "1/a", 2, 1, "body"⟩, ⟨"body:5", "3", "1/b", 2, 5, "body"⟩, ⟨"body:5", "3", "1/c", 2, 6, "body"⟩, ⟨"body:5", "3", "1/f", 2, 9, "body"⟩, ⟨"body:5", "3", "1", 2, 0, "body"⟩, ⟨"body:5", "3", "1", 2, 0, "body"⟩, ⟨"body:6", "3", "", 2, 17, "body"⟩, ⟨"body:11", "10", "1/c", 9, 3, "body"⟩, ⟨"body:11", "10", "1/d", 9, 4, "body"⟩, ⟨"body:11", "10", "1/e", 9, 5, "body"⟩, ⟨"body:11", "10", "1/f", 9, 6, "body"⟩, ⟨"body:11", "10", "", 9, 11, "body"⟩, ⟨"body:11", "10", "", 9, 11, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "3", 10, 2, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:22", "22", "1", 21, 0, "body"⟩, ⟨"body:22", "22", "1", 21, 0, "body"⟩, ⟨"body:25", "25", "1", 24, 0, "body"⟩, ⟨"body:26", "24", "", 23, 2, "body"⟩, ⟨"body:26", "30", "", 29, 2, "body"⟩, ⟨"body:27", "27", "1", 26, 0, "body"⟩, ⟨"body:27", "27", "1", 26, 0, "body"⟩, ⟨"body:28", "28", "1", 27, 0, "body"⟩, ⟨"body:29", "29", "1", 28, 0, "body"⟩, ⟨"body:35", "21", "", 20, 4, "body"⟩, ⟨"body:35", "22", "", 21, 4, "body"⟩, ⟨"body:35", "25", "", 24, 4, "body"⟩, ⟨"body:35", "26", "", 25, 4, "body"⟩, ⟨"body:35", "29", "", 28, 4, "body"⟩, ⟨"body:35", "33", "", 32, 3, "body"⟩, ⟨"body:38", "36", "", 35, 2, "body"⟩, ⟨"body:38", "37", "", 36, 2, "body"⟩, ⟨"body:44", "44", "1", 43, 0, "body"⟩, ⟨"body:44", "44", "1", 43, 0, "body"⟩, ⟨"body:47", "9", "", 8, 25, "body"⟩, ⟨"body:47", "47", "1", 46, 0, "body"⟩, ⟨"body:48", "21", "", 20, 4, "body"⟩]
def instr_636_externalRefs : List (String × String × Nat) :=
  [("body:20", "ACT-XIX-2017", 374), ("body:35", "ACT-XIX-2017", 374), ("body:35", "ACT-XXI-1860", 494), ("body:35", "ACT-II-1912", 28), ("body:38", "PO-X-1984", 961), ("body:41", "ACT-XXXIV-2020", 627), ("body:41", "ACT-V-1898", 164), ("body:41", "ACT-XXXIV-2020", 627), ("body:44", "ACT-V-1908", 165), ("body:45", "ACT-XLV-1860", 399), ("body:49", "ACT-V-1908", 165), ("body:51", "ACT-X-1897", 260), ("body:51", "ACT-XXXIII-2020", 621), ("body:51", "Pakistan Medical and Dental Council Ordinance, 1962", 962)]
def instr_636_defRefs : List (String × String × Nat) :=
  []
def instr_636 : Instr :=
  { code := "ACT-IV-2023",
    title := "Pakistan Medical and Dental Council Act, 2022",
    year := 2022,
    sections := instr_636_sections,
    defs := instr_636_defs,
    internalRefs := instr_636_internalRefs,
    externalRefs := instr_636_externalRefs,
    defRefs := instr_636_defRefs }
theorem instr_636_missing_sec : internalMissingSectionFaults instr_636 = [] := by decide +kernel
theorem instr_636_omitted_sec : internalOmittedSectionFaults instr_636 = [] := by decide +kernel
theorem instr_636_missing_sub : internalMissingSubFaults instr_636 = [] := by decide +kernel
theorem instr_636_omitted_sub : internalOmittedSubFaults instr_636 = [] := by decide +kernel
theorem instr_636_external : externalFaults statuteIndex statuteIndexTree instr_636 = [("body:51", "Pakistan Medical and Dental Council Ordinance, 1962")] := by decide +kernel
theorem instr_636_defrefs : defRefFaults instr_636 = [] := by decide +kernel
theorem instr_636_dup_secs : duplicateSectionKeys instr_636 = [] := by decide +kernel
def instr_636_dup_subs_expected_0 : List (String × String) := []
theorem instr_636_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_636_sections_0, [], [], [], []⟩ = instr_636_dup_subs_expected_0 := by decide +kernel
def instr_636_dup_subs_expected_1 : List (String × String) := []
theorem instr_636_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_636_sections_1, [], [], [], []⟩ = instr_636_dup_subs_expected_1 := by decide +kernel
theorem instr_636_dup_subs : duplicateSubPaths instr_636 = instr_636_dup_subs_expected_0 ++ (instr_636_dup_subs_expected_1) := ((splitDupSub instr_636_sections_0 (instr_636_sections_1)).trans (appEq instr_636_dup_subs_0 instr_636_dup_subs_1))
theorem instr_636_body_gaps : bodySectionGaps instr_636 = [] := by decide +kernel

-- ACT-XXXIII-2020: Pakistan Medical Commission Act, 2020
def instr_637_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:Commission of inquiry", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"def:disciplinary committee", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"def:Division", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"def:full licence", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"def:Higher Education Commission", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"def:medical and dental institution", .inForce⟩, ⟨"1/xii", .inForce⟩, ⟨"def:MDCAT", .inForce⟩, ⟨"1/xiii", .inForce⟩, ⟨"def:NEB", .inForce⟩, ⟨"1/xiv", .inForce⟩, ⟨"def:NLE", .inForce⟩, ⟨"1/xv", .inForce⟩, ⟨"def:President", .inForce⟩, ⟨"1/xvi", .inForce⟩, ⟨"def:provisional licence", .inForce⟩, ⟨"1/xvii", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"1/xviii", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/xix", .inForce⟩, ⟨"def:temporary licence", .inForce⟩, ⟨"1/xx", .inForce⟩, ⟨"def:Tribunal", .inForce⟩, ⟨"1/xxi", .inForce⟩, ⟨"def:Vice-President", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/expl", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_637_sections_1 : List Section :=
  [⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"12/prov", .inForce⟩, ⟨"13", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_637_sections : List Section :=
  instr_637_sections_0 ++ (instr_637_sections_1)
def instr_637_defs : List String :=
  ["Authority", "Board", "Chairman", "Commission", "Commission of inquiry", "Council", "disciplinary committee", "Division", "full licence", "Higher Education Commission", "medical and dental institution", "MDCAT", "NEB", "NLE", "President", "provisional licence", "regulations", "rules", "temporary licence", "Tribunal", "Vice-President"]
def instr_637_internalRefs : List InternalRef :=
  [⟨"body:2", "10", "3", 10, 11, "body"⟩, ⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:2", "42", "", 42, 4, "body"⟩, ⟨"body:2", "20", "", 20, 6, "body"⟩, ⟨"body:4", "15", "", 15, 17, "body"⟩, ⟨"body:4", "4", "5", 4, 9, "body"⟩, ⟨"body:6", "4", "", 3, 3, "body"⟩, ⟨"body:11", "10", "1/c", 10, 3, "body"⟩, ⟨"body:11", "10", "1/d", 10, 4, "body"⟩, ⟨"body:11", "10", "1/e", 10, 5, "body"⟩, ⟨"body:11", "10", "1/g", 10, 7, "body"⟩, ⟨"body:11", "10", "1/h", 10, 8, "body"⟩, ⟨"body:11", "10", "1/i", 10, 9, "body"⟩, ⟨"body:11", "10", "", 10, 13, "body"⟩, ⟨"body:11", "10", "", 10, 13, "body"⟩, ⟨"body:11", "11", "1", 11, 0, "body"⟩, ⟨"body:11", "11", "3", 11, 3, "body"⟩, ⟨"body:11", "11", "1", 11, 0, "body"⟩, ⟨"body:15", "15", "1", 15, 0, "body"⟩, ⟨"body:23", "23", "2", 23, 2, "body"⟩, ⟨"body:23", "23", "3", 23, 3, "body"⟩, ⟨"body:27", "20", "2", 20, 2, "body"⟩, ⟨"body:29", "28", "3", 28, 2, "body"⟩, ⟨"body:29", "29", "1", 29, 0, "body"⟩, ⟨"body:29", "29", "3", 29, 2, "body"⟩, ⟨"body:29", "29", "4", 29, 3, "body"⟩, ⟨"body:31", "23", "", 23, 5, "body"⟩, ⟨"body:31", "25", "", 25, 2, "body"⟩, ⟨"body:31", "26", "", 26, 0, "body"⟩, ⟨"body:31", "28", "", 28, 3, "body"⟩, ⟨"body:32", "34", "1", 34, 0, "body"⟩, ⟨"body:32", "34", "2", 34, 1, "body"⟩, ⟨"body:32", "34", "3", 34, 2, "body"⟩, ⟨"body:32", "34", "4", 34, 3, "body"⟩, ⟨"body:32", "34", "5", 34, 4, "body"⟩, ⟨"body:41", "42", "", 42, 4, "body"⟩, ⟨"body:49", "8", "2/a", 8, 2, "body"⟩]
def instr_637_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:2", "ACT-XXXIV-2020", 627), ("body:19", "ACT-XIX-2017", 374), ("body:32", "ACT-V-1908", 165), ("body:33", "Qanun-e-Shahdat Order, 1984", 962), ("body:35", "ACT-XIX-2017", 374), ("body:35", "ACT-XXI-1860", 494), ("body:35", "ACT-VII-1925", 220), ("body:35", "ACT-II-1882", 23), ("body:42", "ACT-V-1908", 165), ("body:44", "ACT-XLV-1860", 399), ("body:46", "ACT-X-2012", 273), ("body:48", "Pakistan Medical and Dental Council Ordinance, 1962", 962), ("body:50", "ACT-X-1897", 260), ("body:50", "Pakistan Medical and Dental Council Ordinance, 1962", 962), ("body:50", "Pakistan Medical and Dental Council Ordinance, 2019", 962), ("body:50", "Pakistan Medical Commission Ordinance 2019", 962), ("body:50", "Pakistan Medical and Dental Council Ordinance, 2019", 962), ("body:50", "Pakistan Medical Commission Ordinance, 2019", 962)]
def instr_637_defRefs : List (String × String × Nat) :=
  []
def instr_637 : Instr :=
  { code := "ACT-XXXIII-2020",
    title := "Pakistan Medical Commission Act, 2020",
    year := 2020,
    sections := instr_637_sections,
    defs := instr_637_defs,
    internalRefs := instr_637_internalRefs,
    externalRefs := instr_637_externalRefs,
    defRefs := instr_637_defRefs }
theorem instr_637_missing_sec : internalMissingSectionFaults instr_637 = [] := by decide +kernel
theorem instr_637_omitted_sec : internalOmittedSectionFaults instr_637 = [] := by decide +kernel
theorem instr_637_missing_sub : internalMissingSubFaults instr_637 = [] := by decide +kernel
theorem instr_637_omitted_sub : internalOmittedSubFaults instr_637 = [] := by decide +kernel
theorem instr_637_external : externalFaults statuteIndex statuteIndexTree instr_637 = [("body:33", "Qanun-e-Shahdat Order, 1984"), ("body:48", "Pakistan Medical and Dental Council Ordinance, 1962"), ("body:50", "Pakistan Medical and Dental Council Ordinance, 1962"), ("body:50", "Pakistan Medical and Dental Council Ordinance, 2019"), ("body:50", "Pakistan Medical Commission Ordinance 2019"), ("body:50", "Pakistan Medical and Dental Council Ordinance, 2019"), ("body:50", "Pakistan Medical Commission Ordinance, 2019")] := by decide +kernel
theorem instr_637_defrefs : defRefFaults instr_637 = [] := by decide +kernel
theorem instr_637_dup_secs : duplicateSectionKeys instr_637 = ["body:4"] := by decide +kernel
def instr_637_dup_subs_expected_0 : List (String × String) := []
theorem instr_637_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_637_sections_0, [], [], [], []⟩ = instr_637_dup_subs_expected_0 := by decide +kernel
def instr_637_dup_subs_expected_1 : List (String × String) := []
theorem instr_637_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_637_sections_1, [], [], [], []⟩ = instr_637_dup_subs_expected_1 := by decide +kernel
theorem instr_637_dup_subs : duplicateSubPaths instr_637 = instr_637_dup_subs_expected_0 ++ (instr_637_dup_subs_expected_1) := ((splitDupSub instr_637_sections_0 (instr_637_sections_1)).trans (appEq instr_637_dup_subs_0 instr_637_dup_subs_1))
theorem instr_637_body_gaps : bodySectionGaps instr_637 = [] := by decide +kernel

end PkLaw.Gen
