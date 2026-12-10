-- shard-weight: 31935 heavy=false
-- Generated shard pk-acts-03 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-XXIV-1974, ORD-XXII-1981, ACT-LXXXII-1975, ACT-XIV-1920, ACT-VI-1890, ACT-XXXI-1953, ORD-X-1961, ACT-XLI-1973, ORD-LIV-2000, ACT-LV-1975, ACT-XIX-1929, ACT-II-1933, ACT-V-2021, ACT-XV-1872, ACT-XXIII-1899, ORD-LXXIII-1979, ACT-XI-1972, ORD-XXXII-1960, ACT-XXXI-1952, ORD-XXVII-1965, ORD-II-2001, ACT-LXXI-1973, ACT-XXI-1965, ORD-L-1959, ACT-II-1912, ORD-XXXIX-1960, ACT-X-1944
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

-- ACT-XXIV-1974: Centres of Excellence Act, 1974
def instr_82_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Centre", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9A", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩]
def instr_82_defs : List String :=
  ["Board", "Centre", "Commission", "Director", "regulations", "rules"]
def instr_82_internalRefs : List InternalRef :=
  [⟨"body:2", "5", "1", 4, 0, "body"⟩, ⟨"body:2", "3", "", 2, 0, "body"⟩, ⟨"body:2", "11", "", 11, 0, "body"⟩, ⟨"body:2", "10", "", 10, 0, "body"⟩]
def instr_82_externalRefs : List (String × String × Nat) :=
  []
def instr_82_defRefs : List (String × String × Nat) :=
  []
def instr_82 : Instr :=
  { code := "ACT-XXIV-1974",
    title := "Centres of Excellence Act, 1974",
    year := 1974,
    sections := instr_82_sections,
    defs := instr_82_defs,
    internalRefs := instr_82_internalRefs,
    externalRefs := instr_82_externalRefs,
    defRefs := instr_82_defRefs }
theorem instr_82_missing_sec : internalMissingSectionFaults instr_82 = [] := by decide +kernel
theorem instr_82_omitted_sec : internalOmittedSectionFaults instr_82 = [] := by decide +kernel
theorem instr_82_missing_sub : internalMissingSubFaults instr_82 = [] := by decide +kernel
theorem instr_82_omitted_sub : internalOmittedSubFaults instr_82 = [] := by decide +kernel
theorem instr_82_external : externalFaults statuteIndex statuteIndexTree instr_82 = [] := by decide +kernel
theorem instr_82_defrefs : defRefFaults instr_82 = [] := by decide +kernel
theorem instr_82_dup_secs : duplicateSectionKeys instr_82 = [] := by decide +kernel
theorem instr_82_dup_subs : duplicateSubPaths instr_82 = [] := by decide +kernel
theorem instr_82_body_gaps : bodySectionGaps instr_82 = [] := by decide +kernel

-- ORD-XXII-1981: Chairman and Members of Federal Land Commission (Validation of Orders) Ordinance, 1981
def instr_83_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩]
def instr_83_defs : List String :=
  []
def instr_83_internalRefs : List InternalRef :=
  []
def instr_83_externalRefs : List (String × String × Nat) :=
  [("body:2", "Dir and Swat (Devolution and Distribution of Property) Regulation, 1972", 962), ("body:2", "Dir and Swat (Settlement of Disputes of Immovable Property) Regulation, 1972", 962), ("body:2", "Distribution of Property (Chitral) Regulation, 1974", 962), ("body:2", "Settlement of Disputes of Immovable Property (Chitral) Regulation, 1974", 962)]
def instr_83_defRefs : List (String × String × Nat) :=
  []
def instr_83 : Instr :=
  { code := "ORD-XXII-1981",
    title := "Chairman and Members of Federal Land Commission (Validation of Orders) Ordinance, 1981",
    year := 1981,
    sections := instr_83_sections,
    defs := instr_83_defs,
    internalRefs := instr_83_internalRefs,
    externalRefs := instr_83_externalRefs,
    defRefs := instr_83_defRefs }
theorem instr_83_missing_sec : internalMissingSectionFaults instr_83 = [] := by decide +kernel
theorem instr_83_omitted_sec : internalOmittedSectionFaults instr_83 = [] := by decide +kernel
theorem instr_83_missing_sub : internalMissingSubFaults instr_83 = [] := by decide +kernel
theorem instr_83_omitted_sub : internalOmittedSubFaults instr_83 = [] := by decide +kernel
theorem instr_83_external : externalFaults statuteIndex statuteIndexTree instr_83 = [("body:2", "Dir and Swat (Devolution and Distribution of Property) Regulation, 1972"), ("body:2", "Dir and Swat (Settlement of Disputes of Immovable Property) Regulation, 1972"), ("body:2", "Distribution of Property (Chitral) Regulation, 1974"), ("body:2", "Settlement of Disputes of Immovable Property (Chitral) Regulation, 1974")] := by decide +kernel
theorem instr_83_defrefs : defRefFaults instr_83 = [] := by decide +kernel
theorem instr_83_dup_secs : duplicateSectionKeys instr_83 = [] := by decide +kernel
theorem instr_83_dup_subs : duplicateSubPaths instr_83 = [] := by decide +kernel
theorem instr_83_body_gaps : bodySectionGaps instr_83 = [] := by decide +kernel

-- ACT-LXXXII-1975: Chairman and Speaker (Salaries, Allowances and Privileges) Act, 1975
def instr_84_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Assembly", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:official residence", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Speaker", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "8A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17A", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "19A", .inForce, []⟩,
   ⟨"body", "19AA", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19B", .inForce, []⟩,
   ⟨"body", "20", .omitted, []⟩]
def instr_84_defs : List String :=
  ["Assembly", "Chairman", "official residence", "Speaker"]
def instr_84_internalRefs : List InternalRef :=
  [⟨"body:9", "10", "", 10, 5, "body"⟩, ⟨"body:9", "10", "", 10, 5, "body"⟩, ⟨"body:9", "9", "4/e", 9, 17, "body"⟩, ⟨"body:9", "9", "4/f", 9, 18, "body"⟩, ⟨"body:10", "10", "1", 10, 0, "body"⟩, ⟨"body:10", "10", "2/a", 10, 2, "body"⟩, ⟨"body:14", "14", "2", 14, 1, "body"⟩, ⟨"body:16", "16", "2", 16, 1, "body"⟩, ⟨"body:16", "16", "2", 16, 1, "body"⟩]
def instr_84_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962), ("body:2", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_84_defRefs : List (String × String × Nat) :=
  []
def instr_84 : Instr :=
  { code := "ACT-LXXXII-1975",
    title := "Chairman and Speaker (Salaries, Allowances and Privileges) Act, 1975",
    year := 1975,
    sections := instr_84_sections,
    defs := instr_84_defs,
    internalRefs := instr_84_internalRefs,
    externalRefs := instr_84_externalRefs,
    defRefs := instr_84_defRefs }
theorem instr_84_missing_sec : internalMissingSectionFaults instr_84 = [] := by decide +kernel
theorem instr_84_omitted_sec : internalOmittedSectionFaults instr_84 = [] := by decide +kernel
theorem instr_84_missing_sub : internalMissingSubFaults instr_84 = [] := by decide +kernel
theorem instr_84_omitted_sub : internalOmittedSubFaults instr_84 = [] := by decide +kernel
theorem instr_84_external : externalFaults statuteIndex statuteIndexTree instr_84 = [("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:2", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_84_defrefs : defRefFaults instr_84 = [] := by decide +kernel
theorem instr_84_dup_secs : duplicateSectionKeys instr_84 = [] := by decide +kernel
theorem instr_84_dup_subs : duplicateSubPaths instr_84 = [] := by decide +kernel
theorem instr_84_body_gaps : bodySectionGaps instr_84 = [] := by decide +kernel

-- ACT-XIV-1920: Charitable and Religious Trusts Act, 1920
def instr_85_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:the Court", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩]
def instr_85_defs : List String :=
  ["the Court"]
def instr_85_internalRefs : List InternalRef :=
  [⟨"body:5", "3", "", 2, 3, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩, ⟨"body:5", "5", "3", 4, 2, "body"⟩, ⟨"body:6", "5", "5", 4, 4, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "2", 6, 2, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩]
def instr_85_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-V-1908", 165), ("body:5", "ACT-V-1908", 165), ("body:6", "ACT-V-1908", 165), ("body:9", "ACT-V-1908", 165), ("body:9", "ACT-XXI-1860", 494), ("body:10", "ACT-V-1908", 165), ("body:11", "ACT-V-1908", 165)]
def instr_85_defRefs : List (String × String × Nat) :=
  []
def instr_85 : Instr :=
  { code := "ACT-XIV-1920",
    title := "Charitable and Religious Trusts Act, 1920",
    year := 1920,
    sections := instr_85_sections,
    defs := instr_85_defs,
    internalRefs := instr_85_internalRefs,
    externalRefs := instr_85_externalRefs,
    defRefs := instr_85_defRefs }
theorem instr_85_missing_sec : internalMissingSectionFaults instr_85 = [] := by decide +kernel
theorem instr_85_omitted_sec : internalOmittedSectionFaults instr_85 = [] := by decide +kernel
theorem instr_85_missing_sub : internalMissingSubFaults instr_85 = [] := by decide +kernel
theorem instr_85_omitted_sub : internalOmittedSubFaults instr_85 = [] := by decide +kernel
theorem instr_85_external : externalFaults statuteIndex statuteIndexTree instr_85 = [] := by decide +kernel
theorem instr_85_defrefs : defRefFaults instr_85 = [] := by decide +kernel
theorem instr_85_dup_secs : duplicateSectionKeys instr_85 = [] := by decide +kernel
theorem instr_85_dup_subs : duplicateSubPaths instr_85 = [] := by decide +kernel
theorem instr_85_body_gaps : bodySectionGaps instr_85 = [] := by decide +kernel

-- ACT-VI-1890: Charitable Endowments Act, 1890
def instr_86_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:charitable purpose", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3A", .inForce, [⟨"def:the appropriate Government", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .repealed, []⟩]
def instr_86_defs : List String :=
  ["charitable purpose", "the appropriate Government"]
def instr_86_internalRefs : List InternalRef :=
  [⟨"body:8", "4", "", 4, 3, "body"⟩, ⟨"body:8", "5", "", 5, 7, "body"⟩, ⟨"body:13", "5", "", 5, 7, "body"⟩]
def instr_86_externalRefs : List (String × String × Nat) :=
  [("body:15", "ACT-II-1913", 29)]
def instr_86_defRefs : List (String × String × Nat) :=
  []
def instr_86 : Instr :=
  { code := "ACT-VI-1890",
    title := "Charitable Endowments Act, 1890",
    year := 1890,
    sections := instr_86_sections,
    defs := instr_86_defs,
    internalRefs := instr_86_internalRefs,
    externalRefs := instr_86_externalRefs,
    defRefs := instr_86_defRefs }
theorem instr_86_missing_sec : internalMissingSectionFaults instr_86 = [] := by decide +kernel
theorem instr_86_omitted_sec : internalOmittedSectionFaults instr_86 = [] := by decide +kernel
theorem instr_86_missing_sub : internalMissingSubFaults instr_86 = [] := by decide +kernel
theorem instr_86_omitted_sub : internalOmittedSubFaults instr_86 = [] := by decide +kernel
theorem instr_86_external : externalFaults statuteIndex statuteIndexTree instr_86 = [] := by decide +kernel
theorem instr_86_defrefs : defRefFaults instr_86 = [] := by decide +kernel
theorem instr_86_dup_secs : duplicateSectionKeys instr_86 = [] := by decide +kernel
theorem instr_86_dup_subs : duplicateSubPaths instr_86 = [] := by decide +kernel
theorem instr_86_body_gaps : bodySectionGaps instr_86 = [] := by decide +kernel

-- ACT-XXXI-1953: Charitable Funds (Regulation of Collections) Act, 1953
def instr_87_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:private fund", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:charitable fund", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:declaration", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"g/ii", .inForce⟩, ⟨"g/iii", .inForce⟩, ⟨"g/iv", .inForce⟩, ⟨"g/v", .inForce⟩, ⟨"g/vi", .inForce⟩, ⟨"gg", .inForce⟩, ⟨"def:Commissioner", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:sanctioning authority", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩]
def instr_87_defs : List String :=
  ["private fund", "charitable fund", "declaration", "Commissioner", "sanctioning authority", "prescribed"]
def instr_87_internalRefs : List InternalRef :=
  [⟨"body:5", "5", "5", 4, 4, "body"⟩]
def instr_87_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-XXI-1860", 494), ("body:8", "ACT-VI-1890", 193)]
def instr_87_defRefs : List (String × String × Nat) :=
  []
def instr_87 : Instr :=
  { code := "ACT-XXXI-1953",
    title := "Charitable Funds (Regulation of Collections) Act, 1953",
    year := 1953,
    sections := instr_87_sections,
    defs := instr_87_defs,
    internalRefs := instr_87_internalRefs,
    externalRefs := instr_87_externalRefs,
    defRefs := instr_87_defRefs }
theorem instr_87_missing_sec : internalMissingSectionFaults instr_87 = [] := by decide +kernel
theorem instr_87_omitted_sec : internalOmittedSectionFaults instr_87 = [] := by decide +kernel
theorem instr_87_missing_sub : internalMissingSubFaults instr_87 = [] := by decide +kernel
theorem instr_87_omitted_sub : internalOmittedSubFaults instr_87 = [] := by decide +kernel
theorem instr_87_external : externalFaults statuteIndex statuteIndexTree instr_87 = [] := by decide +kernel
theorem instr_87_defrefs : defRefFaults instr_87 = [] := by decide +kernel
theorem instr_87_dup_secs : duplicateSectionKeys instr_87 = [] := by decide +kernel
theorem instr_87_dup_subs : duplicateSubPaths instr_87 = [] := by decide +kernel
theorem instr_87_body_gaps : bodySectionGaps instr_87 = [] := by decide +kernel

-- ORD-X-1961: Chartered Accountant Ordinance, 1961
def instr_88_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:associate", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:chartered accountant", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"1/cc", .inForce⟩, ⟨"def:fellow", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:Register", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:registered accountant", .inForce⟩, ⟨"1/gg", .inForce⟩, ⟨"def:student", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:year", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/mm", .inForce⟩, ⟨"2/n", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20C", .inForce, []⟩,
   ⟨"body", "20D", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20E", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "20F", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "20G", .inForce, []⟩,
   ⟨"body", "20H", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "20I", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "20J", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20K", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"i", .inForce⟩, ⟨"i/a", .inForce⟩, ⟨"i/b", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/kk", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .omitted, []⟩,
   ⟨"body", "31", .omitted, []⟩]
def instr_88_sections_1 : List Section :=
  [⟨"sch1", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/prov", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩]⟩,
   ⟨"sch1", "partI/1", .inForce, []⟩,
   ⟨"sch1", "partI/2", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"sch1", "partI/3", .inForce, []⟩,
   ⟨"sch1", "partI/4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "partI/5", .inForce, []⟩,
   ⟨"sch1", "partI/6", .inForce, []⟩,
   ⟨"sch1", "partI/7", .inForce, []⟩,
   ⟨"sch1", "partI/8", .inForce, []⟩,
   ⟨"sch1", "partI/9", .inForce, []⟩,
   ⟨"sch1", "partI/10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "partI/11", .inForce, []⟩,
   ⟨"sch1", "partI/12", .inForce, []⟩,
   ⟨"sch1", "partI/13", .inForce, []⟩,
   ⟨"sch1", "part2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩]⟩,
   ⟨"sch1", "part2/1", .inForce, []⟩,
   ⟨"sch1", "part2/2", .inForce, []⟩,
   ⟨"sch1", "part2/3", .inForce, []⟩,
   ⟨"sch1", "part2/4", .inForce, []⟩,
   ⟨"sch1", "part2/5", .inForce, []⟩,
   ⟨"sch1", "part2/6", .inForce, []⟩,
   ⟨"sch1", "part2/7", .inForce, []⟩,
   ⟨"sch1", "part2/8", .inForce, []⟩,
   ⟨"sch1", "part2/9", .inForce, []⟩,
   ⟨"sch1", "part2/10", .inForce, []⟩,
   ⟨"sch1", "part2/11", .inForce, []⟩,
   ⟨"sch1", "part2/12", .inForce, []⟩,
   ⟨"sch1", "part3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "part3/1", .inForce, []⟩,
   ⟨"sch1", "part3/2", .inForce, []⟩,
   ⟨"sch1", "part3/3", .inForce, []⟩,
   ⟨"sch1", "part4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch1", "part4/1", .inForce, []⟩,
   ⟨"sch1", "part4/2", .inForce, []⟩,
   ⟨"sch1", "part4/3", .inForce, []⟩,
   ⟨"sch1", "part4/4", .inForce, []⟩,
   ⟨"sch1", "part4/5", .inForce, []⟩,
   ⟨"sch1", "part4/6", .inForce, []⟩,
   ⟨"sch2", "part1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"sch2", "part1/1", .inForce, []⟩,
   ⟨"sch2", "part1/2", .inForce, []⟩,
   ⟨"sch2", "part1/3", .inForce, []⟩,
   ⟨"sch2", "part1/4", .inForce, []⟩,
   ⟨"sch2", "part1/5", .inForce, []⟩,
   ⟨"sch2", "part1/6", .inForce, []⟩,
   ⟨"sch2", "part1/7", .inForce, []⟩,
   ⟨"sch2", "part1/8", .inForce, []⟩,
   ⟨"sch2", "part2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch2", "part2/1", .inForce, []⟩,
   ⟨"sch2", "part2/2", .inForce, []⟩,
   ⟨"sch2", "part2/3", .inForce, []⟩]
def instr_88_sections : List Section :=
  instr_88_sections_0 ++ (instr_88_sections_1)
def instr_88_defs : List String :=
  ["associate", "chartered accountant", "Council", "fellow", "Institute", "prescribed", "Register", "registered accountant", "student", "year"]
def instr_88_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "1/i", 3, 1, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "1/i", 3, 1, "body"⟩, ⟨"body:8", "4", "", 3, 10, "body"⟩, ⟨"body:10", "9", "2/a", 8, 2, "body"⟩, ⟨"body:11", "9", "2/a", 8, 2, "body"⟩, ⟨"body:11", "9", "2/a", 8, 2, "body"⟩, ⟨"body:19", "8", "", 7, 6, "body"⟩, ⟨"body:19", "19", "1/b", 18, 2, "body"⟩, ⟨"body:19", "19", "1/c", 18, 3, "body"⟩, ⟨"body:20", "9", "2/a", 8, 2, "body"⟩, ⟨"body:20A", "20A", "1", 20, 0, "body"⟩, ⟨"body:20B", "20A", "", 20, 4, "body"⟩, ⟨"body:20C", "20B", "", 21, 3, "body"⟩, ⟨"body:20D", "20B", "", 21, 3, "body"⟩, ⟨"body:20E", "20B", "", 21, 3, "body"⟩, ⟨"body:20F", "20D", "", 23, 6, "body"⟩, ⟨"body:20J", "20J", "1", 29, 0, "body"⟩, ⟨"body:20K", "20D", "", 23, 6, "body"⟩, ⟨"body:20K", "20D", "", 23, 6, "body"⟩, ⟨"body:22", "22", "1", 32, 0, "body"⟩, ⟨"body:23", "23", "1", 33, 0, "body"⟩, ⟨"body:24", "24", "1", 34, 0, "body"⟩, ⟨"body:27", "27", "1", 36, 0, "body"⟩, ⟨"body:27", "27", "2", 36, 1, "body"⟩]
def instr_88_externalRefs : List (String × String × Nat) :=
  [("body:6", "Companies Act, 1913", 962), ("body:14", "Chartered Accountants (Amendment) Ordinance, 1983", 962), ("body:20H", "ACT-V-1908", 165), ("sch1:partI/8", "Companies Act, 1913", 962)]
def instr_88_defRefs : List (String × String × Nat) :=
  []
def instr_88 : Instr :=
  { code := "ORD-X-1961",
    title := "Chartered Accountant Ordinance, 1961",
    year := 1961,
    sections := instr_88_sections,
    defs := instr_88_defs,
    internalRefs := instr_88_internalRefs,
    externalRefs := instr_88_externalRefs,
    defRefs := instr_88_defRefs }
theorem instr_88_missing_sec : internalMissingSectionFaults instr_88 = [] := by decide +kernel
theorem instr_88_omitted_sec : internalOmittedSectionFaults instr_88 = [] := by decide +kernel
theorem instr_88_missing_sub : internalMissingSubFaults instr_88 = [] := by decide +kernel
theorem instr_88_omitted_sub : internalOmittedSubFaults instr_88 = [] := by decide +kernel
theorem instr_88_external : externalFaults statuteIndex statuteIndexTree instr_88 = [("body:6", "Companies Act, 1913"), ("body:14", "Chartered Accountants (Amendment) Ordinance, 1983"), ("sch1:partI/8", "Companies Act, 1913")] := by decide +kernel
theorem instr_88_defrefs : defRefFaults instr_88 = [] := by decide +kernel
theorem instr_88_dup_secs : duplicateSectionKeys instr_88 = [] := by decide +kernel
def instr_88_dup_subs_expected_0 : List (String × String) := []
theorem instr_88_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_88_sections_0, [], [], [], []⟩ = instr_88_dup_subs_expected_0 := by decide +kernel
def instr_88_dup_subs_expected_1 : List (String × String) := []
theorem instr_88_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_88_sections_1, [], [], [], []⟩ = instr_88_dup_subs_expected_1 := by decide +kernel
theorem instr_88_dup_subs : duplicateSubPaths instr_88 = instr_88_dup_subs_expected_0 ++ (instr_88_dup_subs_expected_1) := ((splitDupSub instr_88_sections_0 (instr_88_sections_1)).trans (appEq instr_88_dup_subs_0 instr_88_dup_subs_1))
theorem instr_88_body_gaps : bodySectionGaps instr_88 = [25] := by decide +kernel

-- ACT-XLI-1973: Chemical Fertilizers (Development Surcharge) Act, 1973
def instr_89_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:company", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:development surcharge", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:incidental charges", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .omitted, []⟩]
def instr_89_defs : List String :=
  ["company", "development surcharge", "incidental charges"]
def instr_89_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 2, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "3", "", 2, 2, "body"⟩]
def instr_89_externalRefs : List (String × String × Nat) :=
  [("body:2", "Chemical Fertilizers (Development Surcharge) Ordinance, 1973", 962), ("body:4", "ACT-I-1944", 9), ("body:5", "ACT-XXIX-1977", 547)]
def instr_89_defRefs : List (String × String × Nat) :=
  []
def instr_89 : Instr :=
  { code := "ACT-XLI-1973",
    title := "Chemical Fertilizers (Development Surcharge) Act, 1973",
    year := 1973,
    sections := instr_89_sections,
    defs := instr_89_defs,
    internalRefs := instr_89_internalRefs,
    externalRefs := instr_89_externalRefs,
    defRefs := instr_89_defRefs }
theorem instr_89_missing_sec : internalMissingSectionFaults instr_89 = [] := by decide +kernel
theorem instr_89_omitted_sec : internalOmittedSectionFaults instr_89 = [] := by decide +kernel
theorem instr_89_missing_sub : internalMissingSubFaults instr_89 = [] := by decide +kernel
theorem instr_89_omitted_sub : internalOmittedSubFaults instr_89 = [] := by decide +kernel
theorem instr_89_external : externalFaults statuteIndex statuteIndexTree instr_89 = [("body:2", "Chemical Fertilizers (Development Surcharge) Ordinance, 1973")] := by decide +kernel
theorem instr_89_defrefs : defRefFaults instr_89 = [] := by decide +kernel
theorem instr_89_dup_secs : duplicateSectionKeys instr_89 = [] := by decide +kernel
theorem instr_89_dup_subs : duplicateSubPaths instr_89 = [] := by decide +kernel
theorem instr_89_body_gaps : bodySectionGaps instr_89 = [] := by decide +kernel

-- ORD-LIV-2000: Chemical Weapons Convention Implementation Ordinance, 2000.
def instr_90_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:assistance inspection", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:challenge inspection", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:chemical weapons", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Convention", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:National Authority", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:permitted purposes", .inForce⟩, ⟨"1/f/i", .inForce⟩, ⟨"1/f/ii", .inForce⟩, ⟨"1/f/iii", .inForce⟩, ⟨"1/f/iv", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:precursor", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:riot control agent", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:routine inspection", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:scheduled chemical", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:toxic chemical", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:Verification Annex", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/expl", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, [⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩]⟩,
   ⟨"sch3", "1", .inForce, []⟩,
   ⟨"sch3", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch3", "3", .inForce, []⟩,
   ⟨"sch3", "4", .inForce, []⟩,
   ⟨"sch3", "5", .inForce, []⟩,
   ⟨"sch3", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch3", "7", .inForce, []⟩,
   ⟨"sch3", "8", .inForce, []⟩,
   ⟨"sch3", "9", .inForce, []⟩,
   ⟨"sch3", "10", .inForce, []⟩,
   ⟨"sch3", "11", .inForce, []⟩,
   ⟨"sch3", "12", .inForce, []⟩,
   ⟨"sch3", "13", .inForce, []⟩,
   ⟨"sch3", "14", .inForce, []⟩,
   ⟨"sch3", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩, ⟨"b/v", .inForce⟩, ⟨"b/vi", .inForce⟩, ⟨"b/vii", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch3", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch3", "17", .inForce, []⟩,
   ⟨"sch3", "18", .inForce, []⟩,
   ⟨"sch3", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩, ⟨"b/v", .inForce⟩, ⟨"b/vi", .inForce⟩, ⟨"b/vii", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch3", "20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch3", "1", .inForce, []⟩,
   ⟨"sch3", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch3", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch3", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch3", "5", .inForce, []⟩,
   ⟨"sch3", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩]
def instr_90_sections_1 : List Section :=
  [⟨"sch3", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch3", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"e/iii", .inForce⟩, ⟨"e/iv", .inForce⟩]⟩,
   ⟨"sch3", "9", .inForce, []⟩,
   ⟨"sch3", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩]⟩,
   ⟨"sch3", "11", .inForce, [⟨"i", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"sch3", "12", .inForce, []⟩,
   ⟨"sch3", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch3", "1", .inForce, []⟩,
   ⟨"sch3", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch3", "3", .inForce, []⟩,
   ⟨"sch3", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch3", "5", .inForce, []⟩,
   ⟨"sch3", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch3", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch3", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch3", "9", .inForce, []⟩,
   ⟨"sch3", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩]⟩,
   ⟨"sch3", "11", .inForce, []⟩,
   ⟨"sch3", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch3", "13", .inForce, []⟩,
   ⟨"sch3", "1", .inForce, []⟩,
   ⟨"sch3", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch3", "2", .inForce, []⟩,
   ⟨"sch3", "3", .inForce, []⟩,
   ⟨"sch3", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch3", "5", .inForce, []⟩,
   ⟨"sch3", "6", .inForce, []⟩,
   ⟨"sch5", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch5", "2", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"sch5", "3", .inForce, []⟩,
   ⟨"sch5", "4", .inForce, []⟩,
   ⟨"sch5", "5", .inForce, []⟩,
   ⟨"sch5", "6", .inForce, []⟩,
   ⟨"sch5", "7", .inForce, []⟩,
   ⟨"sch5", "8", .inForce, []⟩,
   ⟨"sch5", "9", .inForce, []⟩,
   ⟨"sch5", "10", .inForce, []⟩,
   ⟨"sch5", "11", .inForce, []⟩,
   ⟨"sch5", "12", .inForce, []⟩,
   ⟨"sch5", "13", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch5", "14", .inForce, []⟩,
   ⟨"sch5", "15", .inForce, []⟩,
   ⟨"sch5", "16", .inForce, []⟩,
   ⟨"sch5", "17", .inForce, []⟩,
   ⟨"sch5", "18", .inForce, []⟩,
   ⟨"sch5", "19", .inForce, []⟩,
   ⟨"sch5", "20", .inForce, []⟩,
   ⟨"sch5", "21", .inForce, []⟩,
   ⟨"sch5", "22", .inForce, []⟩,
   ⟨"sch5", "23", .inForce, []⟩]
def instr_90_sections : List Section :=
  instr_90_sections_0 ++ (instr_90_sections_1)
def instr_90_defs : List String :=
  ["assistance inspection", "challenge inspection", "chemical weapons", "Convention", "National Authority", "permitted purposes", "precursor", "prescribed", "riot control agent", "routine inspection", "scheduled chemical", "toxic chemical", "Verification Annex"]
def instr_90_internalRefs : List InternalRef :=
  [⟨"body:2", "9", "", 8, 0, "body"⟩, ⟨"body:2", "2", "1/c/i", 1, 7, "body"⟩, ⟨"body:2", "2", "1/c/ii", 1, 8, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:12", "12", "2", 11, 1, "body"⟩, ⟨"body:13", "12", "", 11, 2, "body"⟩, ⟨"body:14", "12", "", 11, 2, "body"⟩, ⟨"body:14", "12", "", 11, 2, "body"⟩, ⟨"body:14", "14", "1/d", 13, 4, "body"⟩, ⟨"body:15", "12", "", 11, 2, "body"⟩, ⟨"body:16", "12", "", 11, 2, "body"⟩, ⟨"body:18", "12", "", 11, 2, "body"⟩, ⟨"body:18", "14", "", 13, 7, "body"⟩, ⟨"body:18", "16", "", 15, 0, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:19", "12", "", 11, 2, "body"⟩, ⟨"body:19", "19", "1/b", 18, 2, "body"⟩, ⟨"body:22", "22", "3", 21, 2, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:24", "24", "2", 23, 3, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:24", "24", "2", 23, 3, "body"⟩]
def instr_90_externalRefs : List (String × String × Nat) :=
  []
def instr_90_defRefs : List (String × String × Nat) :=
  []
def instr_90 : Instr :=
  { code := "ORD-LIV-2000",
    title := "Chemical Weapons Convention Implementation Ordinance, 2000.",
    year := 2000,
    sections := instr_90_sections,
    defs := instr_90_defs,
    internalRefs := instr_90_internalRefs,
    externalRefs := instr_90_externalRefs,
    defRefs := instr_90_defRefs }
theorem instr_90_missing_sec : internalMissingSectionFaults instr_90 = [] := by decide +kernel
theorem instr_90_omitted_sec : internalOmittedSectionFaults instr_90 = [] := by decide +kernel
theorem instr_90_missing_sub : internalMissingSubFaults instr_90 = [] := by decide +kernel
theorem instr_90_omitted_sub : internalOmittedSubFaults instr_90 = [] := by decide +kernel
theorem instr_90_external : externalFaults statuteIndex statuteIndexTree instr_90 = [] := by decide +kernel
theorem instr_90_defrefs : defRefFaults instr_90 = [] := by decide +kernel
theorem instr_90_dup_secs : duplicateSectionKeys instr_90 = ["sch1:1", "sch1:1", "sch3:1", "sch3:2", "sch3:3", "sch3:4", "sch3:5", "sch3:6", "sch3:7", "sch3:8", "sch3:9", "sch3:10", "sch3:11", "sch3:12", "sch3:13", "sch3:1", "sch3:2", "sch3:3", "sch3:4", "sch3:5", "sch3:6", "sch3:7", "sch3:8", "sch3:9", "sch3:10", "sch3:11", "sch3:12", "sch3:13", "sch3:1", "sch3:7", "sch3:2", "sch3:3", "sch3:4", "sch3:5", "sch3:6"] := by decide +kernel
def instr_90_dup_subs_expected_0 : List (String × String) := []
theorem instr_90_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_90_sections_0, [], [], [], []⟩ = instr_90_dup_subs_expected_0 := by decide +kernel
def instr_90_dup_subs_expected_1 : List (String × String) := []
theorem instr_90_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_90_sections_1, [], [], [], []⟩ = instr_90_dup_subs_expected_1 := by decide +kernel
theorem instr_90_dup_subs : duplicateSubPaths instr_90 = instr_90_dup_subs_expected_0 ++ (instr_90_dup_subs_expected_1) := ((splitDupSub instr_90_sections_0 (instr_90_sections_1)).trans (appEq instr_90_dup_subs_0 instr_90_dup_subs_1))
theorem instr_90_body_gaps : bodySectionGaps instr_90 = [] := by decide +kernel

-- ACT-LV-1975: Chief Election Commissioner (Salary, Allowances and Privileges) Act, 1975
def instr_91_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Commissioner", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Constitution", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "6", .omitted, []⟩]
def instr_91_defs : List String :=
  ["Commissioner", "Constitution"]
def instr_91_internalRefs : List InternalRef :=
  []
def instr_91_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:2", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_91_defRefs : List (String × String × Nat) :=
  []
def instr_91 : Instr :=
  { code := "ACT-LV-1975",
    title := "Chief Election Commissioner (Salary, Allowances and Privileges) Act, 1975",
    year := 1975,
    sections := instr_91_sections,
    defs := instr_91_defs,
    internalRefs := instr_91_internalRefs,
    externalRefs := instr_91_externalRefs,
    defRefs := instr_91_defRefs }
theorem instr_91_missing_sec : internalMissingSectionFaults instr_91 = [] := by decide +kernel
theorem instr_91_omitted_sec : internalOmittedSectionFaults instr_91 = [] := by decide +kernel
theorem instr_91_missing_sub : internalMissingSubFaults instr_91 = [] := by decide +kernel
theorem instr_91_omitted_sub : internalOmittedSubFaults instr_91 = [] := by decide +kernel
theorem instr_91_external : externalFaults statuteIndex statuteIndexTree instr_91 = [("body:2", "the Constitution"), ("body:2", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_91_defrefs : defRefFaults instr_91 = [] := by decide +kernel
theorem instr_91_dup_secs : duplicateSectionKeys instr_91 = [] := by decide +kernel
theorem instr_91_dup_subs : duplicateSubPaths instr_91 = [] := by decide +kernel
theorem instr_91_body_gaps : bodySectionGaps instr_91 = [] := by decide +kernel

-- ACT-XIX-1929: Child Marriage Restraint Act, 1929
def instr_92_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:child", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:child marriage", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:minor", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Union Council", .inForce⟩]⟩,
   ⟨"body", "3", .omitted, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .omitted, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩]
def instr_92_defs : List String :=
  ["child", "child marriage", "minor", "Union Council"]
def instr_92_internalRefs : List InternalRef :=
  [⟨"body:12", "3", "", 2, 0, "body"⟩, ⟨"body:12", "4", "", 3, 0, "body"⟩, ⟨"body:12", "5", "", 4, 0, "body"⟩, ⟨"body:12", "6", "", 5, 3, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩]
def instr_92_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-X-1897", 260), ("body:7", "ACT-XLV-1860", 399), ("body:8", "ACT-V-1898", 164), ("body:10", "ACT-V-1898", 164)]
def instr_92_defRefs : List (String × String × Nat) :=
  []
def instr_92 : Instr :=
  { code := "ACT-XIX-1929",
    title := "Child Marriage Restraint Act, 1929",
    year := 1929,
    sections := instr_92_sections,
    defs := instr_92_defs,
    internalRefs := instr_92_internalRefs,
    externalRefs := instr_92_externalRefs,
    defRefs := instr_92_defRefs }
theorem instr_92_missing_sec : internalMissingSectionFaults instr_92 = [] := by decide +kernel
theorem instr_92_omitted_sec : internalOmittedSectionFaults instr_92 = [("body:12", "3")] := by decide +kernel
theorem instr_92_missing_sub : internalMissingSubFaults instr_92 = [] := by decide +kernel
theorem instr_92_omitted_sub : internalOmittedSubFaults instr_92 = [] := by decide +kernel
theorem instr_92_external : externalFaults statuteIndex statuteIndexTree instr_92 = [] := by decide +kernel
theorem instr_92_defrefs : defRefFaults instr_92 = [] := by decide +kernel
theorem instr_92_dup_secs : duplicateSectionKeys instr_92 = [] := by decide +kernel
theorem instr_92_dup_subs : duplicateSubPaths instr_92 = [] := by decide +kernel
theorem instr_92_body_gaps : bodySectionGaps instr_92 = [] := by decide +kernel

-- ACT-II-1933: Children (Pledging of Labour) Act, 1933
def instr_93_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:an agreement to pledge the labour of a child", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"def:child", .inForce⟩, ⟨"def:guardian", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩]
def instr_93_defs : List String :=
  ["an agreement to pledge the labour of a child", "child", "guardian"]
def instr_93_internalRefs : List InternalRef :=
  [⟨"body:1", "2", "", 1, 4, "body"⟩, ⟨"body:1", "3", "", 2, 0, "body"⟩]
def instr_93_externalRefs : List (String × String × Nat) :=
  []
def instr_93_defRefs : List (String × String × Nat) :=
  []
def instr_93 : Instr :=
  { code := "ACT-II-1933",
    title := "Children (Pledging of Labour) Act, 1933",
    year := 1933,
    sections := instr_93_sections,
    defs := instr_93_defs,
    internalRefs := instr_93_internalRefs,
    externalRefs := instr_93_externalRefs,
    defRefs := instr_93_defRefs }
theorem instr_93_missing_sec : internalMissingSectionFaults instr_93 = [] := by decide +kernel
theorem instr_93_omitted_sec : internalOmittedSectionFaults instr_93 = [] := by decide +kernel
theorem instr_93_missing_sub : internalMissingSubFaults instr_93 = [] := by decide +kernel
theorem instr_93_omitted_sub : internalOmittedSubFaults instr_93 = [] := by decide +kernel
theorem instr_93_external : externalFaults statuteIndex statuteIndexTree instr_93 = [] := by decide +kernel
theorem instr_93_defrefs : defRefFaults instr_93 = [] := by decide +kernel
theorem instr_93_dup_secs : duplicateSectionKeys instr_93 = [] := by decide +kernel
theorem instr_93_dup_subs : duplicateSubPaths instr_93 = [] := by decide +kernel
theorem instr_93_body_gaps : bodySectionGaps instr_93 = [] := by decide +kernel

-- ACT-V-2021: China Pakistan Economic Corridor Authority Act, 2021
def instr_94_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Budget Committee", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Executive Director Operations", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Executive Director Research", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:Joint Cooperation Committee", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Joint Working Group", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:misconduct", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:Principal Accounting Officer", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:record", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩, ⟨"4/iv", .inForce⟩, ⟨"4/v", .inForce⟩, ⟨"4/vi", .inForce⟩, ⟨"4/vii", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩]
def instr_94_defs : List String :=
  ["Authority", "Budget Committee", "Chairperson", "Executive Director Operations", "Executive Director Research", "Government", "Joint Cooperation Committee", "Joint Working Group", "Member", "misconduct", "Principal Accounting Officer", "record", "regulations", "rules"]
def instr_94_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 4, "body"⟩, ⟨"body:2", "16", "4", 15, 3, "body"⟩, ⟨"body:2", "6", "", 5, 5, "body"⟩, ⟨"body:2", "8", "", 7, 4, "body"⟩, ⟨"body:2", "9", "", 8, 4, "body"⟩, ⟨"body:2", "7", "", 6, 4, "body"⟩, ⟨"body:2", "16", "3", 15, 2, "body"⟩, ⟨"body:2", "25", "", 24, 0, "body"⟩, ⟨"body:2", "24", "", 23, 0, "body"⟩, ⟨"body:6", "5", "1", 4, 0, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:13", "13", "2", 12, 1, "body"⟩, ⟨"body:14", "4", "1", 3, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "2", 16, 1, "body"⟩, ⟨"body:17", "17", "2", 16, 1, "body"⟩, ⟨"body:22", "22", "1", 21, 0, "body"⟩]
def instr_94_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-LXXI-1973", 151), ("body:20", "ACT-XLV-1860", 399), ("body:21", "ACT-LXXI-1973", 151), ("body:21", "ACT-LXXI-1973", 151), ("body:27", "China Pakistan Economic Corridor Authority Ordinance, 2019", 962), ("body:27", "China Pakistan Economic Corridor Authority Ordinance, 2019", 962)]
def instr_94_defRefs : List (String × String × Nat) :=
  []
def instr_94 : Instr :=
  { code := "ACT-V-2021",
    title := "China Pakistan Economic Corridor Authority Act, 2021",
    year := 2021,
    sections := instr_94_sections,
    defs := instr_94_defs,
    internalRefs := instr_94_internalRefs,
    externalRefs := instr_94_externalRefs,
    defRefs := instr_94_defRefs }
theorem instr_94_missing_sec : internalMissingSectionFaults instr_94 = [] := by decide +kernel
theorem instr_94_omitted_sec : internalOmittedSectionFaults instr_94 = [] := by decide +kernel
theorem instr_94_missing_sub : internalMissingSubFaults instr_94 = [] := by decide +kernel
theorem instr_94_omitted_sub : internalOmittedSubFaults instr_94 = [] := by decide +kernel
theorem instr_94_external : externalFaults statuteIndex statuteIndexTree instr_94 = [("body:27", "China Pakistan Economic Corridor Authority Ordinance, 2019"), ("body:27", "China Pakistan Economic Corridor Authority Ordinance, 2019")] := by decide +kernel
theorem instr_94_defrefs : defRefFaults instr_94 = [] := by decide +kernel
theorem instr_94_dup_secs : duplicateSectionKeys instr_94 = [] := by decide +kernel
theorem instr_94_dup_subs : duplicateSubPaths instr_94 = [] := by decide +kernel
theorem instr_94_body_gaps : bodySectionGaps instr_94 = [] := by decide +kernel

-- ACT-XV-1872: Christian Marriage Act, 1872
def instr_95_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, [⟨"def:Anglican", .inForce⟩, ⟨"def:Church of Scotland", .inForce⟩, ⟨"def:Roman Catholic", .inForce⟩, ⟨"def:Church", .inForce⟩, ⟨"def:minor", .inForce⟩, ⟨"def:Christians", .inForce⟩, ⟨"def:Native Christians", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .omitted, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"prov", .inForce⟩]⟩,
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
   ⟨"body", "38", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "43", .omitted, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .omitted, []⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .omitted, []⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, []⟩,
   ⟨"body", "66", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, []⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, []⟩,
   ⟨"body", "73", .inForce, []⟩,
   ⟨"body", "74", .inForce, []⟩,
   ⟨"body", "75", .inForce, []⟩,
   ⟨"body", "76", .inForce, []⟩,
   ⟨"body", "77", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, []⟩,
   ⟨"body", "79", .inForce, []⟩,
   ⟨"body", "80", .inForce, []⟩,
   ⟨"body", "81", .inForce, []⟩,
   ⟨"body", "82", .inForce, []⟩,
   ⟨"body", "83", .inForce, []⟩,
   ⟨"body", "84", .omitted, []⟩,
   ⟨"body", "85", .inForce, []⟩,
   ⟨"body", "86", .omitted, []⟩,
   ⟨"body", "87", .inForce, []⟩,
   ⟨"body", "88", .inForce, []⟩,
   ⟨"sch1", "0", .inForce, []⟩]
def instr_95_defs : List String :=
  ["Anglican", "Church of Scotland", "Roman Catholic", "Church", "minor", "Christians", "Native Christians"]
def instr_95_internalRefs : List InternalRef :=
  [⟨"body:14", "12", "", 11, 5, "body"⟩, ⟨"body:15", "13", "", 12, 0, "body"⟩, ⟨"body:18", "17", "", 16, 3, "body"⟩, ⟨"body:20", "19", "", 18, 0, "body"⟩, ⟨"body:22", "19", "", 18, 0, "body"⟩, ⟨"body:23", "17", "", 16, 3, "body"⟩, ⟨"body:37", "5", "1", 4, 0, "body"⟩, ⟨"body:37", "5", "2", 4, 1, "body"⟩, ⟨"body:37", "5", "3", 4, 2, "body"⟩, ⟨"body:37", "28", "", 27, 0, "body"⟩, ⟨"body:37", "36", "", 35, 0, "body"⟩, ⟨"body:42", "41", "", 40, 0, "body"⟩, ⟨"body:44", "19", "", 18, 0, "body"⟩, ⟨"body:48", "44", "", 43, 0, "body"⟩, ⟨"body:49", "44", "", 43, 0, "body"⟩, ⟨"body:49", "45", "", 44, 0, "body"⟩, ⟨"body:49", "46", "", 45, 0, "body"⟩, ⟨"body:50", "41", "", 40, 0, "body"⟩, ⟨"body:52", "40", "", 39, 0, "body"⟩, ⟨"body:59", "37", "", 36, 0, "body"⟩, ⟨"body:60", "9", "", 8, 0, "body"⟩, ⟨"body:60", "19", "", 18, 0, "body"⟩, ⟨"body:61", "60", "", 59, 4, "body"⟩, ⟨"body:62", "9", "", 8, 0, "body"⟩, ⟨"body:63", "62", "", 61, 1, "body"⟩, ⟨"body:64", "62", "", 61, 1, "body"⟩, ⟨"body:64", "63", "", 62, 0, "body"⟩, ⟨"body:64", "37", "", 36, 0, "body"⟩, ⟨"body:65", "62", "", 61, 1, "body"⟩, ⟨"body:65", "63", "", 62, 0, "body"⟩, ⟨"body:65", "64", "", 63, 0, "body"⟩, ⟨"body:68", "5", "", 4, 5, "body"⟩, ⟨"body:69", "10", "", 9, 2, "body"⟩, ⟨"body:71", "40", "", 39, 0, "body"⟩, ⟨"body:77", "4", "", 3, 0, "body"⟩, ⟨"body:77", "5", "", 4, 5, "body"⟩, ⟨"body:82", "63", "", 62, 0, "body"⟩, ⟨"body:82", "79", "", 78, 0, "body"⟩, ⟨"body:83", "82", "", 81, 0, "body"⟩]
def instr_95_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-VI-1886", 191), ("body:66", "ACT-XLV-1860", 399), ("body:67", "ACT-XLV-1860", 399), ("body:72", "ACT-XLV-1860", 399)]
def instr_95_defRefs : List (String × String × Nat) :=
  []
def instr_95 : Instr :=
  { code := "ACT-XV-1872",
    title := "Christian Marriage Act, 1872",
    year := 1872,
    sections := instr_95_sections,
    defs := instr_95_defs,
    internalRefs := instr_95_internalRefs,
    externalRefs := instr_95_externalRefs,
    defRefs := instr_95_defRefs }
theorem instr_95_missing_sec : internalMissingSectionFaults instr_95 = [] := by decide +kernel
theorem instr_95_omitted_sec : internalOmittedSectionFaults instr_95 = [] := by decide +kernel
theorem instr_95_missing_sub : internalMissingSubFaults instr_95 = [] := by decide +kernel
theorem instr_95_omitted_sub : internalOmittedSubFaults instr_95 = [] := by decide +kernel
theorem instr_95_external : externalFaults statuteIndex statuteIndexTree instr_95 = [] := by decide +kernel
theorem instr_95_defrefs : defRefFaults instr_95 = [] := by decide +kernel
theorem instr_95_dup_secs : duplicateSectionKeys instr_95 = [] := by decide +kernel
theorem instr_95_dup_subs : duplicateSubPaths instr_95 = [] := by decide +kernel
theorem instr_95_body_gaps : bodySectionGaps instr_95 = [] := by decide +kernel

-- ACT-XXIII-1899: Church of Scotland Kirk Sessions Act, 1899
def instr_96_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_96_defs : List String :=
  []
def instr_96_internalRefs : List InternalRef :=
  []
def instr_96_externalRefs : List (String × String × Nat) :=
  []
def instr_96_defRefs : List (String × String × Nat) :=
  []
def instr_96 : Instr :=
  { code := "ACT-XXIII-1899",
    title := "Church of Scotland Kirk Sessions Act, 1899",
    year := 1899,
    sections := instr_96_sections,
    defs := instr_96_defs,
    internalRefs := instr_96_internalRefs,
    externalRefs := instr_96_externalRefs,
    defRefs := instr_96_defRefs }
theorem instr_96_missing_sec : internalMissingSectionFaults instr_96 = [] := by decide +kernel
theorem instr_96_omitted_sec : internalOmittedSectionFaults instr_96 = [] := by decide +kernel
theorem instr_96_missing_sub : internalMissingSubFaults instr_96 = [] := by decide +kernel
theorem instr_96_omitted_sub : internalOmittedSubFaults instr_96 = [] := by decide +kernel
theorem instr_96_external : externalFaults statuteIndex statuteIndexTree instr_96 = [] := by decide +kernel
theorem instr_96_defrefs : defRefFaults instr_96 = [] := by decide +kernel
theorem instr_96_dup_secs : duplicateSectionKeys instr_96 = [] := by decide +kernel
theorem instr_96_dup_subs : duplicateSubPaths instr_96 = [] := by decide +kernel
theorem instr_96_body_gaps : bodySectionGaps instr_96 = [] := by decide +kernel

-- ORD-LXXIII-1979: Cigarettes (Printing of Warning) Ordinance, 1979
def instr_97_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:cigarette", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:health warning", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:packet", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩]
def instr_97_defs : List String :=
  ["cigarette", "health warning", "packet"]
def instr_97_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 0, "body"⟩, ⟨"body:4", "3", "", 2, 0, "body"⟩, ⟨"body:5", "4", "", 3, 3, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "4", "", 3, 3, "body"⟩]
def instr_97_externalRefs : List (String × String × Nat) :=
  []
def instr_97_defRefs : List (String × String × Nat) :=
  []
def instr_97 : Instr :=
  { code := "ORD-LXXIII-1979",
    title := "Cigarettes (Printing of Warning) Ordinance, 1979",
    year := 1979,
    sections := instr_97_sections,
    defs := instr_97_defs,
    internalRefs := instr_97_internalRefs,
    externalRefs := instr_97_externalRefs,
    defRefs := instr_97_defRefs }
theorem instr_97_missing_sec : internalMissingSectionFaults instr_97 = [] := by decide +kernel
theorem instr_97_omitted_sec : internalOmittedSectionFaults instr_97 = [] := by decide +kernel
theorem instr_97_missing_sub : internalMissingSubFaults instr_97 = [] := by decide +kernel
theorem instr_97_omitted_sub : internalOmittedSubFaults instr_97 = [] := by decide +kernel
theorem instr_97_external : externalFaults statuteIndex statuteIndexTree instr_97 = [] := by decide +kernel
theorem instr_97_defrefs : defRefFaults instr_97 = [] := by decide +kernel
theorem instr_97_dup_secs : duplicateSectionKeys instr_97 = [] := by decide +kernel
theorem instr_97_dup_subs : duplicateSubPaths instr_97 = [] := by decide +kernel
theorem instr_97_body_gaps : bodySectionGaps instr_97 = [] := by decide +kernel

-- ACT-XI-1972: CiviI Commotion Compensation Fund (Repeal) Act, 1972
def instr_98_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "3", .omitted, []⟩]
def instr_98_defs : List String :=
  []
def instr_98_internalRefs : List InternalRef :=
  []
def instr_98_externalRefs : List (String × String × Nat) :=
  [("body:2", "Civil Commotion Compensation Fund Ordinance, 1971", 962)]
def instr_98_defRefs : List (String × String × Nat) :=
  []
def instr_98 : Instr :=
  { code := "ACT-XI-1972",
    title := "CiviI Commotion Compensation Fund (Repeal) Act, 1972",
    year := 1972,
    sections := instr_98_sections,
    defs := instr_98_defs,
    internalRefs := instr_98_internalRefs,
    externalRefs := instr_98_externalRefs,
    defRefs := instr_98_defRefs }
theorem instr_98_missing_sec : internalMissingSectionFaults instr_98 = [] := by decide +kernel
theorem instr_98_omitted_sec : internalOmittedSectionFaults instr_98 = [] := by decide +kernel
theorem instr_98_missing_sub : internalMissingSubFaults instr_98 = [] := by decide +kernel
theorem instr_98_omitted_sub : internalOmittedSubFaults instr_98 = [] := by decide +kernel
theorem instr_98_external : externalFaults statuteIndex statuteIndexTree instr_98 = [("body:2", "Civil Commotion Compensation Fund Ordinance, 1971")] := by decide +kernel
theorem instr_98_defrefs : defRefFaults instr_98 = [] := by decide +kernel
theorem instr_98_dup_secs : duplicateSectionKeys instr_98 = [] := by decide +kernel
theorem instr_98_dup_subs : duplicateSubPaths instr_98 = [] := by decide +kernel
theorem instr_98_body_gaps : bodySectionGaps instr_98 = [] := by decide +kernel

-- ORD-XXXII-1960: Civil Aviation Ordinance, 1960
def instr_99_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:aerodrome", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:aircraft", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:airport", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:air transport service", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:commercial flying", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:export", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:import", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:landing area", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:purposes of civil aviation", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/y", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/e/i", .inForce⟩, ⟨"3/e/ii", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6B", .inForce, []⟩,
   ⟨"body", "6C", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "6D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .repealed, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15A", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩]
def instr_99_defs : List String :=
  ["aerodrome", "aircraft", "airport", "air transport service", "commercial flying", "export", "import", "landing area", "prescribed", "purposes of civil aviation", "rules"]
def instr_99_internalRefs : List InternalRef :=
  [⟨"body:6", "6", "1/c", 5, 3, "body"⟩, ⟨"body:6", "6", "1/d", 5, 4, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6A", "6A", "1/a", 6, 1, "body"⟩, ⟨"body:6A", "6A", "1/b", 6, 2, "body"⟩, ⟨"body:6A", "6A", "1", 6, 0, "body"⟩, ⟨"body:6A", "6A", "1", 6, 0, "body"⟩, ⟨"body:6B", "6A", "1", 6, 0, "body"⟩, ⟨"body:6B", "6", "3/a", 5, 7, "body"⟩, ⟨"body:6B", "6", "3/g", 5, 15, "body"⟩, ⟨"body:6C", "6", "3", 5, 6, "body"⟩, ⟨"body:6D", "6A", "", 6, 11, "body"⟩, ⟨"body:6D", "6A", "1", 6, 0, "body"⟩, ⟨"body:6D", "6D", "1", 9, 0, "body"⟩, ⟨"body:6D", "6D", "2", 9, 1, "body"⟩, ⟨"body:8", "5", "2/i", 4, 10, "body"⟩, ⟨"body:8", "5", "2/j", 4, 11, "body"⟩, ⟨"body:8", "5", "2/k", 4, 12, "body"⟩, ⟨"body:8", "8", "1", 11, 0, "body"⟩, ⟨"body:10", "9", "", 12, 0, "body"⟩, ⟨"body:10", "15", "", 18, 4, "body"⟩, ⟨"body:10", "10", "2", 13, 1, "body"⟩, ⟨"body:12", "12", "2", 15, 1, "body"⟩, ⟨"body:15", "10", "3", 13, 2, "body"⟩, ⟨"body:15", "15", "3", 18, 2, "body"⟩, ⟨"body:17", "5", "2/l", 4, 13, "body"⟩, ⟨"body:17", "5", "2/r", 4, 19, "body"⟩]
def instr_99_externalRefs : List (String × String × Nat) :=
  [("body:1", "ACT-XVII-1927", 447), ("body:6", "ACT-I-1894", 5), ("body:6C", "ACT-V-1908", 165), ("body:9", "ACT-XV-1908", 414), ("body:9", "ACT-XV-1908", 414), ("body:9", "ACT-XV-1908", 414), ("body:9", "ACT-XV-1908", 414), ("body:9", "ACT-XV-1908", 414), ("body:9", "ACT-XV-1908", 414), ("body:9", "ACT-XV-1908", 414), ("body:9", "ACT-XV-1908", 414), ("body:12", "Part VII of the Merchant Shipping Act, 1923", 962), ("body:13", "Patents and Designs Act, 1911", 962), ("body:15", "ACT-V-1898", 164), ("body:15", "ACT-V-1898", 164), ("body:20", "Repealing and Amending Ordinance, 1965", 962)]
def instr_99_defRefs : List (String × String × Nat) :=
  []
def instr_99 : Instr :=
  { code := "ORD-XXXII-1960",
    title := "Civil Aviation Ordinance, 1960",
    year := 1960,
    sections := instr_99_sections,
    defs := instr_99_defs,
    internalRefs := instr_99_internalRefs,
    externalRefs := instr_99_externalRefs,
    defRefs := instr_99_defRefs }
theorem instr_99_missing_sec : internalMissingSectionFaults instr_99 = [] := by decide +kernel
theorem instr_99_omitted_sec : internalOmittedSectionFaults instr_99 = [] := by decide +kernel
theorem instr_99_missing_sub : internalMissingSubFaults instr_99 = [] := by decide +kernel
theorem instr_99_omitted_sub : internalOmittedSubFaults instr_99 = [] := by decide +kernel
theorem instr_99_external : externalFaults statuteIndex statuteIndexTree instr_99 = [("body:12", "Part VII of the Merchant Shipping Act, 1923"), ("body:13", "Patents and Designs Act, 1911"), ("body:20", "Repealing and Amending Ordinance, 1965")] := by decide +kernel
theorem instr_99_defrefs : defRefFaults instr_99 = [] := by decide +kernel
theorem instr_99_dup_secs : duplicateSectionKeys instr_99 = [] := by decide +kernel
theorem instr_99_dup_subs : duplicateSubPaths instr_99 = [] := by decide +kernel
theorem instr_99_body_gaps : bodySectionGaps instr_99 = [] := by decide +kernel

-- ACT-XXXI-1952: Civil Defence Act, 1952
def instr_100_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "1A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:Civil Defence Services", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/e/i", .inForce⟩, ⟨"1/e/ii", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_100_defs : List String :=
  ["Civil Defence Services"]
def instr_100_internalRefs : List InternalRef :=
  [⟨"body:2", "2", "1", 2, 0, "body"⟩, ⟨"body:2", "2", "1", 2, 0, "body"⟩, ⟨"body:2", "2", "3/b", 2, 21, "body"⟩, ⟨"body:6", "7", "", 7, 5, "body"⟩, ⟨"body:6", "7", "", 7, 5, "body"⟩, ⟨"body:6", "6", "3", 6, 13, "body"⟩, ⟨"body:7", "7", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "1", 8, 0, "body"⟩]
def instr_100_externalRefs : List (String × String × Nat) :=
  [("body:6", "the Constitution", 962), ("body:6", "ACT-I-1894", 5), ("body:6", "Government of India Act, 1935", 962), ("body:10", "Civil Defence Ordinance, 1951", 962), ("body:10", "Civil Defence (Special Powers) Ordinance, 1951", 962), ("body:10", "Civil Defence Ordinance, 1951", 962), ("body:10", "Civil Defence Ordinance, 1951", 962)]
def instr_100_defRefs : List (String × String × Nat) :=
  []
def instr_100 : Instr :=
  { code := "ACT-XXXI-1952",
    title := "Civil Defence Act, 1952",
    year := 1952,
    sections := instr_100_sections,
    defs := instr_100_defs,
    internalRefs := instr_100_internalRefs,
    externalRefs := instr_100_externalRefs,
    defRefs := instr_100_defRefs }
theorem instr_100_missing_sec : internalMissingSectionFaults instr_100 = [] := by decide +kernel
theorem instr_100_omitted_sec : internalOmittedSectionFaults instr_100 = [] := by decide +kernel
theorem instr_100_missing_sub : internalMissingSubFaults instr_100 = [] := by decide +kernel
theorem instr_100_omitted_sub : internalOmittedSubFaults instr_100 = [] := by decide +kernel
theorem instr_100_external : externalFaults statuteIndex statuteIndexTree instr_100 = [("body:6", "the Constitution"), ("body:6", "Government of India Act, 1935"), ("body:10", "Civil Defence Ordinance, 1951"), ("body:10", "Civil Defence (Special Powers) Ordinance, 1951"), ("body:10", "Civil Defence Ordinance, 1951"), ("body:10", "Civil Defence Ordinance, 1951")] := by decide +kernel
theorem instr_100_defrefs : defRefFaults instr_100 = [] := by decide +kernel
theorem instr_100_dup_secs : duplicateSectionKeys instr_100 = [] := by decide +kernel
theorem instr_100_dup_subs : duplicateSubPaths instr_100 = [("body:6", "2")] := by decide +kernel
theorem instr_100_body_gaps : bodySectionGaps instr_100 = [] := by decide +kernel

-- ORD-XXVII-1965: Civil Pioneer Force Ordinance, 1965
def instr_101_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Chief Controller", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Controller", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Detachment", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:enrolled person", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:party", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:service in a war area", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Superior Officer", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:unit", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"i", .inForce⟩, ⟨"i/a", .inForce⟩, ⟨"i/b", .inForce⟩, ⟨"i/c", .inForce⟩, ⟨"i/d", .inForce⟩, ⟨"i/e", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"ii/a", .inForce⟩, ⟨"ii/b", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iii/a", .inForce⟩, ⟨"iii/b", .inForce⟩, ⟨"iii/c", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"e/iii", .inForce⟩, ⟨"e/iv", .inForce⟩, ⟨"e/v", .inForce⟩, ⟨"e/vi", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"i/i", .inForce⟩, ⟨"i/ii", .inForce⟩, ⟨"j", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩]
def instr_101_defs : List String :=
  ["Chief Controller", "Controller", "Detachment", "enrolled person", "party", "prescribed", "service in a war area", "Superior Officer", "unit"]
def instr_101_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:4", "3", "", 2, 3, "body"⟩, ⟨"body:8", "7", "", 6, 3, "body"⟩, ⟨"body:12", "12", "a", 11, 0, "body"⟩, ⟨"body:14", "12", "", 11, 13, "body"⟩, ⟨"body:15", "12", "", 11, 13, "body"⟩, ⟨"body:16", "12", "", 11, 13, "body"⟩, ⟨"body:18", "12", "", 11, 13, "body"⟩, ⟨"body:18", "14", "", 13, 3, "body"⟩, ⟨"body:18", "15", "", 14, 4, "body"⟩, ⟨"body:18", "16", "", 15, 0, "body"⟩, ⟨"body:18", "18", "2", 17, 1, "body"⟩, ⟨"body:19", "14", "", 13, 3, "body"⟩, ⟨"body:19", "15", "", 14, 4, "body"⟩, ⟨"body:19", "16", "", 15, 0, "body"⟩, ⟨"body:19", "14", "", 13, 3, "body"⟩, ⟨"body:19", "15", "", 14, 4, "body"⟩, ⟨"body:19", "20", "b", 19, 1, "body"⟩, ⟨"body:19", "19", "d", 18, 3, "body"⟩, ⟨"body:19", "19", "e", 18, 4, "body"⟩, ⟨"body:19", "19", "f", 18, 5, "body"⟩]
def instr_101_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-LIII-1952", 129), ("body:12", "PO-4-1979", 959), ("body:18", "ACT-V-1898", 164), ("body:18", "ACT-V-1898", 164), ("body:18", "ACT-V-1898", 164)]
def instr_101_defRefs : List (String × String × Nat) :=
  []
def instr_101 : Instr :=
  { code := "ORD-XXVII-1965",
    title := "Civil Pioneer Force Ordinance, 1965",
    year := 1965,
    sections := instr_101_sections,
    defs := instr_101_defs,
    internalRefs := instr_101_internalRefs,
    externalRefs := instr_101_externalRefs,
    defRefs := instr_101_defRefs }
theorem instr_101_missing_sec : internalMissingSectionFaults instr_101 = [] := by decide +kernel
theorem instr_101_omitted_sec : internalOmittedSectionFaults instr_101 = [] := by decide +kernel
theorem instr_101_missing_sub : internalMissingSubFaults instr_101 = [] := by decide +kernel
theorem instr_101_omitted_sub : internalOmittedSubFaults instr_101 = [] := by decide +kernel
theorem instr_101_external : externalFaults statuteIndex statuteIndexTree instr_101 = [] := by decide +kernel
theorem instr_101_defrefs : defRefFaults instr_101 = [] := by decide +kernel
theorem instr_101_dup_secs : duplicateSectionKeys instr_101 = [] := by decide +kernel
theorem instr_101_dup_subs : duplicateSubPaths instr_101 = [] := by decide +kernel
theorem instr_101_body_gaps : bodySectionGaps instr_101 = [] := by decide +kernel

-- ORD-II-2001: Civil Servants (Validation of Rules) Ordinance, 2001
def instr_102_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_102_defs : List String :=
  []
def instr_102_internalRefs : List InternalRef :=
  []
def instr_102_externalRefs : List (String × String × Nat) :=
  []
def instr_102_defRefs : List (String × String × Nat) :=
  []
def instr_102 : Instr :=
  { code := "ORD-II-2001",
    title := "Civil Servants (Validation of Rules) Ordinance, 2001",
    year := 2001,
    sections := instr_102_sections,
    defs := instr_102_defs,
    internalRefs := instr_102_internalRefs,
    externalRefs := instr_102_externalRefs,
    defRefs := instr_102_defRefs }
theorem instr_102_missing_sec : internalMissingSectionFaults instr_102 = [] := by decide +kernel
theorem instr_102_omitted_sec : internalOmittedSectionFaults instr_102 = [] := by decide +kernel
theorem instr_102_missing_sub : internalMissingSubFaults instr_102 = [] := by decide +kernel
theorem instr_102_omitted_sub : internalOmittedSubFaults instr_102 = [] := by decide +kernel
theorem instr_102_external : externalFaults statuteIndex statuteIndexTree instr_102 = [] := by decide +kernel
theorem instr_102_defrefs : defRefFaults instr_102 = [] := by decide +kernel
theorem instr_102_dup_secs : duplicateSectionKeys instr_102 = [] := by decide +kernel
theorem instr_102_dup_subs : duplicateSubPaths instr_102 = [] := by decide +kernel
theorem instr_102_body_gaps : bodySectionGaps instr_102 = [] := by decide +kernel

-- ACT-LXXI-1973: Civil Servants Act, 1973
def instr_103_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:ad hoc appointment", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:civil servant", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:initial appointment", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:pay", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:permanent post", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:selection authority", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:temporary post", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩]⟩,
   ⟨"body", "12A", .omitted, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "15A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "23A", .inForce, []⟩,
   ⟨"body", "23B", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩]
def instr_103_defs : List String :=
  ["ad hoc appointment", "civil servant", "initial appointment", "pay", "permanent post", "prescribed", "rules", "selection authority", "temporary post"]
def instr_103_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "3", 2, 2, "body"⟩, ⟨"body:3", "3", "4", 2, 3, "body"⟩, ⟨"body:6", "5", "", 4, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:10A", "10A", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "1", 11, 0, "body"⟩, ⟨"body:11", "11", "2", 11, 5, "body"⟩, ⟨"body:11B", "11B", "1", 13, 0, "body"⟩, ⟨"body:13", "13", "1/i", 16, 1, "body"⟩, ⟨"body:13", "13", "1/i", 16, 1, "body"⟩]
def instr_103_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXV-1934", 550), ("body:2", "ACT-VIII-1923", 244), ("body:3", "Constitution (Eighteenth Amendment) Act, 2010", 962), ("body:3", "Constitution (Eighteenth Amendment) Act, 2010", 962), ("body:3", "Constitution (Eighteenth Amendment) Act, 2010", 962), ("body:14", "ACT-XII-1966", 308), ("body:15A", "ACT-XXXIV-2017", 625), ("body:21", "ACT-II-1969", 37), ("body:23B", "ACT-LXX-1973", 150)]
def instr_103_defRefs : List (String × String × Nat) :=
  []
def instr_103 : Instr :=
  { code := "ACT-LXXI-1973",
    title := "Civil Servants Act, 1973",
    year := 1973,
    sections := instr_103_sections,
    defs := instr_103_defs,
    internalRefs := instr_103_internalRefs,
    externalRefs := instr_103_externalRefs,
    defRefs := instr_103_defRefs }
theorem instr_103_missing_sec : internalMissingSectionFaults instr_103 = [] := by decide +kernel
theorem instr_103_omitted_sec : internalOmittedSectionFaults instr_103 = [] := by decide +kernel
theorem instr_103_missing_sub : internalMissingSubFaults instr_103 = [] := by decide +kernel
theorem instr_103_omitted_sub : internalOmittedSubFaults instr_103 = [] := by decide +kernel
theorem instr_103_external : externalFaults statuteIndex statuteIndexTree instr_103 = [("body:3", "Constitution (Eighteenth Amendment) Act, 2010"), ("body:3", "Constitution (Eighteenth Amendment) Act, 2010"), ("body:3", "Constitution (Eighteenth Amendment) Act, 2010")] := by decide +kernel
theorem instr_103_defrefs : defRefFaults instr_103 = [] := by decide +kernel
theorem instr_103_dup_secs : duplicateSectionKeys instr_103 = [] := by decide +kernel
theorem instr_103_dup_subs : duplicateSubPaths instr_103 = [] := by decide +kernel
theorem instr_103_body_gaps : bodySectionGaps instr_103 = [] := by decide +kernel

-- ACT-XXI-1965: Civil Services (Qualification for appointment as High Court Judge) Act, 1965
def instr_104_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"b", .inForce⟩]⟩]
def instr_104_defs : List String :=
  []
def instr_104_internalRefs : List InternalRef :=
  []
def instr_104_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962)]
def instr_104_defRefs : List (String × String × Nat) :=
  []
def instr_104 : Instr :=
  { code := "ACT-XXI-1965",
    title := "Civil Services (Qualification for appointment as High Court Judge) Act, 1965",
    year := 1965,
    sections := instr_104_sections,
    defs := instr_104_defs,
    internalRefs := instr_104_internalRefs,
    externalRefs := instr_104_externalRefs,
    defRefs := instr_104_defRefs }
theorem instr_104_missing_sec : internalMissingSectionFaults instr_104 = [] := by decide +kernel
theorem instr_104_omitted_sec : internalOmittedSectionFaults instr_104 = [] := by decide +kernel
theorem instr_104_missing_sub : internalMissingSubFaults instr_104 = [] := by decide +kernel
theorem instr_104_omitted_sub : internalOmittedSubFaults instr_104 = [] := by decide +kernel
theorem instr_104_external : externalFaults statuteIndex statuteIndexTree instr_104 = [("body:2", "the Constitution")] := by decide +kernel
theorem instr_104_defrefs : defRefFaults instr_104 = [] := by decide +kernel
theorem instr_104_dup_secs : duplicateSectionKeys instr_104 = [] := by decide +kernel
theorem instr_104_dup_subs : duplicateSubPaths instr_104 = [] := by decide +kernel
theorem instr_104_body_gaps : bodySectionGaps instr_104 = [] := by decide +kernel

-- ORD-L-1959: Claims for Maintenance (Recovery Abroad) Ordinance, 1959
def instr_105_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Contracting Party", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Convention", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩]
def instr_105_defs : List String :=
  ["Contracting Party", "Convention"]
def instr_105_internalRefs : List InternalRef :=
  []
def instr_105_externalRefs : List (String × String × Nat) :=
  []
def instr_105_defRefs : List (String × String × Nat) :=
  []
def instr_105 : Instr :=
  { code := "ORD-L-1959",
    title := "Claims for Maintenance (Recovery Abroad) Ordinance, 1959",
    year := 1959,
    sections := instr_105_sections,
    defs := instr_105_defs,
    internalRefs := instr_105_internalRefs,
    externalRefs := instr_105_externalRefs,
    defRefs := instr_105_defRefs }
theorem instr_105_missing_sec : internalMissingSectionFaults instr_105 = [] := by decide +kernel
theorem instr_105_omitted_sec : internalOmittedSectionFaults instr_105 = [] := by decide +kernel
theorem instr_105_missing_sub : internalMissingSubFaults instr_105 = [] := by decide +kernel
theorem instr_105_omitted_sub : internalOmittedSubFaults instr_105 = [] := by decide +kernel
theorem instr_105_external : externalFaults statuteIndex statuteIndexTree instr_105 = [] := by decide +kernel
theorem instr_105_defrefs : defRefFaults instr_105 = [] := by decide +kernel
theorem instr_105_dup_secs : duplicateSectionKeys instr_105 = ["sch1:1", "sch1:2", "sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:1", "sch1:2", "sch1:3", "sch1:1", "sch1:2", "sch1:3", "sch1:1", "sch1:2", "sch1:3", "sch1:1", "sch1:2", "sch1:3", "sch1:1", "sch1:2", "sch1:3", "sch1:1", "sch1:2", "sch1:1", "sch1:2", "sch1:1", "sch1:2", "sch1:1"] := by decide +kernel
theorem instr_105_dup_subs : duplicateSubPaths instr_105 = [] := by decide +kernel
theorem instr_105_body_gaps : bodySectionGaps instr_105 = [] := by decide +kernel

-- ACT-II-1912: Co-operative Societies Act, 1912
def instr_106_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:committee", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/l/i", .inForce⟩, ⟨"1/l/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .repealed, []⟩]
def instr_106_defs : List String :=
  ["committee"]
def instr_106_internalRefs : List InternalRef :=
  [⟨"body:8", "6", "1", 5, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:21", "20", "", 19, 0, "body"⟩, ⟨"body:31", "29", "", 28, 4, "body"⟩, ⟨"body:31", "30", "", 29, 0, "body"⟩, ⟨"body:37", "35", "", 34, 2, "body"⟩, ⟨"body:37", "36", "", 35, 5, "body"⟩, ⟨"body:38", "37", "", 36, 0, "body"⟩, ⟨"body:39", "35", "", 34, 2, "body"⟩, ⟨"body:39", "36", "", 35, 5, "body"⟩, ⟨"body:39", "39", "1", 38, 0, "body"⟩, ⟨"body:41", "39", "", 38, 6, "body"⟩, ⟨"body:41", "40", "", 39, 0, "body"⟩, ⟨"body:42", "39", "", 38, 6, "body"⟩, ⟨"body:42", "40", "", 39, 0, "body"⟩, ⟨"body:42", "42", "1", 41, 0, "body"⟩, ⟨"body:43", "5", "", 4, 2, "body"⟩, ⟨"body:43", "39", "", 38, 6, "body"⟩, ⟨"body:43", "42", "", 41, 13, "body"⟩, ⟨"body:44", "37", "", 36, 0, "body"⟩, ⟨"body:44", "44", "1", 43, 0, "body"⟩]
def instr_106_externalRefs : List (String × String × Nat) :=
  [("body:21", "ACT-V-1920", 169), ("body:27", "ACT-XVI-1908", 433), ("body:32", "ACT-II-1882", 23), ("body:34", "ACT-VI-1890", 193), ("body:42", "ACT-V-1908", 165), ("body:48", "Companies Act, 1913", 962), ("body:49", "Co-operative Credit Societies Act, 1904", 962)]
def instr_106_defRefs : List (String × String × Nat) :=
  []
def instr_106 : Instr :=
  { code := "ACT-II-1912",
    title := "Co-operative Societies Act, 1912",
    year := 1912,
    sections := instr_106_sections,
    defs := instr_106_defs,
    internalRefs := instr_106_internalRefs,
    externalRefs := instr_106_externalRefs,
    defRefs := instr_106_defRefs }
theorem instr_106_missing_sec : internalMissingSectionFaults instr_106 = [] := by decide +kernel
theorem instr_106_omitted_sec : internalOmittedSectionFaults instr_106 = [] := by decide +kernel
theorem instr_106_missing_sub : internalMissingSubFaults instr_106 = [] := by decide +kernel
theorem instr_106_omitted_sub : internalOmittedSubFaults instr_106 = [] := by decide +kernel
theorem instr_106_external : externalFaults statuteIndex statuteIndexTree instr_106 = [("body:48", "Companies Act, 1913"), ("body:49", "Co-operative Credit Societies Act, 1904")] := by decide +kernel
theorem instr_106_defrefs : defRefFaults instr_106 = [] := by decide +kernel
theorem instr_106_dup_secs : duplicateSectionKeys instr_106 = [] := by decide +kernel
theorem instr_106_dup_subs : duplicateSubPaths instr_106 = [] := by decide +kernel
theorem instr_106_body_gaps : bodySectionGaps instr_106 = [] := by decide +kernel

-- ORD-XXXIX-1960: Coal Mines (Fixation of Rates of Wages) Ordinance, 1960
def instr_107_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:coal mine", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:owner", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩]
def instr_107_defs : List String :=
  ["coal mine", "owner"]
def instr_107_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "", 2, 2, "body"⟩]
def instr_107_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1936", 84), ("body:3", "ACT-VIII-1967", 247), ("body:6", "ACT-IV-1936", 84), ("body:6", "ORD-VI-1968", 755), ("body:6", "Industrial Relations Ordinance, 1969", 962)]
def instr_107_defRefs : List (String × String × Nat) :=
  []
def instr_107 : Instr :=
  { code := "ORD-XXXIX-1960",
    title := "Coal Mines (Fixation of Rates of Wages) Ordinance, 1960",
    year := 1960,
    sections := instr_107_sections,
    defs := instr_107_defs,
    internalRefs := instr_107_internalRefs,
    externalRefs := instr_107_externalRefs,
    defRefs := instr_107_defRefs }
theorem instr_107_missing_sec : internalMissingSectionFaults instr_107 = [] := by decide +kernel
theorem instr_107_omitted_sec : internalOmittedSectionFaults instr_107 = [] := by decide +kernel
theorem instr_107_missing_sub : internalMissingSubFaults instr_107 = [] := by decide +kernel
theorem instr_107_omitted_sub : internalOmittedSubFaults instr_107 = [] := by decide +kernel
theorem instr_107_external : externalFaults statuteIndex statuteIndexTree instr_107 = [("body:6", "Industrial Relations Ordinance, 1969")] := by decide +kernel
theorem instr_107_defrefs : defRefFaults instr_107 = [] := by decide +kernel
theorem instr_107_dup_secs : duplicateSectionKeys instr_107 = [] := by decide +kernel
theorem instr_107_dup_subs : duplicateSubPaths instr_107 = [] := by decide +kernel
theorem instr_107_body_gaps : bodySectionGaps instr_107 = [] := by decide +kernel

-- ACT-X-1944: Coconut Committee Act, 1944
def instr_108_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Collector", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:mill", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩]⟩,
   ⟨"body", "4", .omitted, []⟩,
   ⟨"body", "5", .omitted, []⟩,
   ⟨"body", "6", .omitted, []⟩,
   ⟨"body", "7", .omitted, []⟩,
   ⟨"body", "8", .omitted, []⟩,
   ⟨"body", "9", .omitted, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "15", .omitted, []⟩,
   ⟨"body", "16", .omitted, []⟩,
   ⟨"body", "17", .omitted, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "18A", .inForce, []⟩,
   ⟨"body", "19", .omitted, []⟩,
   ⟨"body", "20", .inForce, []⟩]
def instr_108_defs : List String :=
  ["Collector", "mill", "prescribed"]
def instr_108_internalRefs : List InternalRef :=
  [⟨"body:11", "10", "", 9, 3, "body"⟩, ⟨"body:11", "3", "", 2, 2, "body"⟩, ⟨"body:11", "10", "1", 9, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:12", "11", "", 10, 4, "body"⟩, ⟨"body:12", "11", "", 10, 4, "body"⟩, ⟨"body:18A", "18", "", 17, 1, "body"⟩, ⟨"body:20", "18", "", 17, 1, "body"⟩]
def instr_108_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXV-1934", 550)]
def instr_108_defRefs : List (String × String × Nat) :=
  []
def instr_108 : Instr :=
  { code := "ACT-X-1944",
    title := "Coconut Committee Act, 1944",
    year := 1944,
    sections := instr_108_sections,
    defs := instr_108_defs,
    internalRefs := instr_108_internalRefs,
    externalRefs := instr_108_externalRefs,
    defRefs := instr_108_defRefs }
theorem instr_108_missing_sec : internalMissingSectionFaults instr_108 = [] := by decide +kernel
theorem instr_108_omitted_sec : internalOmittedSectionFaults instr_108 = [] := by decide +kernel
theorem instr_108_missing_sub : internalMissingSubFaults instr_108 = [] := by decide +kernel
theorem instr_108_omitted_sub : internalOmittedSubFaults instr_108 = [] := by decide +kernel
theorem instr_108_external : externalFaults statuteIndex statuteIndexTree instr_108 = [] := by decide +kernel
theorem instr_108_defrefs : defRefFaults instr_108 = [] := by decide +kernel
theorem instr_108_dup_secs : duplicateSectionKeys instr_108 = [] := by decide +kernel
theorem instr_108_dup_subs : duplicateSubPaths instr_108 = [] := by decide +kernel
theorem instr_108_body_gaps : bodySectionGaps instr_108 = [] := by decide +kernel

end PkLaw.Gen
