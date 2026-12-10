-- shard-weight: 79895 heavy=false
-- Generated shard pk-acts-20 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-L-2023, ACT-XLV-2023, ORD-XLIX-1979, ACT-XXXVI-1952, ORD-XX-1965, ACT-XXXIX-1952, ORD-XVII-1965, ACT-I-1992, ORD-V-1947, ACT-XIII-1992, ORD-XLIII-1959, ACT-XXXII-1973, ACT-II-1951, ACT-XLIX-2023, ORD-XXX-1982, ACT-X-2017, ACT-XVIII-1973, ACT-III-1906, ORD-XX-1962, ACT-IX-2017, ACT-XIV-2017, ORD-IX-1983, ACT-I-2007, ACT-XXX-1973, ACT-XL-1958, ACT-XXIX-1950, ORD-XIII-2002, ACT-V-1976, ACT-XXXIV-1997, ACT-LIII-1952, ACT-XXXV-1997, ACT-XLIII-2023, ORD-XLIV-1960, ACT-XI-2023, ACT-VIII-2016, ACT-LXXXI-1976, ORD-LII-1984, ACT-XXVIII-1974, ACT-LII-2026, ACT-III-2008, ACT-VIII-2010, ORD-X-2000, ACT-X-2011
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

-- ACT-L-2023: Pakistan Air Safety Investigation Act, 2023
def instr_580_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:accident", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:accredited representative", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Act", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:advisor", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:aircraft", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Aviation undertaking", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Bureau", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Convention", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Federal Investigation Agency", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:incident", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:information", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:investigation", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:investigator", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Minister", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:operator", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Secretary", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:serious incident", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:State", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩]
def instr_580_sections_1 : List Section :=
  [⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩]
def instr_580_sections : List Section :=
  instr_580_sections_0 ++ (instr_580_sections_1)
def instr_580_defs : List String :=
  ["accident", "accredited representative", "Act", "advisor", "aircraft", "Authority", "Aviation undertaking", "Bureau", "Convention", "Director", "Federal Investigation Agency", "incident", "information", "investigation", "investigator", "Minister", "operator", "rules", "Secretary", "serious incident", "State"]
def instr_580_internalRefs : List InternalRef :=
  [⟨"body:1", "1", "2/b", 0, 3, "body"⟩, ⟨"body:1", "1", "2/c", 0, 4, "body"⟩, ⟨"body:2", "3", "", 2, 11, "body"⟩, ⟨"body:4", "11", "", 10, 6, "body"⟩, ⟨"body:5", "5", "1/b", 4, 2, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "2", 4, 8, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:13", "13", "2", 12, 1, "body"⟩, ⟨"body:13", "13", "2", 12, 1, "body"⟩, ⟨"body:13", "13", "5", 12, 12, "body"⟩, ⟨"body:14", "13", "", 12, 14, "body"⟩, ⟨"body:15", "15", "6/a", 14, 6, "body"⟩, ⟨"body:16", "15", "", 14, 8, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:24", "20", "", 19, 3, "body"⟩, ⟨"body:25", "13", "", 12, 14, "body"⟩, ⟨"body:27", "27", "1", 26, 0, "body"⟩, ⟨"body:30", "21", "", 20, 0, "body"⟩, ⟨"body:30", "23", "", 22, 0, "body"⟩, ⟨"body:30", "24", "", 23, 0, "body"⟩, ⟨"body:30", "26", "", 25, 0, "body"⟩, ⟨"body:31", "31", "2", 30, 1, "body"⟩, ⟨"body:32", "32", "1", 31, 0, "body"⟩, ⟨"body:32", "32", "1", 31, 0, "body"⟩, ⟨"body:34", "32", "", 31, 4, "body"⟩, ⟨"body:34", "34", "2", 33, 2, "body"⟩, ⟨"body:38", "38", "1", 37, 0, "body"⟩]
def instr_580_externalRefs : List (String × String × Nat) :=
  [("body:2", "Pakistan Civil Aviation Ordinance, 1982", 962), ("body:2", "ACT-VIII-1975", 248), ("body:30", "ACT-V-1898", 164), ("body:43", "ORD-XXXII-1960", 915)]
def instr_580_defRefs : List (String × String × Nat) :=
  []
def instr_580 : Instr :=
  { code := "ACT-L-2023",
    title := "Pakistan Air Safety Investigation Act, 2023",
    year := 2023,
    sections := instr_580_sections,
    defs := instr_580_defs,
    internalRefs := instr_580_internalRefs,
    externalRefs := instr_580_externalRefs,
    defRefs := instr_580_defRefs }
theorem instr_580_missing_sec : internalMissingSectionFaults instr_580 = [] := by decide +kernel
theorem instr_580_omitted_sec : internalOmittedSectionFaults instr_580 = [] := by decide +kernel
theorem instr_580_missing_sub : internalMissingSubFaults instr_580 = [] := by decide +kernel
theorem instr_580_omitted_sub : internalOmittedSubFaults instr_580 = [] := by decide +kernel
theorem instr_580_external : externalFaults statuteIndex statuteIndexTree instr_580 = [("body:2", "Pakistan Civil Aviation Ordinance, 1982")] := by decide +kernel
theorem instr_580_defrefs : defRefFaults instr_580 = [] := by decide +kernel
theorem instr_580_dup_secs : duplicateSectionKeys instr_580 = [] := by decide +kernel
def instr_580_dup_subs_expected_0 : List (String × String) := []
theorem instr_580_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_580_sections_0, [], [], [], []⟩ = instr_580_dup_subs_expected_0 := by decide +kernel
def instr_580_dup_subs_expected_1 : List (String × String) := []
theorem instr_580_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_580_sections_1, [], [], [], []⟩ = instr_580_dup_subs_expected_1 := by decide +kernel
theorem instr_580_dup_subs : duplicateSubPaths instr_580 = instr_580_dup_subs_expected_0 ++ (instr_580_dup_subs_expected_1) := ((splitDupSub instr_580_sections_0 (instr_580_sections_1)).trans (appEq instr_580_dup_subs_0 instr_580_dup_subs_1))
theorem instr_580_body_gaps : bodySectionGaps instr_580 = [] := by decide +kernel

-- ACT-XLV-2023: Pakistan Airports Authority Act, 2023
def instr_581_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Act", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:aircraft", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:air navigation services", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:airport", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:airport manager", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Airport Order", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Airport Security Force", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:authorized officer", .inForce⟩, ⟨"i/i", .inForce⟩, ⟨"i/ii", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:Collector", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:Director General", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:Federal Government", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:member of a committee", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:meteorological services", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:Minister", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:Pakistan Civil Aviation Authority", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"def:Prime Minister", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:private Member", .inForce⟩, ⟨"1/w", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/y", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"1/z", .inForce⟩, ⟨"def:Secretary", .inForce⟩, ⟨"1/aa", .inForce⟩, ⟨"def:Secretary of the Board", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/ca", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"5/g", .inForce⟩, ⟨"5/h", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .omitted⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/k", .inForce⟩, ⟨"3/l", .inForce⟩, ⟨"3/m", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "17A", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩]
def instr_581_sections_1 : List Section :=
  [⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"9/c", .inForce⟩, ⟨"9/d", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, []⟩,
   ⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/in", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, []⟩,
   ⟨"body", "69", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "9", .inForce, []⟩,
   ⟨"sch1", "10", .inForce, []⟩]
def instr_581_sections : List Section :=
  instr_581_sections_0 ++ (instr_581_sections_1)
def instr_581_defs : List String :=
  ["Act", "aircraft", "air navigation services", "airport", "airport manager", "Airport Order", "Airport Security Force", "Authority", "authorized officer", "Board", "Chairperson", "Collector", "Director General", "Federal Government", "member", "member of a committee", "meteorological services", "Minister", "Pakistan Civil Aviation Authority", "prescribed", "Prime Minister", "private Member", "regulations", "rules", "Schedule", "Secretary", "Secretary of the Board"]
def instr_581_internalRefs : List InternalRef :=
  [⟨"body:2", "68", "", 68, 0, "body"⟩, ⟨"body:2", "6", "1/g", 5, 8, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:6", "6", "5", 5, 12, "body"⟩, ⟨"body:6", "6", "5", 5, 12, "body"⟩, ⟨"body:6", "6", "6", 5, 21, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:13", "65", "", 65, 2, "body"⟩, ⟨"body:15", "34", "", 34, 3, "body"⟩, ⟨"body:15", "9", "3", 8, 8, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:17A", "17A", "4", 17, 7, "body"⟩, ⟨"body:18", "18", "1", 18, 0, "body"⟩, ⟨"body:18", "18", "3", 18, 2, "body"⟩, ⟨"body:21", "21", "2", 21, 1, "body"⟩, ⟨"body:23", "23", "1", 23, 0, "body"⟩, ⟨"body:23", "23", "1", 23, 0, "body"⟩, ⟨"body:24", "24", "4", 24, 3, "body"⟩, ⟨"body:24", "24", "11", 24, 16, "body"⟩, ⟨"body:25", "25", "3/a", 25, 13, "body"⟩, ⟨"body:25", "25", "3/b", 25, 14, "body"⟩, ⟨"body:25", "25", "3/c", 25, 15, "body"⟩, ⟨"body:25", "25", "3", 25, 12, "body"⟩, ⟨"body:40", "40", "1", 40, 0, "body"⟩, ⟨"body:41", "41", "1", 41, 0, "body"⟩, ⟨"body:42", "42", "1", 42, 0, "body"⟩, ⟨"body:47", "47", "2", 47, 3, "body"⟩, ⟨"body:48", "48", "1", 48, 0, "body"⟩, ⟨"body:49", "39", "", 39, 2, "body"⟩, ⟨"body:49", "43", "", 43, 2, "body"⟩, ⟨"body:49", "40", "", 40, 3, "body"⟩, ⟨"body:49", "41", "", 41, 2, "body"⟩, ⟨"body:49", "42", "", 42, 5, "body"⟩, ⟨"body:50", "39", "", 39, 2, "body"⟩, ⟨"body:51", "39", "", 39, 2, "body"⟩, ⟨"body:52", "52", "2", 52, 3, "body"⟩, ⟨"body:53", "53", "2", 53, 1, "body"⟩, ⟨"body:54", "59", "", 59, 0, "body"⟩, ⟨"body:54", "60", "", 60, 5, "body"⟩, ⟨"body:61", "61", "1", 61, 0, "body"⟩, ⟨"body:62", "59", "", 59, 0, "body"⟩, ⟨"body:62", "60", "", 60, 5, "body"⟩, ⟨"body:63", "63", "1", 63, 0, "body"⟩, ⟨"body:69", "69", "1", 69, 0, "body"⟩, ⟨"body:71", "71", "1", 71, 0, "body"⟩]
def instr_581_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-LXXVII-1975", 156), ("body:2", "Civil Aviation Ordinance, 1982", 962), ("body:17", "ACT-XLV-1860", 399), ("body:21", "ACT-I-1894", 5), ("body:24", "ACT-V-1908", 165), ("body:24", "ACT-V-1908", 165), ("body:24", "ACT-XLV-1860", 399), ("body:24", "ACT-XLV-1860", 399), ("body:24", "ACT-XLV-1860", 399), ("body:24", "ACT-V-1898", 164), ("body:38", "Income Tax Act, 2001", 962), ("body:53", "Part XII of the Merchant Shipping Ordinance, 2001", 962), ("body:56", "ACT-X-2012", 273), ("body:64", "ACT-VIII-1975", 248), ("body:71", "ACT-LXXVII-1975", 156), ("body:72", "ACT-XLIX-2023", 397), ("body:72", "ORD-XXXII-1960", 915), ("body:72", "ORD-XXX-1982", 905)]
def instr_581_defRefs : List (String × String × Nat) :=
  []
def instr_581 : Instr :=
  { code := "ACT-XLV-2023",
    title := "Pakistan Airports Authority Act, 2023",
    year := 2023,
    sections := instr_581_sections,
    defs := instr_581_defs,
    internalRefs := instr_581_internalRefs,
    externalRefs := instr_581_externalRefs,
    defRefs := instr_581_defRefs }
theorem instr_581_missing_sec : internalMissingSectionFaults instr_581 = [] := by decide +kernel
theorem instr_581_omitted_sec : internalOmittedSectionFaults instr_581 = [] := by decide +kernel
theorem instr_581_missing_sub : internalMissingSubFaults instr_581 = [] := by decide +kernel
theorem instr_581_omitted_sub : internalOmittedSubFaults instr_581 = [] := by decide +kernel
theorem instr_581_external : externalFaults statuteIndex statuteIndexTree instr_581 = [("body:2", "Civil Aviation Ordinance, 1982"), ("body:38", "Income Tax Act, 2001"), ("body:53", "Part XII of the Merchant Shipping Ordinance, 2001")] := by decide +kernel
theorem instr_581_defrefs : defRefFaults instr_581 = [] := by decide +kernel
theorem instr_581_dup_secs : duplicateSectionKeys instr_581 = [] := by decide +kernel
def instr_581_dup_subs_expected_0 : List (String × String) := []
theorem instr_581_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_581_sections_0, [], [], [], []⟩ = instr_581_dup_subs_expected_0 := by decide +kernel
def instr_581_dup_subs_expected_1 : List (String × String) := [("body:67", "2/e")]
theorem instr_581_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_581_sections_1, [], [], [], []⟩ = instr_581_dup_subs_expected_1 := by decide +kernel
theorem instr_581_dup_subs : duplicateSubPaths instr_581 = instr_581_dup_subs_expected_0 ++ (instr_581_dup_subs_expected_1) := ((splitDupSub instr_581_sections_0 (instr_581_sections_1)).trans (appEq instr_581_dup_subs_0 instr_581_dup_subs_1))
theorem instr_581_body_gaps : bodySectionGaps instr_581 = [] := by decide +kernel

-- ORD-XLIX-1979: Pakistan Animal Quarantine (Import and Export of Animals and Animal Products) Ordinance, 1979
def instr_582_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:animal", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"a/v", .inForce⟩, ⟨"a/vi", .inForce⟩, ⟨"a/vii", .inForce⟩, ⟨"a/viii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:animal product", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:carcase", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:diseased", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:fodder", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:health certificate", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:litter", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:points of exit", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:quarantine", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Quarantine Officer", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩]⟩,
   ⟨"body", "15", .omitted, []⟩]
def instr_582_defs : List String :=
  ["animal", "animal product", "carcase", "diseased", "fodder", "health certificate", "litter", "prescribed", "points of exit", "quarantine", "Quarantine Officer", "rules"]
def instr_582_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "", 2, 7, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩]
def instr_582_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-IV-1969", 87), ("body:8", "ACT-IV-1969", 87)]
def instr_582_defRefs : List (String × String × Nat) :=
  []
def instr_582 : Instr :=
  { code := "ORD-XLIX-1979",
    title := "Pakistan Animal Quarantine (Import and Export of Animals and Animal Products) Ordinance, 1979",
    year := 1979,
    sections := instr_582_sections,
    defs := instr_582_defs,
    internalRefs := instr_582_internalRefs,
    externalRefs := instr_582_externalRefs,
    defRefs := instr_582_defRefs }
theorem instr_582_missing_sec : internalMissingSectionFaults instr_582 = [] := by decide +kernel
theorem instr_582_omitted_sec : internalOmittedSectionFaults instr_582 = [] := by decide +kernel
theorem instr_582_missing_sub : internalMissingSubFaults instr_582 = [] := by decide +kernel
theorem instr_582_omitted_sub : internalOmittedSubFaults instr_582 = [] := by decide +kernel
theorem instr_582_external : externalFaults statuteIndex statuteIndexTree instr_582 = [] := by decide +kernel
theorem instr_582_defrefs : defRefFaults instr_582 = [] := by decide +kernel
theorem instr_582_dup_secs : duplicateSectionKeys instr_582 = [] := by decide +kernel
theorem instr_582_dup_subs : duplicateSubPaths instr_582 = [] := by decide +kernel
theorem instr_582_body_gaps : bodySectionGaps instr_582 = [] := by decide +kernel

-- ACT-XXXVI-1952: Pakistan Armed Forces Nursing Service Act, 1952
def instr_583_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:regulations", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩]
def instr_583_defs : List String :=
  ["prescribed", "regulations"]
def instr_583_internalRefs : List InternalRef :=
  [⟨"body:6", "5", "", 4, 0, "body"⟩, ⟨"body:8", "4", "", 3, 0, "body"⟩]
def instr_583_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-XXXIX-1952", 632), ("body:4", "ACT-VI-1953", 199), ("body:4", "ORD-XXXV-1961", 933), ("body:9", "ACT-XXXIX-1952", 632), ("body:9", "ACT-VI-1953", 199), ("body:9", "ORD-XXXV-1961", 933)]
def instr_583_defRefs : List (String × String × Nat) :=
  []
def instr_583 : Instr :=
  { code := "ACT-XXXVI-1952",
    title := "Pakistan Armed Forces Nursing Service Act, 1952",
    year := 1952,
    sections := instr_583_sections,
    defs := instr_583_defs,
    internalRefs := instr_583_internalRefs,
    externalRefs := instr_583_externalRefs,
    defRefs := instr_583_defRefs }
theorem instr_583_missing_sec : internalMissingSectionFaults instr_583 = [] := by decide +kernel
theorem instr_583_omitted_sec : internalOmittedSectionFaults instr_583 = [] := by decide +kernel
theorem instr_583_missing_sub : internalMissingSubFaults instr_583 = [] := by decide +kernel
theorem instr_583_omitted_sub : internalOmittedSubFaults instr_583 = [] := by decide +kernel
theorem instr_583_external : externalFaults statuteIndex statuteIndexTree instr_583 = [] := by decide +kernel
theorem instr_583_defrefs : defRefFaults instr_583 = [] := by decide +kernel
theorem instr_583_dup_secs : duplicateSectionKeys instr_583 = [] := by decide +kernel
theorem instr_583_dup_subs : duplicateSubPaths instr_583 = [] := by decide +kernel
theorem instr_583_body_gaps : bodySectionGaps instr_583 = [] := by decide +kernel

-- ORD-XX-1965: Pakistan Arms Ordinance, 1965
def instr_584_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:ammunition", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/a/v", .inForce⟩, ⟨"1/a/vi", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:arms", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:cannon", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/c/iv", .inForce⟩, ⟨"1/c/v", .inForce⟩, ⟨"1/c/vi", .inForce⟩, ⟨"1/c/vii", .inForce⟩, ⟨"1/c/viii", .inForce⟩, ⟨"1/c/ix", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/dd", .inForce⟩, ⟨"def:flick-knife", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:licence", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:military stores", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b/ii", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "11A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "11B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"a", .omitted⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "14A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩]
def instr_584_defs : List String :=
  ["ammunition", "arms", "cannon", "Government", "flick-knife", "licence", "military stores", "rules"]
def instr_584_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1/a", 2, 1, "body"⟩, ⟨"body:3", "3", "1/b", 2, 9, "body"⟩, ⟨"body:3", "3", "1/c", 2, 14, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "2", 7, 1, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "2", 9, 2, "body"⟩, ⟨"body:10", "10", "3", 9, 6, "body"⟩, ⟨"body:11", "4", "", 3, 2, "body"⟩, ⟨"body:11A", "11", "", 10, 7, "body"⟩, ⟨"body:11A", "11A", "1", 11, 0, "body"⟩, ⟨"body:11B", "11B", "1", 12, 0, "body"⟩, ⟨"body:11B", "11B", "1", 12, 0, "body"⟩, ⟨"body:12", "12", "1/a", 13, 1, "body"⟩, ⟨"body:13", "4", "", 3, 2, "body"⟩, ⟨"body:13", "5", "", 4, 1, "body"⟩, ⟨"body:13", "8", "", 7, 3, "body"⟩, ⟨"body:13", "11", "", 10, 7, "body"⟩, ⟨"body:13", "4", "", 3, 2, "body"⟩, ⟨"body:13", "4", "", 3, 2, "body"⟩, ⟨"body:13", "5", "", 4, 1, "body"⟩, ⟨"body:13", "8", "", 7, 3, "body"⟩, ⟨"body:13", "9", "", 8, 0, "body"⟩, ⟨"body:13", "10", "", 9, 12, "body"⟩, ⟨"body:13", "11", "d", 10, 3, "body"⟩, ⟨"body:13", "11", "f", 10, 5, "body"⟩, ⟨"body:13", "11B", "", 12, 5, "body"⟩, ⟨"body:14", "4", "", 3, 2, "body"⟩, ⟨"body:14", "5", "", 4, 1, "body"⟩, ⟨"body:14", "9", "", 8, 0, "body"⟩, ⟨"body:14", "21", "", 23, 2, "body"⟩, ⟨"body:14", "21", "", 23, 2, "body"⟩, ⟨"body:14A", "14A", "1", 16, 0, "body"⟩, ⟨"body:15", "14", "", 15, 5, "body"⟩, ⟨"body:16", "4", "2", 3, 1, "body"⟩, ⟨"body:18", "23", "", 25, 2, "body"⟩, ⟨"body:19", "26", "", 28, 2, "body"⟩]
def instr_584_externalRefs : List (String × String × Nat) :=
  [("body:11A", "Pakistan Arms (Amendment) Act, 2021", 962), ("body:14A", "ACT-V-1898", 164), ("body:14A", "Pakistan Arms (Amendment) Ordinance, 1976", 962), ("body:24", "ACT-V-1898", 164), ("body:29", "ACT-XI-1878", 280)]
def instr_584_defRefs : List (String × String × Nat) :=
  []
def instr_584 : Instr :=
  { code := "ORD-XX-1965",
    title := "Pakistan Arms Ordinance, 1965",
    year := 1965,
    sections := instr_584_sections,
    defs := instr_584_defs,
    internalRefs := instr_584_internalRefs,
    externalRefs := instr_584_externalRefs,
    defRefs := instr_584_defRefs }
theorem instr_584_missing_sec : internalMissingSectionFaults instr_584 = [] := by decide +kernel
theorem instr_584_omitted_sec : internalOmittedSectionFaults instr_584 = [] := by decide +kernel
theorem instr_584_missing_sub : internalMissingSubFaults instr_584 = [] := by decide +kernel
theorem instr_584_omitted_sub : internalOmittedSubFaults instr_584 = [] := by decide +kernel
theorem instr_584_external : externalFaults statuteIndex statuteIndexTree instr_584 = [("body:11A", "Pakistan Arms (Amendment) Act, 2021"), ("body:14A", "Pakistan Arms (Amendment) Ordinance, 1976")] := by decide +kernel
theorem instr_584_defrefs : defRefFaults instr_584 = [] := by decide +kernel
theorem instr_584_dup_secs : duplicateSectionKeys instr_584 = [] := by decide +kernel
theorem instr_584_dup_subs : duplicateSubPaths instr_584 = [("body:3", "1/b/iii"), ("body:13", "a"), ("body:13", "b"), ("body:14", "a"), ("body:14", "b"), ("body:16", "a"), ("body:16", "b")] := by decide +kernel
theorem instr_584_body_gaps : bodySectionGaps instr_584 = [] := by decide +kernel

-- ACT-XXXIX-1952: Pakistan Army Act, 1952
def instr_585_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "1A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/bb", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2A", .inForce, []⟩,
   ⟨"body", "2B", .inForce, []⟩,
   ⟨"body", "2C", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"def:affiliated entities", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .omitted⟩, ⟨"3", .inForce⟩, ⟨"def:Civil offence", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:Commanding Officer", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"def:convening authority", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:corps", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:Court martial", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:Criminal Court", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:enemy", .inForce⟩, ⟨"8A", .inForce⟩, ⟨"def:Islamic law", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:junior commissioned officer", .inForce⟩, ⟨"9A", .inForce⟩, ⟨"def:military custody", .inForce⟩, ⟨"9B", .inForce⟩, ⟨"def:military reward", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:non-commissioned officer", .inForce⟩, ⟨"11", .inForce⟩, ⟨"def:offence", .inForce⟩, ⟨"12", .inForce⟩, ⟨"def:officer", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"def:warrant officer", .inForce⟩, ⟨"17", .inForce⟩]⟩,
   ⟨"body", "8A", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8B", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8C", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "8D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8E", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8F", .inForce, []⟩,
   ⟨"body", "8G", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "9A", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15A", .omitted, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "26A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩]
def instr_585_sections_1 : List Section :=
  [⟨"body", "49", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "55A", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "55B", .inForce, []⟩,
   ⟨"body", "55C", .inForce, []⟩,
   ⟨"body", "56", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, [⟨"a", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"aaa", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"cc", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"j/i", .inForce⟩, ⟨"j/ii", .inForce⟩, ⟨"j/iii", .inForce⟩, ⟨"j/iv", .inForce⟩, ⟨"k", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/g/i", .inForce⟩, ⟨"2/g/ii", .inForce⟩, ⟨"2/g/iii", .inForce⟩, ⟨"2/g/iv", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, []⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, []⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, []⟩,
   ⟨"body", "72", .inForce, []⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, []⟩,
   ⟨"body", "76", .inForce, []⟩,
   ⟨"body", "77", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "78A", .inForce, []⟩,
   ⟨"body", "79", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "81", .inForce, []⟩,
   ⟨"body", "82", .inForce, []⟩,
   ⟨"body", "83", .inForce, []⟩,
   ⟨"body", "84", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "85", .inForce, []⟩,
   ⟨"body", "86", .inForce, []⟩,
   ⟨"body", "87", .inForce, []⟩,
   ⟨"body", "88", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "89", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "90", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "92", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "93", .inForce, []⟩,
   ⟨"body", "94", .inForce, []⟩,
   ⟨"body", "95", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "96", .inForce, []⟩,
   ⟨"body", "96A", .inForce, [⟨"def:court martial", .inForce⟩]⟩,
   ⟨"body", "97", .inForce, []⟩,
   ⟨"body", "98", .inForce, []⟩,
   ⟨"body", "99", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "100", .inForce, []⟩,
   ⟨"body", "101", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "102", .inForce, []⟩,
   ⟨"body", "102A", .inForce, []⟩,
   ⟨"body", "103", .inForce, []⟩,
   ⟨"body", "104", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "105", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "106", .inForce, []⟩,
   ⟨"body", "107", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "108", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "108A", .inForce, []⟩,
   ⟨"body", "109", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "110", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩]⟩,
   ⟨"body", "111", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "112", .inForce, []⟩,
   ⟨"body", "113", .inForce, []⟩,
   ⟨"body", "114", .inForce, []⟩,
   ⟨"body", "115", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "116", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "117", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "118", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "119", .inForce, []⟩,
   ⟨"body", "120", .inForce, []⟩]
def instr_585_sections_2 : List Section :=
  [⟨"body", "121", .inForce, []⟩,
   ⟨"body", "122", .inForce, []⟩,
   ⟨"body", "123", .inForce, []⟩,
   ⟨"body", "124", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "125", .inForce, []⟩,
   ⟨"body", "126", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "127", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "128", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "129", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "130", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "131", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "132", .inForce, []⟩,
   ⟨"body", "133", .inForce, []⟩,
   ⟨"body", "133A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "133B", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "134", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "134A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "135", .inForce, []⟩,
   ⟨"body", "136", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "137", .inForce, []⟩,
   ⟨"body", "138", .inForce, []⟩,
   ⟨"body", "139", .omitted, []⟩,
   ⟨"body", "140", .inForce, []⟩,
   ⟨"body", "141", .inForce, []⟩,
   ⟨"body", "142", .inForce, []⟩,
   ⟨"body", "143", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "144", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "145", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "146", .inForce, []⟩,
   ⟨"body", "147", .inForce, []⟩,
   ⟨"body", "148", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "149", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "150", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "151", .inForce, []⟩,
   ⟨"body", "152", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "153", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "154", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "155", .inForce, []⟩,
   ⟨"body", "156", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "157", .inForce, []⟩,
   ⟨"body", "158", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "159", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "160", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "161", .inForce, []⟩,
   ⟨"body", "162", .inForce, []⟩,
   ⟨"body", "163", .inForce, []⟩,
   ⟨"body", "164", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "165", .inForce, []⟩,
   ⟨"body", "166", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:regimental and other debts in camp or quarters", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:representation", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:representative", .inForce⟩]⟩,
   ⟨"body", "167", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "168", .inForce, []⟩,
   ⟨"body", "169", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "170", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "171", .inForce, []⟩,
   ⟨"body", "172", .inForce, []⟩,
   ⟨"body", "173", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "174", .inForce, []⟩,
   ⟨"body", "175", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "175A", .inForce, []⟩,
   ⟨"body", "175B", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "175C", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "175D", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "175E", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "176", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/l/la", .inForce⟩, ⟨"2/l/lb", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "176A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "176B", .inForce, []⟩,
   ⟨"body", "176C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "176D", .inForce, []⟩,
   ⟨"body", "176E", .inForce, []⟩,
   ⟨"body", "177", .omitted, []⟩]
def instr_585_sections : List Section :=
  instr_585_sections_0 ++ (instr_585_sections_1 ++ (instr_585_sections_2))
def instr_585_defs : List String :=
  ["affiliated entities", "Civil offence", "Commanding Officer", "convening authority", "corps", "Court martial", "Criminal Court", "enemy", "Islamic law", "junior commissioned officer", "military custody", "military reward", "non-commissioned officer", "offence", "officer", "prescribed", "warrant officer", "court martial", "regimental and other debts in camp or quarters", "representation", "representative"]
def instr_585_internalRefs : List InternalRef :=
  [⟨"body:1A", "1A", "4", 1, 3, "body"⟩, ⟨"body:2", "2", "1/a", 2, 1, "body"⟩, ⟨"body:2", "2", "1/b", 2, 2, "body"⟩, ⟨"body:2", "2", "1/e", 2, 8, "body"⟩, ⟨"body:2", "2", "1/bb", 2, 3, "body"⟩, ⟨"body:2A", "2", "1/a", 2, 1, "body"⟩, ⟨"body:2A", "2", "1/b", 2, 2, "body"⟩, ⟨"body:2A", "2", "1/c", 2, 4, "body"⟩, ⟨"body:2B", "2", "1/a", 2, 1, "body"⟩, ⟨"body:3", "2", "1/c", 2, 4, "body"⟩, ⟨"body:3", "2", "1/d", 2, 5, "body"⟩, ⟨"body:3", "3", "1", 6, 0, "body"⟩, ⟨"body:4", "2", "1/c", 2, 4, "body"⟩, ⟨"body:5", "2", "1/c", 2, 4, "body"⟩, ⟨"body:7", "8", "1", 11, 0, "body"⟩, ⟨"body:8", "2", "1/d", 2, 5, "body"⟩, ⟨"body:12", "11", "", 22, 0, "body"⟩, ⟨"body:20", "20", "2", 32, 1, "body"⟩, ⟨"body:26A", "59", "", 76, 10, "body"⟩, ⟨"body:26A", "26A", "1", 39, 0, "body"⟩, ⟨"body:26A", "26A", "1", 39, 0, "body"⟩, ⟨"body:26B", "26B", "1", 40, 0, "body"⟩, ⟨"body:26B", "26B", "2", 40, 1, "body"⟩, ⟨"body:32", "32", "2", 46, 1, "body"⟩, ⟨"body:40", "40", "a", 54, 0, "body"⟩, ⟨"body:55A", "55A", "1", 70, 0, "body"⟩, ⟨"body:59", "23", "", 35, 6, "body"⟩, ⟨"body:59", "2", "1/d", 2, 5, "body"⟩, ⟨"body:59", "59", "2", 76, 4, "body"⟩, ⟨"body:60", "24", "", 36, 10, "body"⟩, ⟨"body:60", "31", "", 45, 4, "body"⟩, ⟨"body:60", "36", "1", 50, 0, "body"⟩, ⟨"body:60", "59", "", 76, 10, "body"⟩, ⟨"body:60", "40", "", 54, 3, "body"⟩, ⟨"body:60", "42", "", 56, 0, "body"⟩, ⟨"body:60", "55", "", 69, 0, "body"⟩, ⟨"body:60", "59", "", 76, 10, "body"⟩, ⟨"body:65", "23", "", 35, 6, "body"⟩, ⟨"body:65", "23", "", 35, 6, "body"⟩, ⟨"body:65", "59", "", 76, 10, "body"⟩, ⟨"body:65", "23", "", 35, 6, "body"⟩, ⟨"body:65", "23", "", 35, 6, "body"⟩, ⟨"body:65", "23", "", 35, 6, "body"⟩, ⟨"body:65", "59", "", 76, 10, "body"⟩, ⟨"body:65", "23", "", 35, 6, "body"⟩, ⟨"body:65", "65", "2/e", 82, 14, "body"⟩, ⟨"body:65", "65", "2/g", 82, 16, "body"⟩, ⟨"body:65", "65", "2/h", 82, 17, "body"⟩, ⟨"body:65", "65", "2/i", 82, 18, "body"⟩, ⟨"body:65", "65", "2/a", 82, 10, "body"⟩, ⟨"body:65", "65", "2/b", 82, 11, "body"⟩, ⟨"body:66", "65", "1/b", 82, 2, "body"⟩, ⟨"body:66", "65", "2", 82, 9, "body"⟩, ⟨"body:70", "65", "2/a", 82, 10, "body"⟩, ⟨"body:70", "69", "", 86, 0, "body"⟩, ⟨"body:70", "70", "1/g", 87, 0, "body"⟩, ⟨"body:72", "70", "", 87, 0, "body"⟩, ⟨"body:72", "71", "", 88, 0, "body"⟩, ⟨"body:72", "68", "", 85, 0, "body"⟩, ⟨"body:75", "73", "", 90, 3, "body"⟩, ⟨"body:78", "78", "1", 95, 0, "body"⟩, ⟨"body:79", "23", "", 35, 6, "body"⟩, ⟨"body:79", "79", "2", 97, 1, "body"⟩, ⟨"body:79", "79", "3", 97, 2, "body"⟩, ⟨"body:83", "81", "", 99, 0, "body"⟩, ⟨"body:83", "82", "", 100, 0, "body"⟩, ⟨"body:88", "88", "2", 106, 1, "body"⟩, ⟨"body:90", "23", "", 35, 6, "body"⟩, ⟨"body:90", "132", "", 153, 0, "body"⟩, ⟨"body:91", "91", "1", 109, 0, "body"⟩, ⟨"body:96A", "94", "", 112, 0, "body"⟩, ⟨"body:96A", "96", "", 114, 0, "body"⟩, ⟨"body:96A", "23", "", 35, 6, "body"⟩, ⟨"body:99", "24", "", 36, 10, "body"⟩, ⟨"body:99", "31", "", 45, 4, "body"⟩, ⟨"body:99", "59", "", 76, 10, "body"⟩, ⟨"body:108A", "106", "", 126, 0, "body"⟩, ⟨"body:108A", "107", "", 127, 4, "body"⟩, ⟨"body:108A", "108", "", 128, 1, "body"⟩, ⟨"body:111", "40", "a", 54, 0, "body"⟩, ⟨"body:111", "40", "b", 54, 1, "body"⟩, ⟨"body:111", "59", "", 76, 10, "body"⟩, ⟨"body:122", "120", "", 141, 0, "body"⟩, ⟨"body:122", "121", "", 142, 0, "body"⟩, ⟨"body:124", "120", "", 141, 0, "body"⟩, ⟨"body:124", "121", "", 142, 0, "body"⟩, ⟨"body:130", "130", "1", 151, 0, "body"⟩, ⟨"body:130", "130", "1", 151, 0, "body"⟩, ⟨"body:130", "130", "3", 151, 2, "body"⟩, ⟨"body:130", "130", "3", 151, 2, "body"⟩, ⟨"body:130", "130", "4", 151, 3, "body"⟩, ⟨"body:130", "130", "3", 151, 2, "body"⟩, ⟨"body:130", "130", "3", 151, 2, "body"⟩, ⟨"body:130", "130", "4", 151, 3, "body"⟩, ⟨"body:130", "130", "5/b", 151, 6, "body"⟩, ⟨"body:130", "130", "3", 151, 2, "body"⟩, ⟨"body:130", "130", "4", 151, 3, "body"⟩, ⟨"body:130", "130", "5", 151, 4, "body"⟩, ⟨"body:131", "128", "", 149, 1, "body"⟩, ⟨"body:133", "133A", "", 155, 9, "body"⟩, ⟨"body:133", "133B", "", 156, 10, "body"⟩, ⟨"body:137", "136", "", 160, 1, "body"⟩, ⟨"body:143", "62", "5", 79, 4, "body"⟩, ⟨"body:144", "144", "1", 168, 0, "body"⟩, ⟨"body:144", "144", "1", 168, 0, "body"⟩, ⟨"body:144", "144", "2", 168, 2, "body"⟩, ⟨"body:145", "144", "", 168, 4, "body"⟩, ⟨"body:145", "144", "", 168, 4, "body"⟩, ⟨"body:145", "127", "", 148, 1, "body"⟩, ⟨"body:145", "145", "1", 169, 0, "body"⟩, ⟨"body:146", "144", "", 168, 4, "body"⟩, ⟨"body:148", "144", "", 168, 4, "body"⟩, ⟨"body:149", "144", "", 168, 4, "body"⟩, ⟨"body:149", "144", "", 168, 4, "body"⟩, ⟨"body:149", "144", "", 168, 4, "body"⟩, ⟨"body:149", "149", "1", 173, 0, "body"⟩, ⟨"body:150", "148", "", 172, 2, "body"⟩, ⟨"body:150", "149", "", 173, 2, "body"⟩, ⟨"body:151", "144", "", 168, 4, "body"⟩, ⟨"body:151", "148", "", 172, 2, "body"⟩, ⟨"body:152", "144", "", 168, 4, "body"⟩, ⟨"body:152", "144", "", 168, 4, "body"⟩, ⟨"body:152", "148", "", 172, 2, "body"⟩, ⟨"body:153", "153", "1", 177, 0, "body"⟩, ⟨"body:153", "153", "2", 177, 1, "body"⟩, ⟨"body:153", "153", "3", 177, 2, "body"⟩, ⟨"body:153", "153", "1", 177, 0, "body"⟩, ⟨"body:153", "153", "2", 177, 1, "body"⟩, ⟨"body:154", "153", "", 177, 8, "body"⟩, ⟨"body:155", "153", "", 177, 8, "body"⟩, ⟨"body:155", "154", "", 178, 1, "body"⟩, ⟨"body:156", "153", "", 177, 8, "body"⟩, ⟨"body:156", "155", "", 179, 0, "body"⟩, ⟨"body:156", "153", "2", 177, 1, "body"⟩, ⟨"body:156", "153", "3", 177, 2, "body"⟩, ⟨"body:156", "153", "4", 177, 3, "body"⟩, ⟨"body:156", "153", "5", 177, 4, "body"⟩, ⟨"body:157", "158", "", 182, 11, "body"⟩, ⟨"body:157", "163", "", 187, 0, "body"⟩, ⟨"body:158", "158", "1", 182, 0, "body"⟩, ⟨"body:158", "158", "2", 182, 3, "body"⟩, ⟨"body:158", "158", "3", 182, 4, "body"⟩, ⟨"body:158", "158", "4", 182, 5, "body"⟩, ⟨"body:159", "158", "6", 182, 7, "body"⟩, ⟨"body:160", "158", "", 182, 11, "body"⟩, ⟨"body:160", "159", "", 183, 3, "body"⟩, ⟨"body:161", "158", "", 182, 11, "body"⟩, ⟨"body:161", "159", "", 183, 3, "body"⟩, ⟨"body:161", "160", "", 184, 1, "body"⟩, ⟨"body:162", "158", "", 182, 11, "body"⟩, ⟨"body:163", "158", "6", 182, 7, "body"⟩, ⟨"body:163", "158", "", 182, 11, "body"⟩, ⟨"body:164", "158", "", 182, 11, "body"⟩, ⟨"body:164", "163", "", 187, 0, "body"⟩, ⟨"body:164", "158", "2", 182, 3, "body"⟩, ⟨"body:164", "158", "3", 182, 4, "body"⟩, ⟨"body:164", "158", "4", 182, 5, "body"⟩, ⟨"body:164", "158", "5", 182, 6, "body"⟩, ⟨"body:167", "167", "1", 191, 0, "body"⟩, ⟨"body:167", "167", "2", 191, 1, "body"⟩, ⟨"body:175", "175", "1", 199, 0, "body"⟩, ⟨"body:176", "23", "", 35, 6, "body"⟩, ⟨"body:176", "61", "", 78, 2, "body"⟩, ⟨"body:176", "71", "", 88, 0, "body"⟩, ⟨"body:176", "176", "1", 205, 0, "body"⟩, ⟨"body:176C", "176C", "1", 208, 0, "body"⟩]
def instr_585_externalRefs : List (String × String × Nat) :=
  [("body:1A", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:1A", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:1A", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2", "Indian Army Act, 1911", 962), ("body:2", "ORD-XXXV-1961", 933), ("body:2", "ACT-VI-1953", 199), ("body:2", "ACT-XIX-1923", 358), ("body:8", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:8", "ACT-XLV-1860", 399), ("body:8A", "the Constitution", 962), ("body:8C", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:9A", "Pakistan Army (Amdt.) Act, 1976", 962), ("body:15", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:24", "ACT-VI-1953", 199), ("body:24", "ORD-XXXV-1961", 933), ("body:26A", "ACT-XIX-1923", 358), ("body:32", "ACT-VI-1953", 199), ("body:32", "ORD-XXXV-1961", 933), ("body:38", "ACT-VI-1953", 199), ("body:38", "ORD-XXXV-1961", 933), ("body:40", "ACT-VI-1953", 199), ("body:40", "ORD-XXXV-1961", 933), ("body:55B", "ACT-XL-2016", 382), ("body:58", "ACT-VI-1953", 199), ("body:58", "ACT-VI-1953", 199), ("body:58", "ORD-XXXV-1961", 933), ("body:59", "ACT-VI-1953", 199), ("body:59", "ORD-XXXV-1961", 933), ("body:79", "ACT-VI-1953", 199), ("body:79", "ORD-XXXV-1961", 933), ("body:109", "Evidence Act, 1872", 962), ("body:109", "Evidence Act, 1872", 962), ("body:110", "ACT-V-1898", 164), ("body:110", "ACT-V-1898", 164), ("body:111", "ACT-V-1898", 164), ("body:134", "ORD-VII-1979", 765), ("body:134A", "ORD-VI-1979", 757), ("body:134A", "ORD-IX-1979", 701), ("body:142", "ACT-V-1898", 164), ("body:156", "Lunacy Act, 1912", 962), ("body:164", "Lunacy Act, 1912", 962), ("body:172", "ACT-XLVII-1950", 406), ("body:175", "ACT-V-1898", 164), ("body:176", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:176A", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:176D", "Pakistan Army (Amendment) Act, 2023", 962)]
def instr_585_defRefs : List (String × String × Nat) :=
  []
def instr_585 : Instr :=
  { code := "ACT-XXXIX-1952",
    title := "Pakistan Army Act, 1952",
    year := 1952,
    sections := instr_585_sections,
    defs := instr_585_defs,
    internalRefs := instr_585_internalRefs,
    externalRefs := instr_585_externalRefs,
    defRefs := instr_585_defRefs }
theorem instr_585_missing_sec : internalMissingSectionFaults instr_585 = [] := by decide +kernel
theorem instr_585_omitted_sec : internalOmittedSectionFaults instr_585 = [] := by decide +kernel
theorem instr_585_missing_sub : internalMissingSubFaults instr_585 = [("body:70", "70", "1/g")] := by decide +kernel
theorem instr_585_omitted_sub : internalOmittedSubFaults instr_585 = [] := by decide +kernel
theorem instr_585_external : externalFaults statuteIndex statuteIndexTree instr_585 = [("body:1A", "the Constitution of the Islamic Republic of Pakistan"), ("body:1A", "the Constitution of the Islamic Republic of Pakistan"), ("body:1A", "the Constitution of the Islamic Republic of Pakistan"), ("body:2", "Indian Army Act, 1911"), ("body:8", "the Constitution of the Islamic Republic of Pakistan"), ("body:8A", "the Constitution"), ("body:8C", "the Constitution of the Islamic Republic of Pakistan"), ("body:9A", "Pakistan Army (Amdt.) Act, 1976"), ("body:15", "the Constitution of the Islamic Republic of Pakistan"), ("body:109", "Evidence Act, 1872"), ("body:109", "Evidence Act, 1872"), ("body:156", "Lunacy Act, 1912"), ("body:164", "Lunacy Act, 1912"), ("body:176", "the Constitution of the Islamic Republic of Pakistan"), ("body:176A", "the Constitution of the Islamic Republic of Pakistan"), ("body:176D", "Pakistan Army (Amendment) Act, 2023")] := by decide +kernel
theorem instr_585_defrefs : defRefFaults instr_585 = [] := by decide +kernel
theorem instr_585_dup_secs : duplicateSectionKeys instr_585 = [] := by decide +kernel
def instr_585_dup_subs_expected_0 : List (String × String) := []
theorem instr_585_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_585_sections_0, [], [], [], []⟩ = instr_585_dup_subs_expected_0 := by decide +kernel
def instr_585_dup_subs_expected_1 : List (String × String) := [("body:65", "2/g")]
theorem instr_585_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_585_sections_1, [], [], [], []⟩ = instr_585_dup_subs_expected_1 := by decide +kernel
def instr_585_dup_subs_expected_2 : List (String × String) := []
theorem instr_585_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_585_sections_2, [], [], [], []⟩ = instr_585_dup_subs_expected_2 := by decide +kernel
theorem instr_585_dup_subs : duplicateSubPaths instr_585 = instr_585_dup_subs_expected_0 ++ (instr_585_dup_subs_expected_1 ++ (instr_585_dup_subs_expected_2)) := ((splitDupSub instr_585_sections_0 (instr_585_sections_1 ++ (instr_585_sections_2))).trans (appEq instr_585_dup_subs_0 ((splitDupSub instr_585_sections_1 (instr_585_sections_2)).trans (appEq instr_585_dup_subs_1 instr_585_dup_subs_2))))
theorem instr_585_body_gaps : bodySectionGaps instr_585 = [] := by decide +kernel

-- ORD-XVII-1965: Pakistan Atomic Energy Commission Ordinance (PAEC), 1965
def instr_586_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:Atomic energy", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:special nuclear material", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "3A", .inForce, []⟩,
   ⟨"body", "3B", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"d", .omitted⟩, ⟨"e", .omitted⟩, ⟨"f", .omitted⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2A/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "7A", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_586_defs : List String :=
  ["Atomic energy", "Commission", "special nuclear material"]
def instr_586_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:5", "5", "1", 7, 0, "body"⟩, ⟨"body:10", "23", "", 24, 6, "body"⟩, ⟨"body:13", "13", "2", 14, 1, "body"⟩, ⟨"body:23", "23", "1", 24, 0, "body"⟩]
def instr_586_externalRefs : List (String × String × Nat) :=
  [("body:3A", "ACT-LIII-1952", 129), ("body:21", "ACT-XXI-1860", 494), ("body:23", "ACT-XXI-1860", 494)]
def instr_586_defRefs : List (String × String × Nat) :=
  []
def instr_586 : Instr :=
  { code := "ORD-XVII-1965",
    title := "Pakistan Atomic Energy Commission Ordinance (PAEC), 1965",
    year := 1965,
    sections := instr_586_sections,
    defs := instr_586_defs,
    internalRefs := instr_586_internalRefs,
    externalRefs := instr_586_externalRefs,
    defRefs := instr_586_defRefs }
theorem instr_586_missing_sec : internalMissingSectionFaults instr_586 = [] := by decide +kernel
theorem instr_586_omitted_sec : internalOmittedSectionFaults instr_586 = [] := by decide +kernel
theorem instr_586_missing_sub : internalMissingSubFaults instr_586 = [] := by decide +kernel
theorem instr_586_omitted_sub : internalOmittedSubFaults instr_586 = [] := by decide +kernel
theorem instr_586_external : externalFaults statuteIndex statuteIndexTree instr_586 = [] := by decide +kernel
theorem instr_586_defrefs : defRefFaults instr_586 = [] := by decide +kernel
theorem instr_586_dup_secs : duplicateSectionKeys instr_586 = ["body:5"] := by decide +kernel
theorem instr_586_dup_subs : duplicateSubPaths instr_586 = [] := by decide +kernel
theorem instr_586_body_gaps : bodySectionGaps instr_586 = [8, 9] := by decide +kernel

-- ACT-I-1992: Pakistan Bait-ul-Maal Act, 1991
def instr_587_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Bait-ul-Mal", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"ca", .inForce⟩, ⟨"def:employee", .inForce⟩, ⟨"cb", .inForce⟩, ⟨"def:Managing Director", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩]⟩,
   ⟨"body", "5A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7A", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩]
def instr_587_defs : List String :=
  ["Bait-ul-Mal", "Board", "employee", "Managing Director", "Member", "Prescribed"]
def instr_587_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 7, "body"⟩, ⟨"body:2", "5", "", 4, 9, "body"⟩, ⟨"body:2", "15", "", 16, 0, "body"⟩, ⟨"body:4", "4", "a", 3, 0, "body"⟩, ⟨"body:4", "4", "a", 3, 0, "body"⟩, ⟨"body:4", "4", "a", 3, 0, "body"⟩, ⟨"body:7", "7", "4", 7, 3, "body"⟩, ⟨"body:20", "18", "", 19, 2, "body"⟩, ⟨"body:20", "20", "1", 21, 0, "body"⟩]
def instr_587_externalRefs : List (String × String × Nat) :=
  [("body:3", "Income Tax Ordinance, 1979", 962), ("body:21", "ACT-XLV-1860", 399)]
def instr_587_defRefs : List (String × String × Nat) :=
  []
def instr_587 : Instr :=
  { code := "ACT-I-1992",
    title := "Pakistan Bait-ul-Maal Act, 1991",
    year := 1991,
    sections := instr_587_sections,
    defs := instr_587_defs,
    internalRefs := instr_587_internalRefs,
    externalRefs := instr_587_externalRefs,
    defRefs := instr_587_defRefs }
theorem instr_587_missing_sec : internalMissingSectionFaults instr_587 = [] := by decide +kernel
theorem instr_587_omitted_sec : internalOmittedSectionFaults instr_587 = [] := by decide +kernel
theorem instr_587_missing_sub : internalMissingSubFaults instr_587 = [] := by decide +kernel
theorem instr_587_omitted_sub : internalOmittedSubFaults instr_587 = [] := by decide +kernel
theorem instr_587_external : externalFaults statuteIndex statuteIndexTree instr_587 = [("body:3", "Income Tax Ordinance, 1979")] := by decide +kernel
theorem instr_587_defrefs : defRefFaults instr_587 = [] := by decide +kernel
theorem instr_587_dup_secs : duplicateSectionKeys instr_587 = [] := by decide +kernel
theorem instr_587_dup_subs : duplicateSubPaths instr_587 = [] := by decide +kernel
theorem instr_587_body_gaps : bodySectionGaps instr_587 = [] := by decide +kernel

-- ORD-V-1947: Pakistan Banking (Prevention of Default and Evasion of labilities) Ordinance, 1947
def instr_588_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Bank", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Manager", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩]
def instr_588_defs : List String :=
  ["Bank", "Manager"]
def instr_588_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "4", "", 3, 3, "body"⟩, ⟨"body:5", "4", "1", 3, 0, "body"⟩, ⟨"body:6", "4", "2", 3, 1, "body"⟩, ⟨"body:6", "4", "3", 3, 2, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:7", "4", "", 3, 3, "body"⟩, ⟨"body:7", "5", "", 4, 0, "body"⟩, ⟨"body:7", "6", "", 5, 5, "body"⟩, ⟨"body:8", "4", "", 3, 3, "body"⟩, ⟨"body:8", "4", "", 3, 3, "body"⟩, ⟨"body:8", "5", "", 4, 0, "body"⟩, ⟨"body:8", "6", "", 5, 5, "body"⟩, ⟨"body:9", "5", "", 4, 0, "body"⟩, ⟨"body:9", "6", "", 5, 5, "body"⟩]
def instr_588_externalRefs : List (String × String × Nat) :=
  [("body:2", "Indian Companies Act, 1913", 962)]
def instr_588_defRefs : List (String × String × Nat) :=
  []
def instr_588 : Instr :=
  { code := "ORD-V-1947",
    title := "Pakistan Banking (Prevention of Default and Evasion of labilities) Ordinance, 1947",
    year := 1947,
    sections := instr_588_sections,
    defs := instr_588_defs,
    internalRefs := instr_588_internalRefs,
    externalRefs := instr_588_externalRefs,
    defRefs := instr_588_defRefs }
theorem instr_588_missing_sec : internalMissingSectionFaults instr_588 = [] := by decide +kernel
theorem instr_588_omitted_sec : internalOmittedSectionFaults instr_588 = [] := by decide +kernel
theorem instr_588_missing_sub : internalMissingSubFaults instr_588 = [] := by decide +kernel
theorem instr_588_omitted_sub : internalOmittedSubFaults instr_588 = [] := by decide +kernel
theorem instr_588_external : externalFaults statuteIndex statuteIndexTree instr_588 = [("body:2", "Indian Companies Act, 1913")] := by decide +kernel
theorem instr_588_defrefs : defRefFaults instr_588 = [] := by decide +kernel
theorem instr_588_dup_secs : duplicateSectionKeys instr_588 = [] := by decide +kernel
theorem instr_588_dup_subs : duplicateSubPaths instr_588 = [] := by decide +kernel
theorem instr_588_body_gaps : bodySectionGaps instr_588 = [] := by decide +kernel

-- ACT-XIII-1992: Pakistan Banking and Finance Services Commission Act, 1992
def instr_589_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:financial institution", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:recruitment", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:schedule", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "9", .inForce, []⟩,
   ⟨"sch1", "13", .inForce, []⟩,
   ⟨"sch1", "14", .inForce, []⟩,
   ⟨"sch1", "15", .inForce, []⟩,
   ⟨"sch1", "16", .inForce, []⟩,
   ⟨"sch1", "17", .inForce, []⟩,
   ⟨"sch1", "18", .inForce, []⟩,
   ⟨"sch1", "19", .inForce, []⟩,
   ⟨"sch1", "20", .inForce, []⟩,
   ⟨"sch1", "21", .inForce, []⟩,
   ⟨"sch1", "22", .inForce, []⟩]
def instr_589_defs : List String :=
  ["Commission", "financial institution", "Member", "recruitment", "rules", "schedule"]
def instr_589_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 0, "body"⟩, ⟨"body:2", "14", "", 13, 2, "body"⟩, ⟨"body:9", "9", "2", 8, 1, "body"⟩]
def instr_589_externalRefs : List (String × String × Nat) :=
  []
def instr_589_defRefs : List (String × String × Nat) :=
  []
def instr_589 : Instr :=
  { code := "ACT-XIII-1992",
    title := "Pakistan Banking and Finance Services Commission Act, 1992",
    year := 1992,
    sections := instr_589_sections,
    defs := instr_589_defs,
    internalRefs := instr_589_internalRefs,
    externalRefs := instr_589_externalRefs,
    defRefs := instr_589_defRefs }
theorem instr_589_missing_sec : internalMissingSectionFaults instr_589 = [] := by decide +kernel
theorem instr_589_omitted_sec : internalOmittedSectionFaults instr_589 = [] := by decide +kernel
theorem instr_589_missing_sub : internalMissingSubFaults instr_589 = [] := by decide +kernel
theorem instr_589_omitted_sub : internalOmittedSubFaults instr_589 = [] := by decide +kernel
theorem instr_589_external : externalFaults statuteIndex statuteIndexTree instr_589 = [] := by decide +kernel
theorem instr_589_defrefs : defRefFaults instr_589 = [] := by decide +kernel
theorem instr_589_dup_secs : duplicateSectionKeys instr_589 = [] := by decide +kernel
theorem instr_589_dup_subs : duplicateSubPaths instr_589 = [] := by decide +kernel
theorem instr_589_body_gaps : bodySectionGaps instr_589 = [] := by decide +kernel

-- ORD-XLIII-1959: Pakistan Boy Scouts Association Ordinance, 1959
def instr_590_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .omitted, []⟩]
def instr_590_defs : List String :=
  []
def instr_590_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 0, "body"⟩, ⟨"body:5", "4", "", 3, 0, "body"⟩]
def instr_590_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXI-1860", 494), ("body:3", "Companies Act, 1913", 962), ("body:3", "ACT-XXI-1860", 494)]
def instr_590_defRefs : List (String × String × Nat) :=
  []
def instr_590 : Instr :=
  { code := "ORD-XLIII-1959",
    title := "Pakistan Boy Scouts Association Ordinance, 1959",
    year := 1959,
    sections := instr_590_sections,
    defs := instr_590_defs,
    internalRefs := instr_590_internalRefs,
    externalRefs := instr_590_externalRefs,
    defRefs := instr_590_defRefs }
theorem instr_590_missing_sec : internalMissingSectionFaults instr_590 = [] := by decide +kernel
theorem instr_590_omitted_sec : internalOmittedSectionFaults instr_590 = [] := by decide +kernel
theorem instr_590_missing_sub : internalMissingSubFaults instr_590 = [] := by decide +kernel
theorem instr_590_omitted_sub : internalOmittedSubFaults instr_590 = [] := by decide +kernel
theorem instr_590_external : externalFaults statuteIndex statuteIndexTree instr_590 = [("body:3", "Companies Act, 1913")] := by decide +kernel
theorem instr_590_defrefs : defRefFaults instr_590 = [] := by decide +kernel
theorem instr_590_dup_secs : duplicateSectionKeys instr_590 = [] := by decide +kernel
theorem instr_590_dup_subs : duplicateSubPaths instr_590 = [] := by decide +kernel
theorem instr_590_body_gaps : bodySectionGaps instr_590 = [] := by decide +kernel

-- ACT-XXXII-1973: Pakistan Broadcasting Corporation Act, 1973
def instr_591_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Corporation", .inForce⟩, ⟨"def:division concerned", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:regulation", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:rule", .inForce⟩, ⟨"fa", .inForce⟩, ⟨"fb", .inForce⟩, ⟨"def:SOE Act", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:station", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/l", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .omitted, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22A", .inForce, []⟩,
   ⟨"body", "23", .omitted, []⟩]
def instr_591_defs : List String :=
  ["Board", "Chairman", "Corporation", "division concerned", "Member", "regulation", "rule", "SOE Act", "station"]
def instr_591_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 2, "body"⟩, ⟨"body:9", "9", "1", 9, 10, "body"⟩, ⟨"body:12", "3", "", 2, 2, "body"⟩, ⟨"body:12", "12", "2", 13, 3, "body"⟩, ⟨"body:12", "12", "3", 13, 4, "body"⟩, ⟨"body:12", "12", "1", 13, 0, "body"⟩, ⟨"body:12", "12", "1A", 13, 1, "body"⟩, ⟨"body:12", "12", "2", 13, 3, "body"⟩, ⟨"body:12", "12", "2", 13, 3, "body"⟩, ⟨"body:12", "12", "1", 13, 0, "body"⟩]
def instr_591_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-VII-2023", 236), ("body:3A", "ACT-VII-2023", 236), ("body:12", "Pakistan Broadcasting Corporation (Amendment) Act, 1996", 962), ("body:13", "ACT-XVII-1933", 448), ("body:16", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_591_defRefs : List (String × String × Nat) :=
  []
def instr_591 : Instr :=
  { code := "ACT-XXXII-1973",
    title := "Pakistan Broadcasting Corporation Act, 1973",
    year := 1973,
    sections := instr_591_sections,
    defs := instr_591_defs,
    internalRefs := instr_591_internalRefs,
    externalRefs := instr_591_externalRefs,
    defRefs := instr_591_defRefs }
theorem instr_591_missing_sec : internalMissingSectionFaults instr_591 = [] := by decide +kernel
theorem instr_591_omitted_sec : internalOmittedSectionFaults instr_591 = [] := by decide +kernel
theorem instr_591_missing_sub : internalMissingSubFaults instr_591 = [] := by decide +kernel
theorem instr_591_omitted_sub : internalOmittedSubFaults instr_591 = [] := by decide +kernel
theorem instr_591_external : externalFaults statuteIndex statuteIndexTree instr_591 = [("body:12", "Pakistan Broadcasting Corporation (Amendment) Act, 1996"), ("body:16", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_591_defrefs : defRefFaults instr_591 = [] := by decide +kernel
theorem instr_591_dup_secs : duplicateSectionKeys instr_591 = ["body:9"] := by decide +kernel
theorem instr_591_dup_subs : duplicateSubPaths instr_591 = [("body:4", "1"), ("body:9", "2"), ("body:9", "3"), ("body:9", "2")] := by decide +kernel
theorem instr_591_body_gaps : bodySectionGaps instr_591 = [] := by decide +kernel

-- ACT-II-1951: Pakistan Citizenship Act, 1951
def instr_592_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:alien", .inForce⟩, ⟨"def:Indo-Pakistan sub-continent", .inForce⟩, ⟨"def:minor", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"def:Commonwealth citizen", .inForce⟩, ⟨"def:British protected person", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14B", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16A", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_592_defs : List String :=
  ["alien", "Indo-Pakistan sub-continent", "minor", "prescribed", "Commonwealth citizen", "British protected person"]
def instr_592_internalRefs : List InternalRef :=
  [⟨"body:5", "3", "", 2, 4, "body"⟩, ⟨"body:7", "3", "", 2, 4, "body"⟩, ⟨"body:7", "4", "", 3, 3, "body"⟩, ⟨"body:7", "6", "", 5, 3, "body"⟩, ⟨"body:10", "3", "", 2, 4, "body"⟩, ⟨"body:10", "4", "", 3, 3, "body"⟩, ⟨"body:10", "5", "", 4, 5, "body"⟩, ⟨"body:10", "6", "1", 5, 0, "body"⟩, ⟨"body:10", "7", "", 6, 1, "body"⟩, ⟨"body:10", "14", "", 13, 5, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "4", 9, 3, "body"⟩, ⟨"body:10", "10", "2", 9, 1, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14A", "14", "3", 13, 3, "body"⟩, ⟨"body:14A", "14A", "1", 14, 0, "body"⟩, ⟨"body:14A", "14A", "1", 14, 0, "body"⟩, ⟨"body:14A", "14A", "3", 14, 8, "body"⟩, ⟨"body:14A", "14A", "2", 14, 4, "body"⟩, ⟨"body:16", "16", "2", 17, 1, "body"⟩, ⟨"body:16", "16", "3", 17, 2, "body"⟩, ⟨"body:16A", "16A", "1/i", 18, 1, "body"⟩]
def instr_592_externalRefs : List (String × String × Nat) :=
  [("body:2", "Government of India Act, 1935", 962), ("body:2", "ACT-IX-1875", 103), ("body:2", "British Nationality Act, 1948", 962), ("body:2", "British Nationality Act, 1948", 962), ("body:3", "ACT-XXXIX-1925", 630), ("body:5", "Pakistan Citizenship (Amendment) Ordinance, 2000", 962), ("body:9", "Naturalisation Act, 1926", 962), ("body:16", "Naturalisation Act, 1926", 962), ("body:16", "the Constitution", 962), ("body:16A", "Pakistan Citizenship (Amendment) Ordinance, 1978", 962), ("body:21", "ACT-XLV-1860", 399)]
def instr_592_defRefs : List (String × String × Nat) :=
  []
def instr_592 : Instr :=
  { code := "ACT-II-1951",
    title := "Pakistan Citizenship Act, 1951",
    year := 1951,
    sections := instr_592_sections,
    defs := instr_592_defs,
    internalRefs := instr_592_internalRefs,
    externalRefs := instr_592_externalRefs,
    defRefs := instr_592_defRefs }
theorem instr_592_missing_sec : internalMissingSectionFaults instr_592 = [] := by decide +kernel
theorem instr_592_omitted_sec : internalOmittedSectionFaults instr_592 = [] := by decide +kernel
theorem instr_592_missing_sub : internalMissingSubFaults instr_592 = [] := by decide +kernel
theorem instr_592_omitted_sub : internalOmittedSubFaults instr_592 = [] := by decide +kernel
theorem instr_592_external : externalFaults statuteIndex statuteIndexTree instr_592 = [("body:2", "Government of India Act, 1935"), ("body:2", "British Nationality Act, 1948"), ("body:2", "British Nationality Act, 1948"), ("body:5", "Pakistan Citizenship (Amendment) Ordinance, 2000"), ("body:9", "Naturalisation Act, 1926"), ("body:16", "Naturalisation Act, 1926"), ("body:16", "the Constitution"), ("body:16A", "Pakistan Citizenship (Amendment) Ordinance, 1978")] := by decide +kernel
theorem instr_592_defrefs : defRefFaults instr_592 = [] := by decide +kernel
theorem instr_592_dup_secs : duplicateSectionKeys instr_592 = [] := by decide +kernel
theorem instr_592_dup_subs : duplicateSubPaths instr_592 = [("body:16", "3")] := by decide +kernel
theorem instr_592_body_gaps : bodySectionGaps instr_592 = [] := by decide +kernel

-- ACT-XLIX-2023: Pakistan Civil Aviation Act, 2023
def instr_593_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Act", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:aeronautical product", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Air Navigation Order", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:air navigation service", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:air service", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:aircraft", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:airport", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:airport manager", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Airports Security Force", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:authorized person", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:aviation document", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:aviation facility", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:aviation security", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:aviation service", .inForce⟩, ⟨"o/i", .inForce⟩, ⟨"o/ii", .inForce⟩, ⟨"o/iii", .inForce⟩, ⟨"o/iv", .inForce⟩, ⟨"o/v", .inForce⟩, ⟨"o/vi", .inForce⟩, ⟨"o/vii", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:civil aviation", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Collector", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Convention", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:crew", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Director General", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:Federal Government", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Federal Investigation Agency", .inForce⟩, ⟨"y", .inForce⟩, ⟨"def:ICAO", .inForce⟩, ⟨"z", .inForce⟩, ⟨"def:inspector", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"def:medical assessor", .inForce⟩, ⟨"bb", .inForce⟩, ⟨"def:member of a committee", .inForce⟩, ⟨"cc", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"dd", .inForce⟩, ⟨"def:meteorological services", .inForce⟩, ⟨"ee", .inForce⟩, ⟨"def:Minister", .inForce⟩, ⟨"ff", .inForce⟩, ⟨"def:operator", .inForce⟩, ⟨"gg", .inForce⟩, ⟨"def:Pakistan Airport Authority", .inForce⟩, ⟨"hh", .inForce⟩, ⟨"def:pilot-in-command", .inForce⟩, ⟨"hh/ii", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"jj", .inForce⟩, ⟨"def:Prime Minister", .inForce⟩, ⟨"kk", .inForce⟩, ⟨"def:private member", .inForce⟩, ⟨"ll", .inForce⟩, ⟨"def:privilege", .inForce⟩, ⟨"mm", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"nn", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"oo", .inForce⟩, ⟨"def:Secretary of the Board", .inForce⟩, ⟨"pp", .inForce⟩, ⟨"def:Secretary", .inForce⟩, ⟨"qq", .inForce⟩, ⟨"def:service provider", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/a/iv", .inForce⟩, ⟨"2/a/v", .inForce⟩, ⟨"2/a/vi", .inForce⟩, ⟨"2/a/vii", .inForce⟩, ⟨"2/a/viii", .inForce⟩, ⟨"2/a/ix", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_593_sections_1 : List Section :=
  [⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/k", .inForce⟩, ⟨"3/l", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/k", .inForce⟩, ⟨"3/l", .inForce⟩, ⟨"3/m", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/a/i", .inForce⟩, ⟨"4/a/ii", .inForce⟩, ⟨"4/a/iii", .inForce⟩, ⟨"4/a/iv", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/e", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_593_sections_2 : List Section :=
  [⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"3", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/b/i", .inForce⟩, ⟨"5/b/ii", .inForce⟩, ⟨"5/b/iii", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩, ⟨"6/f", .inForce⟩, ⟨"6/g", .inForce⟩, ⟨"6/h", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_593_sections_3 : List Section :=
  [⟨"body", "76", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "79", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "81", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "82", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "85", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "86", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "87", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "88", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "89", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "90", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "92", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "93", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "94", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "95", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"body", "96", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩]
def instr_593_sections_4 : List Section :=
  [⟨"body", "97", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "98", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "99", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "100", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "101", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "102", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "103", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "104", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "105", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "106", .inForce, []⟩,
   ⟨"body", "107", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "108", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "109", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "110", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "111", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "112", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "113", .inForce, []⟩,
   ⟨"body", "114", .inForce, []⟩,
   ⟨"body", "115", .inForce, []⟩,
   ⟨"body", "116", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "117", .inForce, []⟩,
   ⟨"body", "118", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "119", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "120", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "121", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "122", .inForce, []⟩,
   ⟨"body", "123", .inForce, []⟩,
   ⟨"body", "124", .inForce, []⟩,
   ⟨"body", "125", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "126", .inForce, []⟩,
   ⟨"body", "127", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "128", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "129", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "130", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "131", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "132", .inForce, []⟩,
   ⟨"body", "133", .inForce, []⟩,
   ⟨"body", "134", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "135", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "136", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩]⟩,
   ⟨"body", "137", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "138", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "139", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_593_sections_5 : List Section :=
  [⟨"body", "140", .inForce, []⟩,
   ⟨"body", "141", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "142", .inForce, []⟩,
   ⟨"body", "143", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "144", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "145", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "146", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/i/i", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/y", .inForce⟩]⟩,
   ⟨"body", "147", .inForce, []⟩,
   ⟨"body", "148", .inForce, []⟩,
   ⟨"body", "149", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "150", .inForce, []⟩,
   ⟨"body", "151", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "152", .inForce, []⟩,
   ⟨"body", "153", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch2", "3", .inForce, []⟩,
   ⟨"sch2", "10", .inForce, []⟩,
   ⟨"sch2", "11", .inForce, []⟩]
def instr_593_sections : List Section :=
  instr_593_sections_0 ++ (instr_593_sections_1 ++ (instr_593_sections_2 ++ (instr_593_sections_3 ++ (instr_593_sections_4 ++ (instr_593_sections_5)))))
def instr_593_defs : List String :=
  ["Act", "aeronautical product", "Air Navigation Order", "air navigation service", "air service", "aircraft", "airport", "airport manager", "Airports Security Force", "Authority", "authorized person", "aviation document", "aviation facility", "aviation security", "aviation service", "Board", "civil aviation", "Collector", "Convention", "crew", "Director General", "Federal Government", "Federal Investigation Agency", "ICAO", "inspector", "medical assessor", "member of a committee", "member", "meteorological services", "Minister", "operator", "Pakistan Airport Authority", "pilot-in-command", "prescribed", "Prime Minister", "private member", "privilege", "regulations", "rules", "Secretary of the Board", "Secretary", "service provider"]
def instr_593_internalRefs : List InternalRef :=
  [⟨"body:2", "148", "", 147, 0, "body"⟩, ⟨"body:2", "93", "", 92, 6, "body"⟩, ⟨"body:2", "93", "", 92, 6, "body"⟩, ⟨"body:2", "93", "", 92, 6, "body"⟩, ⟨"body:2", "6", "1/f", 5, 6, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:6", "6", "4", 5, 17, "body"⟩, ⟨"body:6", "6", "4", 5, 17, "body"⟩, ⟨"body:6", "6", "5", 5, 23, "body"⟩, ⟨"body:9", "9", "2/a", 8, 6, "body"⟩, ⟨"body:10", "14", "", 13, 16, "body"⟩, ⟨"body:14", "30", "", 29, 2, "body"⟩, ⟨"body:14", "8", "", 7, 5, "body"⟩, ⟨"body:14", "9", "1", 8, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:15", "97", "", 96, 14, "body"⟩, ⟨"body:15", "98", "", 97, 4, "body"⟩, ⟨"body:15", "99", "", 98, 9, "body"⟩, ⟨"body:15", "100", "", 99, 8, "body"⟩, ⟨"body:15", "101", "", 100, 9, "body"⟩, ⟨"body:15", "125", "", 124, 2, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:18", "18", "2", 17, 1, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:21", "20", "", 19, 2, "body"⟩, ⟨"body:27", "27", "1", 26, 0, "body"⟩, ⟨"body:35", "37", "", 36, 2, "body"⟩, ⟨"body:36", "89", "", 88, 14, "body"⟩, ⟨"body:36", "37", "", 36, 2, "body"⟩, ⟨"body:36", "36", "4", 35, 3, "body"⟩, ⟨"body:38", "38", "1", 37, 0, "body"⟩, ⟨"body:38", "38", "3/e", 37, 11, "body"⟩, ⟨"body:41", "36", "", 35, 12, "body"⟩, ⟨"body:41", "97", "", 96, 14, "body"⟩, ⟨"body:41", "41", "1", 40, 0, "body"⟩, ⟨"body:42", "41", "1", 40, 0, "body"⟩, ⟨"body:42", "41", "2", 40, 7, "body"⟩, ⟨"body:44", "44", "2", 43, 3, "body"⟩, ⟨"body:45", "45", "1", 44, 0, "body"⟩, ⟨"body:47", "47", "8", 46, 11, "body"⟩, ⟨"body:50", "47", "", 46, 17, "body"⟩, ⟨"body:55", "56", "", 55, 13, "body"⟩, ⟨"body:57", "57", "5", 56, 8, "body"⟩, ⟨"body:58", "125", "", 124, 2, "body"⟩, ⟨"body:64", "89", "", 88, 14, "body"⟩, ⟨"body:64", "64", "2", 63, 7, "body"⟩, ⟨"body:64", "64", "3", 63, 15, "body"⟩, ⟨"body:64", "64", "2", 63, 7, "body"⟩, ⟨"body:65", "65", "1", 64, 0, "body"⟩, ⟨"body:65", "65", "2", 64, 3, "body"⟩, ⟨"body:66", "64", "2", 63, 7, "body"⟩, ⟨"body:66", "64", "3", 63, 15, "body"⟩, ⟨"body:67", "64", "2", 63, 7, "body"⟩, ⟨"body:67", "64", "3", 63, 15, "body"⟩, ⟨"body:70", "69", "", 68, 5, "body"⟩, ⟨"body:70", "89", "", 88, 14, "body"⟩, ⟨"body:70", "70", "6", 69, 11, "body"⟩, ⟨"body:70", "70", "6", 69, 11, "body"⟩, ⟨"body:73", "70", "6", 69, 11, "body"⟩, ⟨"body:73", "73", "2", 72, 6, "body"⟩, ⟨"body:73", "73", "2", 72, 6, "body"⟩, ⟨"body:75", "70", "6", 69, 11, "body"⟩, ⟨"body:77", "70", "", 69, 21, "body"⟩, ⟨"body:77", "73", "", 72, 18, "body"⟩, ⟨"body:77", "77", "1", 76, 0, "body"⟩, ⟨"body:77", "77", "3", 76, 4, "body"⟩, ⟨"body:79", "79", "1", 78, 0, "body"⟩, ⟨"body:79", "79", "1", 78, 0, "body"⟩, ⟨"body:79", "79", "4", 78, 10, "body"⟩, ⟨"body:83", "83", "1", 82, 0, "body"⟩, ⟨"body:89", "89", "2", 88, 1, "body"⟩, ⟨"body:93", "93", "1", 92, 0, "body"⟩, ⟨"body:94", "94", "1", 93, 0, "body"⟩, ⟨"body:94", "94", "6", 93, 13, "body"⟩, ⟨"body:95", "95", "1", 94, 0, "body"⟩, ⟨"body:95", "95", "3", 94, 6, "body"⟩, ⟨"body:96", "126", "", 125, 0, "body"⟩, ⟨"body:98", "98", "2", 97, 1, "body"⟩, ⟨"body:101", "101", "1", 100, 0, "body"⟩, ⟨"body:102", "102", "2", 101, 4, "body"⟩, ⟨"body:102", "102", "3", 101, 9, "body"⟩, ⟨"body:108", "108", "1", 107, 0, "body"⟩, ⟨"body:109", "109", "2", 108, 1, "body"⟩, ⟨"body:110", "110", "2", 109, 4, "body"⟩, ⟨"body:111", "109", "", 108, 12, "body"⟩, ⟨"body:111", "110", "", 109, 16, "body"⟩, ⟨"body:111", "125", "", 124, 2, "body"⟩, ⟨"body:111", "111", "2", 110, 10, "body"⟩, ⟨"body:121", "79", "", 78, 16, "body"⟩, ⟨"body:121", "121", "1", 120, 0, "body"⟩, ⟨"body:127", "127", "1", 126, 0, "body"⟩, ⟨"body:128", "116", "", 115, 3, "body"⟩, ⟨"body:128", "117", "", 116, 0, "body"⟩, ⟨"body:129", "129", "1", 128, 0, "body"⟩, ⟨"body:131", "116", "", 115, 3, "body"⟩, ⟨"body:131", "117", "", 116, 0, "body"⟩, ⟨"body:132", "116", "", 115, 3, "body"⟩, ⟨"body:132", "118", "", 117, 6, "body"⟩, ⟨"body:132", "119", "", 118, 2, "body"⟩, ⟨"body:132", "121", "", 120, 2, "body"⟩, ⟨"body:133", "116", "", 115, 3, "body"⟩, ⟨"body:133", "117", "", 116, 0, "body"⟩, ⟨"body:133", "118", "", 117, 6, "body"⟩, ⟨"body:133", "119", "", 118, 2, "body"⟩, ⟨"body:134", "116", "", 115, 3, "body"⟩, ⟨"body:134", "118", "", 117, 6, "body"⟩, ⟨"body:134", "119", "", 118, 2, "body"⟩, ⟨"body:134", "134", "2", 133, 1, "body"⟩, ⟨"body:136", "136", "2", 135, 1, "body"⟩, ⟨"body:137", "137", "2", 136, 1, "body"⟩, ⟨"body:137", "137", "3", 136, 2, "body"⟩, ⟨"body:139", "142", "", 141, 0, "body"⟩, ⟨"body:139", "143", "", 142, 5, "body"⟩, ⟨"body:144", "144", "1", 143, 0, "body"⟩, ⟨"body:149", "149", "1", 148, 0, "body"⟩]
def instr_593_externalRefs : List (String × String × Nat) :=
  [("body:1", "ACT-XVII-1927", 447), ("body:2", "ACT-LXXVII-1975", 156), ("body:2", "ACT-VIII-1975", 248), ("body:2", "ACT-XLV-2023", 403), ("body:3", "Pakistan Civil Aviation Ordinance, 1982", 962), ("body:17", "ACT-XLV-1860", 399), ("body:18", "ACT-I-1894", 5), ("body:34", "Income Tax Act, 2001", 962), ("body:77", "ACT-I-1894", 5), ("body:77", "ACT-I-1894", 5), ("body:77", "ACT-I-1894", 5), ("body:91", "ACT-XLV-2023", 403), ("body:140", "Relations Act, 2012", 962), ("body:151", "ACT-LXXVII-1975", 156), ("body:151", "ACT-VIII-1975", 248), ("body:152", "ACT-XLV-2023", 403), ("body:152", "ORD-XXXII-1960", 915), ("body:152", "Pakistan Civil Aviation Ordinance, 1982", 962), ("body:153", "ORD-XXXII-1960", 915), ("body:153", "Pakistan Civil Aviation Ordinance, 1982", 962)]
def instr_593_defRefs : List (String × String × Nat) :=
  []
def instr_593 : Instr :=
  { code := "ACT-XLIX-2023",
    title := "Pakistan Civil Aviation Act, 2023",
    year := 2023,
    sections := instr_593_sections,
    defs := instr_593_defs,
    internalRefs := instr_593_internalRefs,
    externalRefs := instr_593_externalRefs,
    defRefs := instr_593_defRefs }
theorem instr_593_missing_sec : internalMissingSectionFaults instr_593 = [] := by decide +kernel
theorem instr_593_omitted_sec : internalOmittedSectionFaults instr_593 = [] := by decide +kernel
theorem instr_593_missing_sub : internalMissingSubFaults instr_593 = [] := by decide +kernel
theorem instr_593_omitted_sub : internalOmittedSubFaults instr_593 = [] := by decide +kernel
theorem instr_593_external : externalFaults statuteIndex statuteIndexTree instr_593 = [("body:3", "Pakistan Civil Aviation Ordinance, 1982"), ("body:34", "Income Tax Act, 2001"), ("body:140", "Relations Act, 2012"), ("body:152", "Pakistan Civil Aviation Ordinance, 1982"), ("body:153", "Pakistan Civil Aviation Ordinance, 1982")] := by decide +kernel
theorem instr_593_defrefs : defRefFaults instr_593 = [] := by decide +kernel
theorem instr_593_dup_secs : duplicateSectionKeys instr_593 = [] := by decide +kernel
def instr_593_dup_subs_expected_0 : List (String × String) := []
theorem instr_593_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_593_sections_0, [], [], [], []⟩ = instr_593_dup_subs_expected_0 := by decide +kernel
def instr_593_dup_subs_expected_1 : List (String × String) := []
theorem instr_593_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_593_sections_1, [], [], [], []⟩ = instr_593_dup_subs_expected_1 := by decide +kernel
def instr_593_dup_subs_expected_2 : List (String × String) := [("body:66", "3")]
theorem instr_593_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_593_sections_2, [], [], [], []⟩ = instr_593_dup_subs_expected_2 := by decide +kernel
def instr_593_dup_subs_expected_3 : List (String × String) := []
theorem instr_593_dup_subs_3 : duplicateSubPaths ⟨"", "", 0, instr_593_sections_3, [], [], [], []⟩ = instr_593_dup_subs_expected_3 := by decide +kernel
def instr_593_dup_subs_expected_4 : List (String × String) := []
theorem instr_593_dup_subs_4 : duplicateSubPaths ⟨"", "", 0, instr_593_sections_4, [], [], [], []⟩ = instr_593_dup_subs_expected_4 := by decide +kernel
def instr_593_dup_subs_expected_5 : List (String × String) := []
theorem instr_593_dup_subs_5 : duplicateSubPaths ⟨"", "", 0, instr_593_sections_5, [], [], [], []⟩ = instr_593_dup_subs_expected_5 := by decide +kernel
theorem instr_593_dup_subs : duplicateSubPaths instr_593 = instr_593_dup_subs_expected_0 ++ (instr_593_dup_subs_expected_1 ++ (instr_593_dup_subs_expected_2 ++ (instr_593_dup_subs_expected_3 ++ (instr_593_dup_subs_expected_4 ++ (instr_593_dup_subs_expected_5))))) := ((splitDupSub instr_593_sections_0 (instr_593_sections_1 ++ (instr_593_sections_2 ++ (instr_593_sections_3 ++ (instr_593_sections_4 ++ (instr_593_sections_5)))))).trans (appEq instr_593_dup_subs_0 ((splitDupSub instr_593_sections_1 (instr_593_sections_2 ++ (instr_593_sections_3 ++ (instr_593_sections_4 ++ (instr_593_sections_5))))).trans (appEq instr_593_dup_subs_1 ((splitDupSub instr_593_sections_2 (instr_593_sections_3 ++ (instr_593_sections_4 ++ (instr_593_sections_5)))).trans (appEq instr_593_dup_subs_2 ((splitDupSub instr_593_sections_3 (instr_593_sections_4 ++ (instr_593_sections_5))).trans (appEq instr_593_dup_subs_3 ((splitDupSub instr_593_sections_4 (instr_593_sections_5)).trans (appEq instr_593_dup_subs_4 instr_593_dup_subs_5))))))))))
theorem instr_593_body_gaps : bodySectionGaps instr_593 = [] := by decide +kernel

-- ORD-XXX-1982: Pakistan Civil Aviation Authority Ordinance, 1982
def instr_594_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:aerodrome", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:airport", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:Director-General", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:licence", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:member", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"3/vi", .inForce⟩, ⟨"3/vii", .inForce⟩, ⟨"3/viii", .inForce⟩, ⟨"3/ix", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩, ⟨"4/iv", .inForce⟩, ⟨"4/v", .inForce⟩, ⟨"4/vi", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/prov", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_594_defs : List String :=
  ["aerodrome", "airport", "Authority", "Board", "Chairman", "Director-General", "licence", "member"]
def instr_594_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 2, "body"⟩, ⟨"body:2", "7", "", 6, 14, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:5", "11", "", 10, 4, "body"⟩, ⟨"body:5", "5", "4/ii", 4, 14, "body"⟩, ⟨"body:5", "5", "9", 4, 22, "body"⟩, ⟨"body:7", "7", "2", 6, 1, "body"⟩, ⟨"body:9", "5", "7", 4, 20, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:21", "18", "", 17, 5, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:21", "21", "2", 20, 1, "body"⟩]
def instr_594_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-I-1894", 5), ("body:11", "ORD-LIV-1965", 719), ("body:13", "ACT-XLV-1860", 399), ("body:16", "ACT-XIX-1974", 369), ("body:19", "ACT-IX-1914", 108), ("body:22", "Wealth Tax Act, 1963", 962), ("body:22", "Income-tax Ordinance, 1979", 962), ("body:23", "Industrial Relations Ordinance, 1969", 962)]
def instr_594_defRefs : List (String × String × Nat) :=
  []
def instr_594 : Instr :=
  { code := "ORD-XXX-1982",
    title := "Pakistan Civil Aviation Authority Ordinance, 1982",
    year := 1982,
    sections := instr_594_sections,
    defs := instr_594_defs,
    internalRefs := instr_594_internalRefs,
    externalRefs := instr_594_externalRefs,
    defRefs := instr_594_defRefs }
theorem instr_594_missing_sec : internalMissingSectionFaults instr_594 = [] := by decide +kernel
theorem instr_594_omitted_sec : internalOmittedSectionFaults instr_594 = [] := by decide +kernel
theorem instr_594_missing_sub : internalMissingSubFaults instr_594 = [] := by decide +kernel
theorem instr_594_omitted_sub : internalOmittedSubFaults instr_594 = [] := by decide +kernel
theorem instr_594_external : externalFaults statuteIndex statuteIndexTree instr_594 = [("body:22", "Wealth Tax Act, 1963"), ("body:22", "Income-tax Ordinance, 1979"), ("body:23", "Industrial Relations Ordinance, 1969")] := by decide +kernel
theorem instr_594_defrefs : defRefFaults instr_594 = [] := by decide +kernel
theorem instr_594_dup_secs : duplicateSectionKeys instr_594 = [] := by decide +kernel
theorem instr_594_dup_subs : duplicateSubPaths instr_594 = [] := by decide +kernel
theorem instr_594_body_gaps : bodySectionGaps instr_594 = [] := by decide +kernel

-- ACT-X-2017: Pakistan Climate Change Act, 2017
def instr_595_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:adaptation", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:climate change", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:greenhouse gas", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:mitigation", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:Tribunal", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩]
def instr_595_defs : List String :=
  ["adaptation", "Authority", "Council", "climate change", "Fund", "Government", "greenhouse gas", "mitigation", "prescribed", "regulations", "rules", "Schedule", "Tribunal"]
def instr_595_internalRefs : List InternalRef :=
  [⟨"body:2", "5", "", 4, 8, "body"⟩, ⟨"body:2", "3", "", 2, 14, "body"⟩, ⟨"body:2", "12", "", 11, 10, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:11", "7", "", 6, 4, "body"⟩, ⟨"body:13", "12", "3", 11, 5, "body"⟩, ⟨"body:13", "13", "3", 12, 5, "body"⟩]
def instr_595_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIV-1997", 624), ("body:2", "ACT-XXXIV-1997", 624), ("body:3", "ACT-XXIV-2010", 538)]
def instr_595_defRefs : List (String × String × Nat) :=
  []
def instr_595 : Instr :=
  { code := "ACT-X-2017",
    title := "Pakistan Climate Change Act, 2017",
    year := 2017,
    sections := instr_595_sections,
    defs := instr_595_defs,
    internalRefs := instr_595_internalRefs,
    externalRefs := instr_595_externalRefs,
    defRefs := instr_595_defRefs }
theorem instr_595_missing_sec : internalMissingSectionFaults instr_595 = [] := by decide +kernel
theorem instr_595_omitted_sec : internalOmittedSectionFaults instr_595 = [] := by decide +kernel
theorem instr_595_missing_sub : internalMissingSubFaults instr_595 = [] := by decide +kernel
theorem instr_595_omitted_sub : internalOmittedSubFaults instr_595 = [] := by decide +kernel
theorem instr_595_external : externalFaults statuteIndex statuteIndexTree instr_595 = [] := by decide +kernel
theorem instr_595_defrefs : defRefFaults instr_595 = [] := by decide +kernel
theorem instr_595_dup_secs : duplicateSectionKeys instr_595 = [] := by decide +kernel
theorem instr_595_dup_subs : duplicateSubPaths instr_595 = [] := by decide +kernel
theorem instr_595_body_gaps : bodySectionGaps instr_595 = [] := by decide +kernel

-- ACT-XVIII-1973: Pakistan Coast Guards Act, 1973
def instr_596_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .omitted, []⟩]
def instr_596_defs : List String :=
  []
def instr_596_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 4, "body"⟩, ⟨"body:2", "4", "", 3, 4, "body"⟩, ⟨"body:2", "4", "", 3, 4, "body"⟩, ⟨"body:2", "3", "", 2, 4, "body"⟩, ⟨"body:2", "4", "", 3, 4, "body"⟩, ⟨"body:5", "4", "", 3, 4, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:8", "8", "2", 7, 1, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:18", "4", "", 3, 4, "body"⟩]
def instr_596_externalRefs : List (String × String × Nat) :=
  [("body:8", "ACT-XXXIX-1952", 632), ("body:14", "ACT-IV-1969", 87), ("body:14", "ACT-V-1861", 161), ("body:14", "ACT-V-1898", 164), ("body:15", "ACT-IV-1969", 87)]
def instr_596_defRefs : List (String × String × Nat) :=
  []
def instr_596 : Instr :=
  { code := "ACT-XVIII-1973",
    title := "Pakistan Coast Guards Act, 1973",
    year := 1973,
    sections := instr_596_sections,
    defs := instr_596_defs,
    internalRefs := instr_596_internalRefs,
    externalRefs := instr_596_externalRefs,
    defRefs := instr_596_defRefs }
theorem instr_596_missing_sec : internalMissingSectionFaults instr_596 = [] := by decide +kernel
theorem instr_596_omitted_sec : internalOmittedSectionFaults instr_596 = [] := by decide +kernel
theorem instr_596_missing_sub : internalMissingSubFaults instr_596 = [] := by decide +kernel
theorem instr_596_omitted_sub : internalOmittedSubFaults instr_596 = [] := by decide +kernel
theorem instr_596_external : externalFaults statuteIndex statuteIndexTree instr_596 = [] := by decide +kernel
theorem instr_596_defrefs : defRefFaults instr_596 = [] := by decide +kernel
theorem instr_596_dup_secs : duplicateSectionKeys instr_596 = [] := by decide +kernel
theorem instr_596_dup_subs : duplicateSubPaths instr_596 = [] := by decide +kernel
theorem instr_596_body_gaps : bodySectionGaps instr_596 = [] := by decide +kernel

-- ACT-III-1906: Pakistan Coinage Act,1906
def instr_597_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:the Mint", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:remedy", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:standard weight", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "4", .repealed, []⟩,
   ⟨"body", "5", .repealed, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .omitted, []⟩,
   ⟨"body", "9", .omitted, []⟩,
   ⟨"body", "10", .repealed, []⟩,
   ⟨"body", "11", .repealed, []⟩,
   ⟨"body", "12", .repealed, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/a/iv", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩, ⟨"2/b/iv", .inForce⟩, ⟨"2/b/v", .inForce⟩]⟩,
   ⟨"body", "14", .omitted, []⟩,
   ⟨"body", "15", .repealed, []⟩,
   ⟨"body", "15A", .inForce, []⟩,
   ⟨"body", "15AA", .inForce, []⟩,
   ⟨"body", "15B", .omitted, []⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .repealed, []⟩]
def instr_597_defs : List String :=
  ["the Mint", "prescribed", "remedy", "standard weight"]
def instr_597_internalRefs : List InternalRef :=
  [⟨"body:7", "6", "", 5, 0, "body"⟩, ⟨"body:13", "6", "", 5, 0, "body"⟩, ⟨"body:15A", "13", "", 12, 15, "body"⟩, ⟨"body:17", "16", "a", 18, 0, "body"⟩, ⟨"body:18", "16", "b", 18, 1, "body"⟩, ⟨"body:19", "16", "a", 18, 0, "body"⟩, ⟨"body:19", "16", "b", 18, 1, "body"⟩, ⟨"body:19", "18", "a", 20, 0, "body"⟩, ⟨"body:19", "17", "", 19, 2, "body"⟩, ⟨"body:21", "16", "", 18, 2, "body"⟩, ⟨"body:21", "20", "", 22, 0, "body"⟩, ⟨"body:21", "17", "a", 19, 0, "body"⟩]
def instr_597_externalRefs : List (String × String × Nat) :=
  []
def instr_597_defRefs : List (String × String × Nat) :=
  []
def instr_597 : Instr :=
  { code := "ACT-III-1906",
    title := "Pakistan Coinage Act,1906",
    year := 1906,
    sections := instr_597_sections,
    defs := instr_597_defs,
    internalRefs := instr_597_internalRefs,
    externalRefs := instr_597_externalRefs,
    defRefs := instr_597_defRefs }
theorem instr_597_missing_sec : internalMissingSectionFaults instr_597 = [] := by decide +kernel
theorem instr_597_omitted_sec : internalOmittedSectionFaults instr_597 = [] := by decide +kernel
theorem instr_597_missing_sub : internalMissingSubFaults instr_597 = [] := by decide +kernel
theorem instr_597_omitted_sub : internalOmittedSubFaults instr_597 = [] := by decide +kernel
theorem instr_597_external : externalFaults statuteIndex statuteIndexTree instr_597 = [] := by decide +kernel
theorem instr_597_defrefs : defRefFaults instr_597 = [] := by decide +kernel
theorem instr_597_dup_secs : duplicateSectionKeys instr_597 = [] := by decide +kernel
theorem instr_597_dup_subs : duplicateSubPaths instr_597 = [] := by decide +kernel
theorem instr_597_body_gaps : bodySectionGaps instr_597 = [] := by decide +kernel

-- ORD-XX-1962: Pakistan College of Physicians and Surgeons Ordinance, I962
def instr_598_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:College", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Fellow", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩]
def instr_598_defs : List String :=
  ["College", "Council", "Fellow", "prescribed"]
def instr_598_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 2, "body"⟩, ⟨"body:2", "6", "", 5, 7, "body"⟩, ⟨"body:2", "19", "", 18, 0, "body"⟩, ⟨"body:4", "3", "", 2, 2, "body"⟩, ⟨"body:4", "9", "2/g", 8, 8, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "2", 9, 1, "body"⟩]
def instr_598_externalRefs : List (String × String × Nat) :=
  [("body:17", "ACT-XLV-1860", 399)]
def instr_598_defRefs : List (String × String × Nat) :=
  []
def instr_598 : Instr :=
  { code := "ORD-XX-1962",
    title := "Pakistan College of Physicians and Surgeons Ordinance, I962",
    year := 1962,
    sections := instr_598_sections,
    defs := instr_598_defs,
    internalRefs := instr_598_internalRefs,
    externalRefs := instr_598_externalRefs,
    defRefs := instr_598_defRefs }
theorem instr_598_missing_sec : internalMissingSectionFaults instr_598 = [] := by decide +kernel
theorem instr_598_omitted_sec : internalOmittedSectionFaults instr_598 = [] := by decide +kernel
theorem instr_598_missing_sub : internalMissingSubFaults instr_598 = [] := by decide +kernel
theorem instr_598_omitted_sub : internalOmittedSubFaults instr_598 = [] := by decide +kernel
theorem instr_598_external : externalFaults statuteIndex statuteIndexTree instr_598 = [] := by decide +kernel
theorem instr_598_defrefs : defRefFaults instr_598 = [] := by decide +kernel
theorem instr_598_dup_secs : duplicateSectionKeys instr_598 = [] := by decide +kernel
theorem instr_598_dup_subs : duplicateSubPaths instr_598 = [] := by decide +kernel
theorem instr_598_body_gaps : bodySectionGaps instr_598 = [] := by decide +kernel

-- ACT-IX-2017: Pakistan Commissions of Inquiry Act, 2017
def instr_599_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:CrPC", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:PPC", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_599_defs : List String :=
  ["Commission", "Chairperson", "CrPC", "PPC", "rules"]
def instr_599_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 8, "body"⟩]
def instr_599_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:2", "ACT-V-1898", 164), ("body:2", "ACT-XLV-1860", 399), ("body:4", "ACT-V-1908", 165), ("body:5", "ACT-V-1898", 164), ("body:5", "ACT-V-1898", 164), ("body:6", "ACT-V-1898", 164), ("body:6", "ACT-V-1898", 164), ("body:10", "ACT-V-1898", 164), ("body:10", "ACT-V-1908", 165), ("body:19", "Pakistan Commissions of Inquiry Act, 1956", 962), ("body:19", "Pakistan Commissions of Inquiry Act, 1956", 962), ("body:19", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_599_defRefs : List (String × String × Nat) :=
  []
def instr_599 : Instr :=
  { code := "ACT-IX-2017",
    title := "Pakistan Commissions of Inquiry Act, 2017",
    year := 2017,
    sections := instr_599_sections,
    defs := instr_599_defs,
    internalRefs := instr_599_internalRefs,
    externalRefs := instr_599_externalRefs,
    defRefs := instr_599_defRefs }
theorem instr_599_missing_sec : internalMissingSectionFaults instr_599 = [] := by decide +kernel
theorem instr_599_omitted_sec : internalOmittedSectionFaults instr_599 = [] := by decide +kernel
theorem instr_599_missing_sub : internalMissingSubFaults instr_599 = [] := by decide +kernel
theorem instr_599_omitted_sub : internalOmittedSubFaults instr_599 = [] := by decide +kernel
theorem instr_599_external : externalFaults statuteIndex statuteIndexTree instr_599 = [("body:19", "Pakistan Commissions of Inquiry Act, 1956"), ("body:19", "Pakistan Commissions of Inquiry Act, 1956"), ("body:19", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_599_defrefs : defRefFaults instr_599 = [] := by decide +kernel
theorem instr_599_dup_secs : duplicateSectionKeys instr_599 = [] := by decide +kernel
theorem instr_599_dup_subs : duplicateSubPaths instr_599 = [] := by decide +kernel
theorem instr_599_body_gaps : bodySectionGaps instr_599 = [] := by decide +kernel

-- ACT-XIV-2017: Pakistan Council for Science and Technology Act, 2017
def instr_600_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Executive Committee", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:expert committee", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:President", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Resolution", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Vice-President", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_600_defs : List String :=
  ["Board", "Chairperson", "Council", "Executive Committee", "expert committee", "member", "prescribed", "President", "regulations", "Resolution", "Vice-President"]
def instr_600_internalRefs : List InternalRef :=
  [⟨"body:2", "11", "", 10, 8, "body"⟩, ⟨"body:2", "14", "", 13, 2, "body"⟩, ⟨"body:2", "22", "", 21, 7, "body"⟩, ⟨"body:15", "22", "", 21, 7, "body"⟩, ⟨"body:22", "22", "1", 21, 0, "body"⟩]
def instr_600_externalRefs : List (String × String × Nat) :=
  [("body:22", "ACT-LXXI-1973", 151), ("body:23", "ORD-XLIX-2001", 824)]
def instr_600_defRefs : List (String × String × Nat) :=
  []
def instr_600 : Instr :=
  { code := "ACT-XIV-2017",
    title := "Pakistan Council for Science and Technology Act, 2017",
    year := 2017,
    sections := instr_600_sections,
    defs := instr_600_defs,
    internalRefs := instr_600_internalRefs,
    externalRefs := instr_600_externalRefs,
    defRefs := instr_600_defRefs }
theorem instr_600_missing_sec : internalMissingSectionFaults instr_600 = [] := by decide +kernel
theorem instr_600_omitted_sec : internalOmittedSectionFaults instr_600 = [] := by decide +kernel
theorem instr_600_missing_sub : internalMissingSubFaults instr_600 = [] := by decide +kernel
theorem instr_600_omitted_sub : internalOmittedSubFaults instr_600 = [] := by decide +kernel
theorem instr_600_external : externalFaults statuteIndex statuteIndexTree instr_600 = [] := by decide +kernel
theorem instr_600_defrefs : defRefFaults instr_600 = [] := by decide +kernel
theorem instr_600_dup_secs : duplicateSectionKeys instr_600 = [] := by decide +kernel
theorem instr_600_dup_subs : duplicateSubPaths instr_600 = [] := by decide +kernel
theorem instr_600_body_gaps : bodySectionGaps instr_600 = [] := by decide +kernel

-- ORD-IX-1983: Pakistan Council of Architects and Town Planners Ordinance, 1983
def instr_601_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:architect", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:architectural and town planning public organisation", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:bye-law", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Executive Committee", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:institution", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:professional architectural work", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:professional town planning work", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Register", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Vice Chairman", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/ii", .inForce⟩, ⟨"5/iii", .inForce⟩, ⟨"5/iv", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"4/b/iii", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/1", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "partI/1", .inForce, []⟩,
   ⟨"sch1", "partI/2", .inForce, []⟩,
   ⟨"sch1", "partI/3", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch1", "partI/2", .inForce, []⟩,
   ⟨"sch1", "partI/4", .inForce, []⟩,
   ⟨"sch1", "partII", .inForce, [⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "partII/2", .inForce, []⟩,
   ⟨"sch1", "partII/3", .inForce, []⟩,
   ⟨"sch2", "1", .inForce, []⟩,
   ⟨"sch2", "2", .inForce, []⟩,
   ⟨"sch2", "3", .inForce, []⟩,
   ⟨"sch2", "4", .inForce, []⟩,
   ⟨"sch2", "5", .inForce, []⟩,
   ⟨"sch2", "6", .inForce, []⟩,
   ⟨"sch2", "7", .inForce, []⟩,
   ⟨"sch2", "8", .inForce, []⟩,
   ⟨"sch2", "9", .inForce, []⟩,
   ⟨"sch2", "10", .inForce, []⟩,
   ⟨"sch2", "11", .inForce, []⟩,
   ⟨"sch2", "12", .inForce, []⟩,
   ⟨"sch2", "13", .inForce, []⟩,
   ⟨"sch2", "14", .inForce, []⟩,
   ⟨"sch2", "15", .inForce, []⟩,
   ⟨"sch2", "16", .inForce, []⟩,
   ⟨"sch2", "17", .inForce, []⟩,
   ⟨"sch2", "18", .inForce, []⟩,
   ⟨"sch2", "19", .inForce, []⟩,
   ⟨"sch2", "20", .inForce, []⟩]
def instr_601_sections_1 : List Section :=
  [⟨"sch2", "21", .inForce, []⟩,
   ⟨"sch2", "22", .inForce, []⟩,
   ⟨"sch2", "23", .inForce, []⟩,
   ⟨"sch2", "24", .inForce, []⟩,
   ⟨"sch2", "25", .inForce, []⟩,
   ⟨"sch2", "26", .inForce, []⟩,
   ⟨"sch2", "27", .inForce, []⟩,
   ⟨"sch2", "28", .inForce, []⟩,
   ⟨"sch2", "29", .inForce, []⟩,
   ⟨"sch2", "30", .inForce, []⟩,
   ⟨"sch2", "31", .inForce, []⟩,
   ⟨"sch2", "32", .inForce, []⟩,
   ⟨"sch2", "33", .inForce, []⟩,
   ⟨"sch2", "34", .inForce, []⟩,
   ⟨"sch2", "35", .inForce, []⟩,
   ⟨"sch2", "36", .inForce, []⟩,
   ⟨"sch2", "37", .inForce, []⟩,
   ⟨"sch2", "38", .inForce, []⟩,
   ⟨"sch2", "39", .inForce, []⟩,
   ⟨"sch2", "40", .inForce, []⟩,
   ⟨"sch2", "41", .inForce, []⟩,
   ⟨"sch2", "partII", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩]⟩,
   ⟨"sch2", "partII/1", .inForce, []⟩,
   ⟨"sch2", "partII/2", .inForce, []⟩,
   ⟨"sch2", "partII/3", .inForce, []⟩,
   ⟨"sch2", "partII/4", .inForce, []⟩,
   ⟨"sch2", "partII/5", .inForce, []⟩,
   ⟨"sch2", "partII/6", .inForce, []⟩,
   ⟨"sch2", "partII/7", .inForce, []⟩,
   ⟨"sch2", "partII/8", .inForce, []⟩,
   ⟨"sch2", "partII/9", .inForce, []⟩,
   ⟨"sch2", "partII/10", .inForce, []⟩,
   ⟨"sch2", "partII/11", .inForce, []⟩,
   ⟨"sch2", "partII/12", .inForce, []⟩,
   ⟨"sch2", "partII/13", .inForce, []⟩,
   ⟨"sch2", "partII/14", .inForce, []⟩]
def instr_601_sections : List Section :=
  instr_601_sections_0 ++ (instr_601_sections_1)
def instr_601_defs : List String :=
  ["architect", "architectural and town planning public organisation", "bye-law", "Chairman", "Council", "Executive Committee", "institution", "member", "prescribed", "professional architectural work", "professional town planning work", "Register", "Registrar", "University", "Vice Chairman"]
def instr_601_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 12, "body"⟩, ⟨"body:2", "16", "", 15, 6, "body"⟩, ⟨"body:3", "3", "4", 2, 3, "body"⟩, ⟨"body:4", "3", "5/i", 2, 5, "body"⟩, ⟨"body:4", "3", "5/ii", 2, 6, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "2", 3, 1, "body"⟩, ⟨"body:6", "6", "1/a", 5, 1, "body"⟩, ⟨"body:7", "3", "5", 2, 4, "body"⟩, ⟨"body:9", "3", "5", 2, 4, "body"⟩, ⟨"body:9", "9", "2", 8, 1, "body"⟩, ⟨"body:9", "9", "3", 8, 6, "body"⟩, ⟨"body:9", "9", "2", 8, 1, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:16", "28", "1", 27, 0, "body"⟩, ⟨"body:16", "16", "3", 15, 4, "body"⟩, ⟨"body:18", "17", "2", 16, 1, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:19", "22", "7", 21, 15, "body"⟩, ⟨"body:19", "19", "1/b", 18, 2, "body"⟩, ⟨"body:23", "22", "7", 21, 15, "body"⟩, ⟨"body:26", "22", "", 21, 15, "body"⟩, ⟨"body:26", "26", "3", 25, 10, "body"⟩, ⟨"body:29", "26", "3", 25, 10, "body"⟩, ⟨"body:30", "26", "3", 25, 10, "body"⟩, ⟨"body:30", "27", "", 26, 0, "body"⟩, ⟨"body:30", "28", "", 27, 6, "body"⟩, ⟨"body:30", "29", "", 28, 0, "body"⟩, ⟨"body:31", "28", "", 27, 6, "body"⟩]
def instr_601_externalRefs : List (String × String × Nat) :=
  [("body:24", "ACT-V-1908", 165), ("body:24", "ACT-XLV-1860", 399), ("body:24", "ACT-XLV-1860", 399), ("body:24", "ACT-V-1898", 164), ("body:24", "ACT-V-1898", 164), ("body:24", "Evidence Act, 1872", 962), ("body:25", "ORD-X-1961", 775), ("body:32", "ACT-V-1908", 165)]
def instr_601_defRefs : List (String × String × Nat) :=
  []
def instr_601 : Instr :=
  { code := "ORD-IX-1983",
    title := "Pakistan Council of Architects and Town Planners Ordinance, 1983",
    year := 1983,
    sections := instr_601_sections,
    defs := instr_601_defs,
    internalRefs := instr_601_internalRefs,
    externalRefs := instr_601_externalRefs,
    defRefs := instr_601_defRefs }
theorem instr_601_missing_sec : internalMissingSectionFaults instr_601 = [] := by decide +kernel
theorem instr_601_omitted_sec : internalOmittedSectionFaults instr_601 = [] := by decide +kernel
theorem instr_601_missing_sub : internalMissingSubFaults instr_601 = [("body:19", "22", "7"), ("body:23", "22", "7")] := by decide +kernel
theorem instr_601_omitted_sub : internalOmittedSubFaults instr_601 = [] := by decide +kernel
theorem instr_601_external : externalFaults statuteIndex statuteIndexTree instr_601 = [("body:24", "Evidence Act, 1872")] := by decide +kernel
theorem instr_601_defrefs : defRefFaults instr_601 = [] := by decide +kernel
theorem instr_601_dup_secs : duplicateSectionKeys instr_601 = ["sch1:partI/2"] := by decide +kernel
def instr_601_dup_subs_expected_0 : List (String × String) := [("body:22", "2"), ("body:22", "3"), ("body:22", "4")]
theorem instr_601_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_601_sections_0, [], [], [], []⟩ = instr_601_dup_subs_expected_0 := by decide +kernel
def instr_601_dup_subs_expected_1 : List (String × String) := []
theorem instr_601_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_601_sections_1, [], [], [], []⟩ = instr_601_dup_subs_expected_1 := by decide +kernel
theorem instr_601_dup_subs : duplicateSubPaths instr_601 = instr_601_dup_subs_expected_0 ++ (instr_601_dup_subs_expected_1) := ((splitDupSub instr_601_sections_0 (instr_601_sections_1)).trans (appEq instr_601_dup_subs_0 instr_601_dup_subs_1))
theorem instr_601_body_gaps : bodySectionGaps instr_601 = [] := by decide +kernel

-- ACT-I-2007: Pakistan Council of Research in Water Resources Act, 2007
def instr_602_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Executive Committee", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:President", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Secretary", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Technical Advisory Committee", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:water resources", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_602_defs : List String :=
  ["Board", "Chairman", "Council", "Executive Committee", "Member", "prescribed", "President", "regulations", "rules", "Secretary", "Technical Advisory Committee", "water resources"]
def instr_602_internalRefs : List InternalRef :=
  [⟨"body:3", "25", "", 24, 5, "body"⟩, ⟨"body:8", "6", "", 5, 0, "body"⟩, ⟨"body:12", "8", "e", 7, 4, "body"⟩, ⟨"body:15", "25", "", 24, 5, "body"⟩]
def instr_602_externalRefs : List (String × String × Nat) :=
  [("body:26", "ORD-XLIX-2001", 824), ("body:27", "Industrial Relations Ordinance, 2002", 962)]
def instr_602_defRefs : List (String × String × Nat) :=
  []
def instr_602 : Instr :=
  { code := "ACT-I-2007",
    title := "Pakistan Council of Research in Water Resources Act, 2007",
    year := 2007,
    sections := instr_602_sections,
    defs := instr_602_defs,
    internalRefs := instr_602_internalRefs,
    externalRefs := instr_602_externalRefs,
    defRefs := instr_602_defRefs }
theorem instr_602_missing_sec : internalMissingSectionFaults instr_602 = [] := by decide +kernel
theorem instr_602_omitted_sec : internalOmittedSectionFaults instr_602 = [] := by decide +kernel
theorem instr_602_missing_sub : internalMissingSubFaults instr_602 = [] := by decide +kernel
theorem instr_602_omitted_sub : internalOmittedSubFaults instr_602 = [] := by decide +kernel
theorem instr_602_external : externalFaults statuteIndex statuteIndexTree instr_602 = [("body:27", "Industrial Relations Ordinance, 2002")] := by decide +kernel
theorem instr_602_defrefs : defRefFaults instr_602 = [] := by decide +kernel
theorem instr_602_dup_secs : duplicateSectionKeys instr_602 = [] := by decide +kernel
theorem instr_602_dup_subs : duplicateSubPaths instr_602 = [] := by decide +kernel
theorem instr_602_body_gaps : bodySectionGaps instr_602 = [] := by decide +kernel

-- ACT-XXX-1973: Pakistan Council of Scientific and Industrial Research Act, 1973
def instr_603_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Governing Body", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:institute", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:registered Council", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "3A", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_603_defs : List String :=
  ["Chairman", "Council", "Governing Body", "institute", "member", "prescribed", "registered Council"]
def instr_603_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:10", "22", "", 22, 6, "body"⟩, ⟨"body:12", "12", "2", 12, 1, "body"⟩, ⟨"body:22", "22", "1", 22, 0, "body"⟩]
def instr_603_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXI-1860", 494), ("body:3A", "Industrial Relations Ordinance, 1969", 962), ("body:22", "ACT-XXI-1860", 494)]
def instr_603_defRefs : List (String × String × Nat) :=
  []
def instr_603 : Instr :=
  { code := "ACT-XXX-1973",
    title := "Pakistan Council of Scientific and Industrial Research Act, 1973",
    year := 1973,
    sections := instr_603_sections,
    defs := instr_603_defs,
    internalRefs := instr_603_internalRefs,
    externalRefs := instr_603_externalRefs,
    defRefs := instr_603_defRefs }
theorem instr_603_missing_sec : internalMissingSectionFaults instr_603 = [] := by decide +kernel
theorem instr_603_omitted_sec : internalOmittedSectionFaults instr_603 = [] := by decide +kernel
theorem instr_603_missing_sub : internalMissingSubFaults instr_603 = [] := by decide +kernel
theorem instr_603_omitted_sub : internalOmittedSubFaults instr_603 = [] := by decide +kernel
theorem instr_603_external : externalFaults statuteIndex statuteIndexTree instr_603 = [("body:3A", "Industrial Relations Ordinance, 1969")] := by decide +kernel
theorem instr_603_defrefs : defRefFaults instr_603 = [] := by decide +kernel
theorem instr_603_dup_secs : duplicateSectionKeys instr_603 = [] := by decide +kernel
theorem instr_603_dup_subs : duplicateSubPaths instr_603 = [] := by decide +kernel
theorem instr_603_body_gaps : bodySectionGaps instr_603 = [] := by decide +kernel

-- ACT-XL-1958: Pakistan Criminal Law Amendment Act, 1958
def instr_604_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:appropriate Government", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:public servant", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Special Judge", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/expl", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .omitted, []⟩]
def instr_604_defs : List String :=
  ["appropriate Government", "public servant", "Special Judge"]
def instr_604_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "1", 2, 0, "body"⟩, ⟨"body:5", "4", "3", 3, 2, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩, ⟨"body:5", "5", "3", 4, 2, "body"⟩, ⟨"body:5", "5", "4", 4, 3, "body"⟩, ⟨"body:6", "4", "1", 3, 0, "body"⟩, ⟨"body:6", "4", "3", 3, 2, "body"⟩, ⟨"body:6", "5", "3", 4, 2, "body"⟩, ⟨"body:6", "5", "4", 4, 3, "body"⟩]
def instr_604_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 399), ("body:3", "ACT-V-1898", 164), ("body:5", "ACT-V-1898", 164), ("body:5", "ACT-V-1898", 164), ("body:5", "ACT-V-1898", 164), ("body:6", "ACT-V-1898", 164), ("body:6", "ACT-V-1898", 164), ("body:6", "ACT-XLV-1860", 399), ("body:6", "ACT-II-1947", 32), ("body:6", "ACT-V-1898", 164), ("body:6", "ACT-V-1898", 164), ("body:6", "ACT-V-1898", 164), ("body:6", "ACT-V-1898", 164), ("body:7", "ACT-XLV-1860", 399), ("body:7", "ACT-XLV-1860", 399), ("body:7", "ACT-XLV-1860", 399), ("body:7", "ACT-XLV-1860", 399), ("body:7", "ACT-XLV-1860", 399), ("body:7", "ACT-XLV-1860", 399), ("body:10", "ACT-V-1898", 164), ("body:10", "ACT-V-1898", 164), ("body:11", "ACT-V-1898", 164), ("body:12", "ACT-V-1898", 164)]
def instr_604_defRefs : List (String × String × Nat) :=
  []
def instr_604 : Instr :=
  { code := "ACT-XL-1958",
    title := "Pakistan Criminal Law Amendment Act, 1958",
    year := 1958,
    sections := instr_604_sections,
    defs := instr_604_defs,
    internalRefs := instr_604_internalRefs,
    externalRefs := instr_604_externalRefs,
    defRefs := instr_604_defRefs }
theorem instr_604_missing_sec : internalMissingSectionFaults instr_604 = [] := by decide +kernel
theorem instr_604_omitted_sec : internalOmittedSectionFaults instr_604 = [] := by decide +kernel
theorem instr_604_missing_sub : internalMissingSubFaults instr_604 = [] := by decide +kernel
theorem instr_604_omitted_sub : internalOmittedSubFaults instr_604 = [] := by decide +kernel
theorem instr_604_external : externalFaults statuteIndex statuteIndexTree instr_604 = [] := by decide +kernel
theorem instr_604_defrefs : defRefFaults instr_604 = [] := by decide +kernel
theorem instr_604_dup_secs : duplicateSectionKeys instr_604 = [] := by decide +kernel
theorem instr_604_dup_subs : duplicateSubPaths instr_604 = [] := by decide +kernel
theorem instr_604_body_gaps : bodySectionGaps instr_604 = [] := by decide +kernel

-- ACT-XXIX-1950: Pakistan Currency Act, 1950
def instr_605_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:Pakistan one-rupee note", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .omitted, []⟩]
def instr_605_defs : List String :=
  ["Pakistan one-rupee note"]
def instr_605_internalRefs : List InternalRef :=
  []
def instr_605_externalRefs : List (String × String × Nat) :=
  [("body:1", "Pakistan Currency Ordinance, 1948", 962), ("body:4", "ACT-XLV-1860", 399), ("body:4", "ACT-XLV-1860", 399), ("body:4", "ACT-XLV-1860", 399), ("body:4", "ACT-XLV-1860", 399)]
def instr_605_defRefs : List (String × String × Nat) :=
  []
def instr_605 : Instr :=
  { code := "ACT-XXIX-1950",
    title := "Pakistan Currency Act, 1950",
    year := 1950,
    sections := instr_605_sections,
    defs := instr_605_defs,
    internalRefs := instr_605_internalRefs,
    externalRefs := instr_605_externalRefs,
    defRefs := instr_605_defRefs }
theorem instr_605_missing_sec : internalMissingSectionFaults instr_605 = [] := by decide +kernel
theorem instr_605_omitted_sec : internalOmittedSectionFaults instr_605 = [] := by decide +kernel
theorem instr_605_missing_sub : internalMissingSubFaults instr_605 = [] := by decide +kernel
theorem instr_605_omitted_sub : internalOmittedSubFaults instr_605 = [] := by decide +kernel
theorem instr_605_external : externalFaults statuteIndex statuteIndexTree instr_605 = [("body:1", "Pakistan Currency Ordinance, 1948")] := by decide +kernel
theorem instr_605_defrefs : defRefFaults instr_605 = [] := by decide +kernel
theorem instr_605_dup_secs : duplicateSectionKeys instr_605 = [] := by decide +kernel
theorem instr_605_dup_subs : duplicateSubPaths instr_605 = [] := by decide +kernel
theorem instr_605_body_gaps : bodySectionGaps instr_605 = [] := by decide +kernel

-- ORD-XIII-2002: Pakistan Electronic Media Regulatory Authority Ordinance (PEMRA), 2002
def instr_606_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:advertisement", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:broadcast media", .inForce⟩, ⟨"ca", .inForce⟩, ⟨"def:broadcast station", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:broadcaster", .inForce⟩, ⟨"da", .inForce⟩, ⟨"def:Cable TV", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"ea", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:channel", .inForce⟩, ⟨"fa", .inForce⟩, ⟨"def:channel provider", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:copyright", .inForce⟩, ⟨"ha", .inForce⟩, ⟨"def:disinformation", .inForce⟩, ⟨"haa", .inForce⟩, ⟨"def:distribution service", .inForce⟩, ⟨"hb", .inForce⟩, ⟨"def:DTH", .inForce⟩, ⟨"hc", .inForce⟩, ⟨"def:electronic media", .inForce⟩, ⟨"hd", .inForce⟩, ⟨"def:electronic media employee", .inForce⟩, ⟨"hd/i", .inForce⟩, ⟨"def:foreign company", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:frequency", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:FAB", .inForce⟩, ⟨"ka", .inForce⟩, ⟨"def:illegal operation", .inForce⟩, ⟨"kb", .inForce⟩, ⟨"def:LMDS", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:media enterprise", .inForce⟩, ⟨"l/la", .inForce⟩, ⟨"def:misinformation", .inForce⟩, ⟨"laa", .inForce⟩, ⟨"def:MMDS", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:licence", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:licensee", .inForce⟩, ⟨"na", .inForce⟩, ⟨"def:newspaper", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:national broadcaster", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:PTA", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:programme", .inForce⟩, ⟨"ta", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"ua", .inForce⟩, ⟨"def:severe violation", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:teleport", .inForce⟩, ⟨"v/va", .inForce⟩, ⟨"def:timely payment of dues", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:uplinking", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2A/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩]⟩,
   ⟨"body", "20A", .inForce, []⟩,
   ⟨"body", "20B", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/expl", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/prov", .inForce⟩, ⟨"12", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .omitted⟩]⟩,
   ⟨"body", "29A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "29B", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30A", .inForce, []⟩,
   ⟨"body", "30B", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "33A", .inForce, []⟩,
   ⟨"body", "33B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "34A", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_606_sections_1 : List Section :=
  [⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "39A", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩]
def instr_606_sections : List Section :=
  instr_606_sections_0 ++ (instr_606_sections_1)
def instr_606_defs : List String :=
  ["advertisement", "Authority", "broadcast media", "broadcast station", "broadcaster", "Cable TV", "Chairman", "Chairperson", "channel", "channel provider", "copyright", "disinformation", "distribution service", "DTH", "electronic media", "electronic media employee", "foreign company", "frequency", "FAB", "illegal operation", "LMDS", "media enterprise", "misinformation", "MMDS", "licence", "licensee", "newspaper", "member", "national broadcaster", "PTA", "person", "prescribed", "programme", "regulations", "rules", "severe violation", "teleport", "timely payment of dues", "uplinking"]
def instr_606_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 4, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:26", "26", "3", 27, 2, "body"⟩, ⟨"body:27", "27", "a", 28, 0, "body"⟩, ⟨"body:29", "29", "1", 30, 0, "body"⟩, ⟨"body:30", "30", "1", 33, 0, "body"⟩, ⟨"body:30", "30", "2", 33, 6, "body"⟩, ⟨"body:33B", "33B", "1", 40, 0, "body"⟩, ⟨"body:34A", "33", "3", 38, 2, "body"⟩, ⟨"body:34A", "33", "4", 38, 3, "body"⟩]
def instr_606_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XXXIV-1962", 923), ("body:2", "ACT-XVII-1996", 454), ("body:2", "ORD-XCVIII-2002", 783), ("body:2", "ACT-XVII-1996", 454), ("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:12", "ACT-XLV-1860", 399), ("body:16", "ORD-X-1961", 775), ("body:20", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:32", "the Constitution", 962), ("body:35", "ACT-V-1898", 164)]
def instr_606_defRefs : List (String × String × Nat) :=
  []
def instr_606 : Instr :=
  { code := "ORD-XIII-2002",
    title := "Pakistan Electronic Media Regulatory Authority Ordinance (PEMRA), 2002",
    year := 2002,
    sections := instr_606_sections,
    defs := instr_606_defs,
    internalRefs := instr_606_internalRefs,
    externalRefs := instr_606_externalRefs,
    defRefs := instr_606_defRefs }
theorem instr_606_missing_sec : internalMissingSectionFaults instr_606 = [] := by decide +kernel
theorem instr_606_omitted_sec : internalOmittedSectionFaults instr_606 = [] := by decide +kernel
theorem instr_606_missing_sub : internalMissingSubFaults instr_606 = [] := by decide +kernel
theorem instr_606_omitted_sub : internalOmittedSubFaults instr_606 = [] := by decide +kernel
theorem instr_606_external : externalFaults statuteIndex statuteIndexTree instr_606 = [("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:20", "the Constitution of the Islamic Republic of Pakistan"), ("body:32", "the Constitution")] := by decide +kernel
theorem instr_606_defrefs : defRefFaults instr_606 = [] := by decide +kernel
theorem instr_606_dup_secs : duplicateSectionKeys instr_606 = [] := by decide +kernel
def instr_606_dup_subs_expected_0 : List (String × String) := []
theorem instr_606_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_606_sections_0, [], [], [], []⟩ = instr_606_dup_subs_expected_0 := by decide +kernel
def instr_606_dup_subs_expected_1 : List (String × String) := []
theorem instr_606_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_606_sections_1, [], [], [], []⟩ = instr_606_dup_subs_expected_1 := by decide +kernel
theorem instr_606_dup_subs : duplicateSubPaths instr_606 = instr_606_dup_subs_expected_0 ++ (instr_606_dup_subs_expected_1) := ((splitDupSub instr_606_sections_0 (instr_606_sections_1)).trans (appEq instr_606_dup_subs_0 instr_606_dup_subs_1))
theorem instr_606_body_gaps : bodySectionGaps instr_606 = [] := by decide +kernel

-- ACT-V-1976: Pakistan Engineering Council Act (PEC), 1975
def instr_607_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Accreditation Committee", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:accredited engineering qualification", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:bye-laws", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Constructor", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:consulting engineer", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:continued professional development", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:creativity", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:engineering institution", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:engineering products'", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:engineering profession", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:engineering public organization", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:engineering services", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:engineering university", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:enrolment committee", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:Governing Body", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:learned societies", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:Management Committee", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:Operator", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:professional engineer", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:professional engineering bodies'", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:professional engineering work", .inForce⟩, ⟨"xxv/a", .inForce⟩, ⟨"xxv/b", .inForce⟩, ⟨"xxv/c", .inForce⟩, ⟨"xxv/d", .inForce⟩, ⟨"xxv/e", .inForce⟩, ⟨"xxv/f", .inForce⟩, ⟨"xxv/g", .inForce⟩, ⟨"xxv/h", .inForce⟩, ⟨"xxv/i", .inForce⟩, ⟨"xxv/j", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:Register", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:registered engineer", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:registered", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"def:Senior Vice-Chairman", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"def:Think Tank", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"def:Think Tank Committees", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"def:Subsidiary", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "3A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/ea", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/k/i", .inForce⟩, ⟨"2/k/ii", .inForce⟩, ⟨"2/k/iii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "9A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .omitted⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"4/b/iii", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7A", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_607_sections_1 : List Section :=
  [⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩,
   ⟨"body", "25A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5A", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "29A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "30A", .inForce, []⟩,
   ⟨"body", "30B", .inForce, []⟩,
   ⟨"body", "31", .omitted, []⟩]
def instr_607_sections : List Section :=
  instr_607_sections_0 ++ (instr_607_sections_1)
def instr_607_defs : List String :=
  ["Accreditation Committee", "accredited engineering qualification", "bye-laws", "Chairman", "Constructor", "consulting engineer", "continued professional development", "Council", "creativity", "engineering institution", "engineering products'", "engineering profession", "engineering public organization", "engineering services", "engineering university", "enrolment committee", "Governing Body", "learned societies", "Management Committee", "member", "Operator", "prescribed", "professional engineer", "professional engineering bodies'", "professional engineering work", "Register", "registered engineer", "registered", "Registrar", "Senior Vice-Chairman", "Think Tank", "Think Tank Committees", "University", "Subsidiary"]
def instr_607_internalRefs : List InternalRef :=
  [⟨"body:2", "14", "1", 15, 0, "body"⟩, ⟨"body:2", "3", "", 2, 8, "body"⟩, ⟨"body:2", "17", "1", 18, 0, "body"⟩, ⟨"body:2", "16", "", 17, 5, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "3", 2, 2, "body"⟩, ⟨"body:6", "6", "1/a", 6, 1, "body"⟩, ⟨"body:7", "3", "4", 2, 3, "body"⟩, ⟨"body:9", "9", "2/i", 9, 11, "body"⟩, ⟨"body:12", "12", "1", 13, 0, "body"⟩, ⟨"body:16", "16", "3", 17, 2, "body"⟩, ⟨"body:17", "17", "2", 18, 1, "body"⟩, ⟨"body:18", "17", "1", 18, 0, "body"⟩, ⟨"body:18", "18", "1", 19, 0, "body"⟩, ⟨"body:19", "17", "2", 18, 1, "body"⟩, ⟨"body:19", "22", "7", 23, 12, "body"⟩, ⟨"body:19", "19", "1/b", 20, 2, "body"⟩, ⟨"body:20", "22", "7", 23, 12, "body"⟩, ⟨"body:20", "20", "1", 21, 0, "body"⟩, ⟨"body:20", "20", "2", 21, 1, "body"⟩, ⟨"body:22", "22", "7", 23, 12, "body"⟩, ⟨"body:28", "27", "1", 29, 0, "body"⟩, ⟨"body:28", "27", "1", 29, 0, "body"⟩, ⟨"body:29", "27", "", 29, 8, "body"⟩, ⟨"body:29A", "29A", "1", 32, 0, "body"⟩, ⟨"body:29A", "29A", "1", 32, 0, "body"⟩]
def instr_607_externalRefs : List (String × String × Nat) :=
  [("body:20", "PO-X-1984", 961), ("body:23", "ACT-V-1908", 165), ("body:23", "ACT-XLV-1860", 399), ("body:23", "ACT-XLV-1860", 399), ("body:23", "ACT-V-1898", 164), ("body:23", "ACT-V-1898", 164), ("body:23", "PO-X-1984", 961), ("body:24", "ORD-X-1961", 775), ("body:30", "ACT-V-1908", 165), ("body:30B", "Pakistan Engineering Council (Amendment) Act, 2009", 962)]
def instr_607_defRefs : List (String × String × Nat) :=
  []
def instr_607 : Instr :=
  { code := "ACT-V-1976",
    title := "Pakistan Engineering Council Act (PEC), 1975",
    year := 1975,
    sections := instr_607_sections,
    defs := instr_607_defs,
    internalRefs := instr_607_internalRefs,
    externalRefs := instr_607_externalRefs,
    defRefs := instr_607_defRefs }
theorem instr_607_missing_sec : internalMissingSectionFaults instr_607 = [] := by decide +kernel
theorem instr_607_omitted_sec : internalOmittedSectionFaults instr_607 = [] := by decide +kernel
theorem instr_607_missing_sub : internalMissingSubFaults instr_607 = [] := by decide +kernel
theorem instr_607_omitted_sub : internalOmittedSubFaults instr_607 = [] := by decide +kernel
theorem instr_607_external : externalFaults statuteIndex statuteIndexTree instr_607 = [("body:30B", "Pakistan Engineering Council (Amendment) Act, 2009")] := by decide +kernel
theorem instr_607_defrefs : defRefFaults instr_607 = [] := by decide +kernel
theorem instr_607_dup_secs : duplicateSectionKeys instr_607 = [] := by decide +kernel
def instr_607_dup_subs_expected_0 : List (String × String) := []
theorem instr_607_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_607_sections_0, [], [], [], []⟩ = instr_607_dup_subs_expected_0 := by decide +kernel
def instr_607_dup_subs_expected_1 : List (String × String) := []
theorem instr_607_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_607_sections_1, [], [], [], []⟩ = instr_607_dup_subs_expected_1 := by decide +kernel
theorem instr_607_dup_subs : duplicateSubPaths instr_607 = instr_607_dup_subs_expected_0 ++ (instr_607_dup_subs_expected_1) := ((splitDupSub instr_607_sections_0 (instr_607_sections_1)).trans (appEq instr_607_dup_subs_0 instr_607_dup_subs_1))
theorem instr_607_body_gaps : bodySectionGaps instr_607 = [] := by decide +kernel

-- ACT-XXXIV-1997: Pakistan Environmental Protection Act, 1997
def instr_608_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:adverse environmental effect", .inForce⟩, ⟨"i/a", .inForce⟩, ⟨"i/b", .inForce⟩, ⟨"i/c", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:agricultural waste", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:air pollutant", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:biological diversity", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:discharge", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:ecosystem", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:effluent", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:emission standards", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:environment", .inForce⟩, ⟨"x/a", .inForce⟩, ⟨"x/b", .inForce⟩, ⟨"x/c", .inForce⟩, ⟨"x/d", .inForce⟩, ⟨"x/e", .inForce⟩, ⟨"x/f", .inForce⟩, ⟨"x/g", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:environmental impact assessment", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:Environmental Magistrate", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:Environmental Tribunal", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:factory", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:Federal Agency", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:Government Agency", .inForce⟩, ⟨"xvii/a", .inForce⟩, ⟨"xvii/b", .inForce⟩, ⟨"xvii/c", .inForce⟩, ⟨"xvii/d", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:hazardous substance", .inForce⟩, ⟨"xviii/a", .inForce⟩, ⟨"xviii/b", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:hazardous waste", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:historic waters", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:hospital waste", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:industrial activity", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:industrial waste", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:initial environmental examination", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:local authority", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:local council", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:motor vehicle", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:municipal waste", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"def:National Environmental Quality Standards", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"def:noise", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"def:nuclear waste", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"def:pollution", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xxxv", .inForce⟩, ⟨"def:project", .inForce⟩, ⟨"xxxv/a", .inForce⟩, ⟨"xxxv/b", .inForce⟩, ⟨"xxxv/c", .inForce⟩, ⟨"xxxv/d", .inForce⟩, ⟨"xxxv/e", .inForce⟩, ⟨"xxxv/f", .inForce⟩, ⟨"xxxvi", .inForce⟩, ⟨"def:proponent", .inForce⟩, ⟨"xxxvii", .inForce⟩, ⟨"def:Provincial Agency", .inForce⟩, ⟨"xxxviii", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"xxxix", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"xl", .inForce⟩, ⟨"def:sewage", .inForce⟩, ⟨"xli", .inForce⟩, ⟨"def:standards", .inForce⟩, ⟨"xlii", .inForce⟩, ⟨"def:sustainable development", .inForce⟩, ⟨"xliii", .inForce⟩, ⟨"xliv", .inForce⟩, ⟨"def:vessel", .inForce⟩, ⟨"xlv", .inForce⟩, ⟨"def:waste", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/g/i", .inForce⟩, ⟨"1/g/ii", .inForce⟩, ⟨"1/g/iii", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/d/i", .inForce⟩, ⟨"2/d/ii", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_608_sections_1 : List Section :=
  [⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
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
   ⟨"sch1", "14", .inForce, []⟩]
def instr_608_sections : List Section :=
  instr_608_sections_0 ++ (instr_608_sections_1)
def instr_608_defs : List String :=
  ["adverse environmental effect", "agricultural waste", "air pollutant", "biological diversity", "Council", "discharge", "ecosystem", "effluent", "emission standards", "environment", "environmental impact assessment", "Environmental Magistrate", "Environmental Tribunal", "factory", "Federal Agency", "Government Agency", "hazardous substance", "hazardous waste", "historic waters", "hospital waste", "industrial activity", "industrial waste", "initial environmental examination", "local authority", "local council", "motor vehicle", "municipal waste", "National Environmental Quality Standards", "noise", "nuclear waste", "person", "pollution", "prescribed", "project", "proponent", "Provincial Agency", "regulations", "rules", "sewage", "standards", "sustainable development", "vessel", "waste"]
def instr_608_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 12, "body"⟩, ⟨"body:2", "24", "", 23, 5, "body"⟩, ⟨"body:2", "20", "", 19, 8, "body"⟩, ⟨"body:2", "5", "", 4, 6, "body"⟩, ⟨"body:2", "6", "1/e", 5, 5, "body"⟩, ⟨"body:2", "4", "1/c", 3, 3, "body"⟩, ⟨"body:2", "8", "", 7, 6, "body"⟩, ⟨"body:2", "2", "a", 1, 110, "body"⟩, ⟨"body:2", "2", "b", 1, 110, "body"⟩, ⟨"body:2", "2", "c", 1, 110, "body"⟩, ⟨"body:2", "2", "d", 1, 110, "body"⟩, ⟨"body:2", "2", "e", 1, 110, "body"⟩, ⟨"body:2", "2", "f", 1, 110, "body"⟩, ⟨"body:5", "5", "3", 4, 2, "body"⟩, ⟨"body:6", "12", "3", 11, 4, "body"⟩, ⟨"body:7", "7", "f", 6, 5, "body"⟩, ⟨"body:7", "7", "h", 6, 7, "body"⟩, ⟨"body:7", "7", "i", 6, 8, "body"⟩, ⟨"body:7", "7", "j", 6, 9, "body"⟩, ⟨"body:8", "26", "2", 25, 1, "body"⟩, ⟨"body:8", "8", "3", 7, 2, "body"⟩, ⟨"body:10", "9", "3", 8, 5, "body"⟩, ⟨"body:11", "6", "1/g/i", 5, 9, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "3", 10, 2, "body"⟩, ⟨"body:12", "12", "4", 11, 8, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:12", "12", "2", 11, 1, "body"⟩, ⟨"body:12", "12", "3", 11, 4, "body"⟩, ⟨"body:12", "12", "4", 11, 8, "body"⟩, ⟨"body:12", "12", "5", 11, 9, "body"⟩, ⟨"body:12", "12", "3", 11, 4, "body"⟩, ⟨"body:15", "6", "1/g", 5, 8, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:15", "15", "2", 14, 1, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:17", "11", "", 10, 4, "body"⟩, ⟨"body:17", "12", "", 11, 12, "body"⟩, ⟨"body:17", "13", "", 12, 0, "body"⟩, ⟨"body:17", "16", "", 15, 7, "body"⟩, ⟨"body:17", "11", "", 10, 4, "body"⟩, ⟨"body:17", "15", "", 14, 3, "body"⟩, ⟨"body:17", "14", "", 13, 2, "body"⟩, ⟨"body:17", "15", "", 14, 3, "body"⟩, ⟨"body:17", "11", "", 10, 4, "body"⟩, ⟨"body:17", "13", "", 12, 0, "body"⟩, ⟨"body:17", "14", "", 13, 2, "body"⟩, ⟨"body:17", "16", "", 15, 7, "body"⟩, ⟨"body:17", "17", "2", 16, 2, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "2", 16, 2, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "2", 16, 2, "body"⟩, ⟨"body:17", "17", "6", 16, 13, "body"⟩, ⟨"body:17", "17", "7", 16, 14, "body"⟩, ⟨"body:21", "17", "1", 16, 0, "body"⟩, ⟨"body:21", "17", "1", 16, 0, "body"⟩, ⟨"body:21", "21", "2", 20, 1, "body"⟩, ⟨"body:21", "21", "3", 20, 2, "body"⟩, ⟨"body:23", "23", "1", 22, 0, "body"⟩, ⟨"body:24", "17", "2", 16, 2, "body"⟩, ⟨"body:24", "17", "4", 16, 4, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:33", "12", "", 11, 12, "body"⟩]
def instr_608_externalRefs : List (String × String × Nat) :=
  [("body:2", "Territorial Waters and Maritime Zones Act, 1976", 962), ("body:2", "ORD-II-1971", 678), ("body:2", "Territorial Waters and Maritime Zones Act, 1976", 962), ("body:2", "Territorial Waters and Maritime Zones Act, 1976", 962), ("body:7", "ACT-V-1898", 164), ("body:18", "Companies Ordinance, 1984", 962), ("body:18", "ACT-XXI-1860", 494), ("body:18", "Cooperative Societies Act, 1925", 962), ("body:21", "ACT-V-1898", 164), ("body:21", "ACT-V-1908", 165), ("body:21", "ACT-V-1908", 165), ("body:21", "ACT-V-1898", 164), ("body:21", "ACT-XLV-1860", 399), ("body:21", "ACT-XLV-1860", 399), ("body:21", "ACT-V-1898", 164), ("body:21", "ACT-V-1898", 164), ("body:24", "ACT-V-1898", 164), ("body:34", "Pakistan Environmental Protection Ordinance, 1983", 962), ("body:34", "Pakistan Environmental Protection Ordinance, 1983", 962)]
def instr_608_defRefs : List (String × String × Nat) :=
  []
def instr_608 : Instr :=
  { code := "ACT-XXXIV-1997",
    title := "Pakistan Environmental Protection Act, 1997",
    year := 1997,
    sections := instr_608_sections,
    defs := instr_608_defs,
    internalRefs := instr_608_internalRefs,
    externalRefs := instr_608_externalRefs,
    defRefs := instr_608_defRefs }
theorem instr_608_missing_sec : internalMissingSectionFaults instr_608 = [] := by decide +kernel
theorem instr_608_omitted_sec : internalOmittedSectionFaults instr_608 = [] := by decide +kernel
theorem instr_608_missing_sub : internalMissingSubFaults instr_608 = [("body:2", "2", "a"), ("body:2", "2", "b"), ("body:2", "2", "c"), ("body:2", "2", "d"), ("body:2", "2", "e"), ("body:2", "2", "f")] := by decide +kernel
theorem instr_608_omitted_sub : internalOmittedSubFaults instr_608 = [] := by decide +kernel
theorem instr_608_external : externalFaults statuteIndex statuteIndexTree instr_608 = [("body:2", "Territorial Waters and Maritime Zones Act, 1976"), ("body:2", "Territorial Waters and Maritime Zones Act, 1976"), ("body:2", "Territorial Waters and Maritime Zones Act, 1976"), ("body:18", "Companies Ordinance, 1984"), ("body:18", "Cooperative Societies Act, 1925"), ("body:34", "Pakistan Environmental Protection Ordinance, 1983"), ("body:34", "Pakistan Environmental Protection Ordinance, 1983")] := by decide +kernel
theorem instr_608_defrefs : defRefFaults instr_608 = [] := by decide +kernel
theorem instr_608_dup_secs : duplicateSectionKeys instr_608 = [] := by decide +kernel
def instr_608_dup_subs_expected_0 : List (String × String) := []
theorem instr_608_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_608_sections_0, [], [], [], []⟩ = instr_608_dup_subs_expected_0 := by decide +kernel
def instr_608_dup_subs_expected_1 : List (String × String) := []
theorem instr_608_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_608_sections_1, [], [], [], []⟩ = instr_608_dup_subs_expected_1 := by decide +kernel
theorem instr_608_dup_subs : duplicateSubPaths instr_608 = instr_608_dup_subs_expected_0 ++ (instr_608_dup_subs_expected_1) := ((splitDupSub instr_608_sections_0 (instr_608_sections_1)).trans (appEq instr_608_dup_subs_0 instr_608_dup_subs_1))
theorem instr_608_body_gaps : bodySectionGaps instr_608 = [] := by decide +kernel

-- ACT-LIII-1952: Pakistan Essential Services (Maintenance) Act, 1952
def instr_609_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:employment", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "7A", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .omitted, []⟩]
def instr_609_defs : List String :=
  ["employment"]
def instr_609_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "2", 2, 1, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "3", "", 2, 5, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "3", "", 2, 5, "body"⟩, ⟨"body:5", "5", "1/b", 4, 2, "body"⟩, ⟨"body:5", "5", "1/b", 4, 2, "body"⟩, ⟨"body:6", "3", "", 2, 5, "body"⟩]
def instr_609_externalRefs : List (String × String × Nat) :=
  [("body:6", "Pakistan Essential Services (Maintenance) (Amendment) Ordinance, 1978", 962), ("body:7", "ACT-V-1898", 164), ("body:7", "ACT-V-1898", 164)]
def instr_609_defRefs : List (String × String × Nat) :=
  []
def instr_609 : Instr :=
  { code := "ACT-LIII-1952",
    title := "Pakistan Essential Services (Maintenance) Act, 1952",
    year := 1952,
    sections := instr_609_sections,
    defs := instr_609_defs,
    internalRefs := instr_609_internalRefs,
    externalRefs := instr_609_externalRefs,
    defRefs := instr_609_defRefs }
theorem instr_609_missing_sec : internalMissingSectionFaults instr_609 = [] := by decide +kernel
theorem instr_609_omitted_sec : internalOmittedSectionFaults instr_609 = [] := by decide +kernel
theorem instr_609_missing_sub : internalMissingSubFaults instr_609 = [] := by decide +kernel
theorem instr_609_omitted_sub : internalOmittedSubFaults instr_609 = [] := by decide +kernel
theorem instr_609_external : externalFaults statuteIndex statuteIndexTree instr_609 = [("body:6", "Pakistan Essential Services (Maintenance) (Amendment) Ordinance, 1978")] := by decide +kernel
theorem instr_609_defrefs : defRefFaults instr_609 = [] := by decide +kernel
theorem instr_609_dup_secs : duplicateSectionKeys instr_609 = [] := by decide +kernel
theorem instr_609_dup_subs : duplicateSubPaths instr_609 = [] := by decide +kernel
theorem instr_609_body_gaps : bodySectionGaps instr_609 = [] := by decide +kernel

-- ACT-XXXV-1997: Pakistan Fish Inspection and Quality Control Act, 1997
def instr_610_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:certificate of quality and origin", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Director-General", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:export", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:fish", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:fish exporter", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:fish inspection", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:fish processing", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Fishery Officer", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Fishery product", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Inspection Committee", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:processing plant", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:quality control", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:registration", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:registration authority", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:unwholesome", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩]⟩]
def instr_610_defs : List String :=
  ["certificate of quality and origin", "Director-General", "export", "fish", "fish exporter", "fish inspection", "fish processing", "Fishery Officer", "Fishery product", "Inspection Committee", "prescribed", "processing plant", "quality control", "registration", "registration authority", "rules", "unwholesome"]
def instr_610_internalRefs : List InternalRef :=
  [⟨"body:2", "5", "", 4, 6, "body"⟩, ⟨"body:6", "3", "", 2, 2, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩]
def instr_610_externalRefs : List (String × String × Nat) :=
  [("body:12", "ACT-V-1898", 164)]
def instr_610_defRefs : List (String × String × Nat) :=
  []
def instr_610 : Instr :=
  { code := "ACT-XXXV-1997",
    title := "Pakistan Fish Inspection and Quality Control Act, 1997",
    year := 1997,
    sections := instr_610_sections,
    defs := instr_610_defs,
    internalRefs := instr_610_internalRefs,
    externalRefs := instr_610_externalRefs,
    defRefs := instr_610_defRefs }
theorem instr_610_missing_sec : internalMissingSectionFaults instr_610 = [] := by decide +kernel
theorem instr_610_omitted_sec : internalOmittedSectionFaults instr_610 = [] := by decide +kernel
theorem instr_610_missing_sub : internalMissingSubFaults instr_610 = [] := by decide +kernel
theorem instr_610_omitted_sub : internalOmittedSubFaults instr_610 = [] := by decide +kernel
theorem instr_610_external : externalFaults statuteIndex statuteIndexTree instr_610 = [] := by decide +kernel
theorem instr_610_defrefs : defRefFaults instr_610 = [] := by decide +kernel
theorem instr_610_dup_secs : duplicateSectionKeys instr_610 = [] := by decide +kernel
theorem instr_610_dup_subs : duplicateSubPaths instr_610 = [] := by decide +kernel
theorem instr_610_body_gaps : bodySectionGaps instr_610 = [] := by decide +kernel

-- ACT-XLIII-2023: Pakistan General Cosmetics Act, 2023
def instr_611_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Analyst", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Association", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Counterfeit cosmetic", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Division concerned", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:expiry date", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:free sale certificate", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:general cosmetic", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:inspector", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:label", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:manufacturing date", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:president", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:PSQCA", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:standards and quality certificate", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:substandard cosmetics", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩]
def instr_611_defs : List String :=
  ["Analyst", "Association", "Authority", "Counterfeit cosmetic", "Division concerned", "expiry date", "free sale certificate", "general cosmetic", "Government", "inspector", "label", "manufacturing date", "Prescribed", "president", "PSQCA", "Rules", "standards and quality certificate", "substandard cosmetics"]
def instr_611_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 5, "body"⟩, ⟨"body:4", "4", "1/a", 3, 1, "body"⟩, ⟨"body:4", "4", "1/b", 3, 2, "body"⟩, ⟨"body:4", "4", "1/c", 3, 3, "body"⟩, ⟨"body:4", "4", "1/d", 3, 4, "body"⟩, ⟨"body:4", "4", "1/a", 3, 1, "body"⟩, ⟨"body:4", "4", "1/b", 3, 2, "body"⟩, ⟨"body:4", "4", "1/c", 3, 3, "body"⟩, ⟨"body:4", "4", "1/d", 3, 4, "body"⟩]
def instr_611_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:2", "ACT-III-2013", 68), ("body:2", "Drug Regulatory Authority of Pakistan Act, 2012", 962), ("body:2", "ACT-VI-1996", 203), ("body:2", "ACT-VI-1996", 203), ("body:2", "ACT-VI-1996", 203), ("body:9", "ACT-XLV-1860", 399), ("body:12", "ACT-XLV-1860", 399), ("body:16", "ACT-XLV-1860", 399)]
def instr_611_defRefs : List (String × String × Nat) :=
  []
def instr_611 : Instr :=
  { code := "ACT-XLIII-2023",
    title := "Pakistan General Cosmetics Act, 2023",
    year := 2023,
    sections := instr_611_sections,
    defs := instr_611_defs,
    internalRefs := instr_611_internalRefs,
    externalRefs := instr_611_externalRefs,
    defRefs := instr_611_defRefs }
theorem instr_611_missing_sec : internalMissingSectionFaults instr_611 = [] := by decide +kernel
theorem instr_611_omitted_sec : internalOmittedSectionFaults instr_611 = [] := by decide +kernel
theorem instr_611_missing_sub : internalMissingSubFaults instr_611 = [] := by decide +kernel
theorem instr_611_omitted_sub : internalOmittedSubFaults instr_611 = [] := by decide +kernel
theorem instr_611_external : externalFaults statuteIndex statuteIndexTree instr_611 = [("body:2", "Drug Regulatory Authority of Pakistan Act, 2012")] := by decide +kernel
theorem instr_611_defrefs : defRefFaults instr_611 = [] := by decide +kernel
theorem instr_611_dup_secs : duplicateSectionKeys instr_611 = [] := by decide +kernel
theorem instr_611_dup_subs : duplicateSubPaths instr_611 = [] := by decide +kernel
theorem instr_611_body_gaps : bodySectionGaps instr_611 = [] := by decide +kernel

-- ORD-XLIV-1960: Pakistan Girl Guides Association Ordinance, 1960
def instr_612_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .omitted, []⟩]
def instr_612_defs : List String :=
  []
def instr_612_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 0, "body"⟩]
def instr_612_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXI-1860", 494), ("body:3", "The Constitution", 962), ("body:3", "Companies Act, 1913", 962), ("body:3", "ACT-XXI-1860", 494)]
def instr_612_defRefs : List (String × String × Nat) :=
  []
def instr_612 : Instr :=
  { code := "ORD-XLIV-1960",
    title := "Pakistan Girl Guides Association Ordinance, 1960",
    year := 1960,
    sections := instr_612_sections,
    defs := instr_612_defs,
    internalRefs := instr_612_internalRefs,
    externalRefs := instr_612_externalRefs,
    defRefs := instr_612_defRefs }
theorem instr_612_missing_sec : internalMissingSectionFaults instr_612 = [] := by decide +kernel
theorem instr_612_omitted_sec : internalOmittedSectionFaults instr_612 = [] := by decide +kernel
theorem instr_612_missing_sub : internalMissingSubFaults instr_612 = [] := by decide +kernel
theorem instr_612_omitted_sub : internalOmittedSubFaults instr_612 = [] := by decide +kernel
theorem instr_612_external : externalFaults statuteIndex statuteIndexTree instr_612 = [("body:3", "The Constitution"), ("body:3", "Companies Act, 1913")] := by decide +kernel
theorem instr_612_defrefs : defRefFaults instr_612 = [] := by decide +kernel
theorem instr_612_dup_secs : duplicateSectionKeys instr_612 = [] := by decide +kernel
theorem instr_612_dup_subs : duplicateSubPaths instr_612 = [] := by decide +kernel
theorem instr_612_body_gaps : bodySectionGaps instr_612 = [] := by decide +kernel

-- ACT-XI-2023: Pakistan Global Institute Act, 2023
def instr_613_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:college", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:constituent college", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Representation Committee", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:Senate", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:teachers", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:Patron", .inForce⟩, ⟨"x", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"1/b/viii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩]
def instr_613_sections_1 : List Section :=
  [⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/n/i", .inForce⟩, ⟨"2/n/ii", .inForce⟩, ⟨"2/n/iii", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩]
def instr_613_sections : List Section :=
  instr_613_sections_0 ++ (instr_613_sections_1)
def instr_613_defs : List String :=
  ["Academic Council", "Authority", "Chancellor", "Chairperson", "college", "constituent college", "Commission", "Dean", "Department", "Faculty", "Government", "prescribed", "Principal", "Representation Committee", "Review Panel", "Schedule", "Search Committee", "Senate", "rules", "Syndicate", "teachers", "Institute", "Patron"]
def instr_613_internalRefs : List InternalRef :=
  [⟨"body:2", "18", "", 17, 15, "body"⟩, ⟨"body:2", "26", "", 25, 3, "body"⟩, ⟨"body:2", "14", "", 13, 10, "body"⟩, ⟨"body:3", "18", "", 17, 15, "body"⟩, ⟨"body:14", "11", "2", 10, 1, "body"⟩, ⟨"body:19", "11", "1", 10, 0, "body"⟩, ⟨"body:19", "26", "", 25, 3, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:19", "19", "1/g", 18, 8, "body"⟩, ⟨"body:19", "19", "1/e", 18, 6, "body"⟩, ⟨"body:19", "19", "1/f", 18, 7, "body"⟩, ⟨"body:20", "28", "", 27, 13, "body"⟩, ⟨"body:20", "29", "", 28, 0, "body"⟩, ⟨"body:21", "25", "", 24, 14, "body"⟩, ⟨"body:21", "21", "1/c", 20, 3, "body"⟩, ⟨"body:23", "25", "", 24, 14, "body"⟩, ⟨"body:28", "28", "1/g", 27, 7, "body"⟩, ⟨"body:28", "28", "1/i", 27, 9, "body"⟩, ⟨"body:31", "27", "", 26, 17, "body"⟩, ⟨"body:31", "28", "", 27, 13, "body"⟩]
def instr_613_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:3", "ORD-LIII-2002", 717), ("body:36", "ACT-XIX-1925", 359)]
def instr_613_defRefs : List (String × String × Nat) :=
  []
def instr_613 : Instr :=
  { code := "ACT-XI-2023",
    title := "Pakistan Global Institute Act, 2023",
    year := 2023,
    sections := instr_613_sections,
    defs := instr_613_defs,
    internalRefs := instr_613_internalRefs,
    externalRefs := instr_613_externalRefs,
    defRefs := instr_613_defRefs }
theorem instr_613_missing_sec : internalMissingSectionFaults instr_613 = [] := by decide +kernel
theorem instr_613_omitted_sec : internalOmittedSectionFaults instr_613 = [] := by decide +kernel
theorem instr_613_missing_sub : internalMissingSubFaults instr_613 = [] := by decide +kernel
theorem instr_613_omitted_sub : internalOmittedSubFaults instr_613 = [] := by decide +kernel
theorem instr_613_external : externalFaults statuteIndex statuteIndexTree instr_613 = [] := by decide +kernel
theorem instr_613_defrefs : defRefFaults instr_613 = [] := by decide +kernel
theorem instr_613_dup_secs : duplicateSectionKeys instr_613 = [] := by decide +kernel
def instr_613_dup_subs_expected_0 : List (String × String) := [("body:2", "e")]
theorem instr_613_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_613_sections_0, [], [], [], []⟩ = instr_613_dup_subs_expected_0 := by decide +kernel
def instr_613_dup_subs_expected_1 : List (String × String) := []
theorem instr_613_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_613_sections_1, [], [], [], []⟩ = instr_613_dup_subs_expected_1 := by decide +kernel
theorem instr_613_dup_subs : duplicateSubPaths instr_613 = instr_613_dup_subs_expected_0 ++ (instr_613_dup_subs_expected_1) := ((splitDupSub instr_613_sections_0 (instr_613_sections_1)).trans (appEq instr_613_dup_subs_0 instr_613_dup_subs_1))
theorem instr_613_body_gaps : bodySectionGaps instr_613 = [] := by decide +kernel

-- ACT-VIII-2016: Pakistan Halal Authority Act, 2016
def instr_614_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Accredited Halal Certification Body", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:article", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:chairperson", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Director General", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Halal", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Halal Certificate", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Halal Certification", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Halal logo", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Halal Standard", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:National Accreditation Body", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:National Standards Body", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:OIC Guidelines", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:process", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩]
def instr_614_sections_1 : List Section :=
  [⟨"sch1", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch1", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch1", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"sch1", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, [⟨"1", .inForce⟩]⟩,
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
   ⟨"sch1", "17", .inForce, []⟩]
def instr_614_sections : List Section :=
  instr_614_sections_0 ++ (instr_614_sections_1)
def instr_614_defs : List String :=
  ["Accredited Halal Certification Body", "article", "Authority", "Board", "chairperson", "Director General", "Government", "Halal", "Halal Certificate", "Halal Certification", "Halal logo", "Halal Standard", "member", "National Accreditation Body", "National Standards Body", "OIC Guidelines", "prescribed", "process", "regulations", "rules"]
def instr_614_internalRefs : List InternalRef :=
  [⟨"body:1", "17", "", 16, 0, "body"⟩, ⟨"body:1", "18", "", 17, 0, "body"⟩, ⟨"body:1", "19", "", 18, 0, "body"⟩, ⟨"body:1", "20", "", 19, 2, "body"⟩, ⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:2", "5", "", 4, 22, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:16", "14", "", 13, 0, "body"⟩, ⟨"body:16", "15", "", 14, 0, "body"⟩, ⟨"body:16", "14", "", 13, 0, "body"⟩, ⟨"body:16", "15", "", 14, 0, "body"⟩, ⟨"body:20", "14", "", 13, 0, "body"⟩, ⟨"body:20", "15", "", 14, 0, "body"⟩, ⟨"body:20", "16", "", 15, 2, "body"⟩, ⟨"body:20", "17", "", 16, 0, "body"⟩, ⟨"body:20", "18", "", 17, 0, "body"⟩, ⟨"body:20", "19", "", 18, 0, "body"⟩, ⟨"body:21", "22", "", 21, 0, "body"⟩, ⟨"body:21", "22", "", 21, 0, "body"⟩, ⟨"body:21", "22", "", 21, 0, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:22", "14", "", 13, 0, "body"⟩, ⟨"body:22", "15", "", 14, 0, "body"⟩, ⟨"body:22", "16", "", 15, 2, "body"⟩, ⟨"body:22", "17", "", 16, 0, "body"⟩, ⟨"body:22", "18", "", 17, 0, "body"⟩, ⟨"body:22", "19", "", 18, 0, "body"⟩, ⟨"body:24", "21", "9", 20, 12, "body"⟩, ⟨"body:25", "25", "1", 24, 0, "body"⟩]
def instr_614_externalRefs : List (String × String × Nat) :=
  [("body:24", "ACT-V-1898", 164), ("body:26", "ACT-XLV-1860", 399)]
def instr_614_defRefs : List (String × String × Nat) :=
  []
def instr_614 : Instr :=
  { code := "ACT-VIII-2016",
    title := "Pakistan Halal Authority Act, 2016",
    year := 2016,
    sections := instr_614_sections,
    defs := instr_614_defs,
    internalRefs := instr_614_internalRefs,
    externalRefs := instr_614_externalRefs,
    defRefs := instr_614_defRefs }
theorem instr_614_missing_sec : internalMissingSectionFaults instr_614 = [] := by decide +kernel
theorem instr_614_omitted_sec : internalOmittedSectionFaults instr_614 = [] := by decide +kernel
theorem instr_614_missing_sub : internalMissingSubFaults instr_614 = [] := by decide +kernel
theorem instr_614_omitted_sub : internalOmittedSubFaults instr_614 = [] := by decide +kernel
theorem instr_614_external : externalFaults statuteIndex statuteIndexTree instr_614 = [] := by decide +kernel
theorem instr_614_defrefs : defRefFaults instr_614 = [] := by decide +kernel
theorem instr_614_dup_secs : duplicateSectionKeys instr_614 = ["sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:5", "sch1:6", "sch1:7", "sch1:8", "sch1:9", "sch1:10", "sch1:11", "sch1:12", "sch1:13"] := by decide +kernel
def instr_614_dup_subs_expected_0 : List (String × String) := []
theorem instr_614_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_614_sections_0, [], [], [], []⟩ = instr_614_dup_subs_expected_0 := by decide +kernel
def instr_614_dup_subs_expected_1 : List (String × String) := [("sch1:5", "a"), ("sch1:5", "b"), ("sch1:5", "c"), ("sch1:5", "a"), ("sch1:5", "b"), ("sch1:5", "a"), ("sch1:5", "b"), ("sch1:5", "c"), ("sch1:5", "d"), ("sch1:5", "e"), ("sch1:5", "a"), ("sch1:5", "b"), ("sch1:5", "a"), ("sch1:5", "b"), ("sch1:5", "c"), ("sch1:5", "d"), ("sch1:5", "a"), ("sch1:5", "b"), ("sch1:5", "c"), ("sch1:5", "d"), ("sch1:5", "e"), ("sch1:5", "f"), ("sch1:5", "g"), ("sch1:5", "h"), ("sch1:5", "i"), ("sch1:5", "a"), ("sch1:5", "b"), ("sch1:5", "a"), ("sch1:5", "b"), ("sch1:5", "a"), ("sch1:5", "b"), ("sch1:5", "c"), ("sch1:5", "d"), ("sch1:5", "e"), ("sch1:5", "a"), ("sch1:5", "b"), ("sch1:5", "a"), ("sch1:5", "b"), ("sch1:5", "a"), ("sch1:5", "b"), ("sch1:5", "c"), ("sch1:5", "d"), ("sch1:5", "e"), ("sch1:5", "f"), ("sch1:5", "g"), ("sch1:5", "h"), ("sch1:5", "i"), ("sch1:5", "a"), ("sch1:5", "b"), ("sch1:5", "c"), ("sch1:5", "d"), ("sch1:5", "e"), ("sch1:5", "f"), ("sch1:5", "a"), ("sch1:5", "b"), ("sch1:5", "a"), ("sch1:5", "b"), ("sch1:5", "a"), ("sch1:5", "b"), ("sch1:5", "a"), ("sch1:5", "b"), ("sch1:5", "c"), ("sch1:5", "a"), ("sch1:5", "b"), ("sch1:5", "c"), ("sch1:5", "a"), ("sch1:5", "b"), ("sch1:5", "a"), ("sch1:5", "b"), ("sch1:5", "c"), ("sch1:5", "d"), ("sch1:5", "a"), ("sch1:5", "b"), ("sch1:5", "c"), ("sch1:5", "d"), ("sch1:12", "a"), ("sch1:12", "b"), ("sch1:12", "a"), ("sch1:12", "b"), ("sch1:12", "c"), ("sch1:12", "a"), ("sch1:12", "b"), ("sch1:12", "c"), ("sch1:12", "d"), ("sch1:12", "e"), ("sch1:12", "f"), ("sch1:13", "a"), ("sch1:13", "b"), ("sch1:13", "a"), ("sch1:13", "b"), ("sch1:13", "c")]
theorem instr_614_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_614_sections_1, [], [], [], []⟩ = instr_614_dup_subs_expected_1 := by decide +kernel
theorem instr_614_dup_subs : duplicateSubPaths instr_614 = instr_614_dup_subs_expected_0 ++ (instr_614_dup_subs_expected_1) := ((splitDupSub instr_614_sections_0 (instr_614_sections_1)).trans (appEq instr_614_dup_subs_0 instr_614_dup_subs_1))
theorem instr_614_body_gaps : bodySectionGaps instr_614 = [] := by decide +kernel

-- ACT-LXXXI-1976: Pakistan Hotels and Restaurants Act, 1976
def instr_615_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:apprentice", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Controller", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:customer", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:fair rates", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:guest", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:hotel", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"g/ii", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:manager", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:owner", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:public rooms", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:restaurant", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:service", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:tourist", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/i/a", .inForce⟩, ⟨"1/i/b", .inForce⟩, ⟨"1/i/c", .inForce⟩, ⟨"1/i/d", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/ii/a", .inForce⟩, ⟨"1/ii/b", .inForce⟩, ⟨"1/ii/c", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iii/a", .inForce⟩, ⟨"1/iii/b", .inForce⟩, ⟨"1/iii/c", .inForce⟩, ⟨"1/iii/d", .inForce⟩, ⟨"1/iii/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩]
def instr_615_defs : List String :=
  ["apprentice", "Committee", "Controller", "customer", "fair rates", "guest", "hotel", "manager", "owner", "prescribed", "public rooms", "restaurant", "service", "tourist"]
def instr_615_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 0, "body"⟩, ⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:2", "10", "", 9, 11, "body"⟩, ⟨"body:8", "5", "", 4, 7, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "3", 13, 2, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "2", 16, 1, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:21", "21", "1/i", 20, 1, "body"⟩, ⟨"body:22", "5", "", 4, 7, "body"⟩, ⟨"body:22", "19", "iv", 18, 3, "body"⟩, ⟨"body:22", "21", "", 20, 17, "body"⟩, ⟨"body:25", "25", "1/a", 24, 1, "body"⟩, ⟨"body:25", "25", "1/b", 24, 2, "body"⟩, ⟨"body:25", "25", "1", 24, 0, "body"⟩, ⟨"body:29", "5", "", 4, 7, "body"⟩]
def instr_615_externalRefs : List (String × String × Nat) :=
  [("body:16", "ACT-XLV-1860", 399), ("body:30", "ACT-XXII-1867", 508), ("body:30", "ACT-LXV-1950", 145), ("body:31", "Pakistan Hotels and Restaurants Ordinance, 1976", 962)]
def instr_615_defRefs : List (String × String × Nat) :=
  []
def instr_615 : Instr :=
  { code := "ACT-LXXXI-1976",
    title := "Pakistan Hotels and Restaurants Act, 1976",
    year := 1976,
    sections := instr_615_sections,
    defs := instr_615_defs,
    internalRefs := instr_615_internalRefs,
    externalRefs := instr_615_externalRefs,
    defRefs := instr_615_defRefs }
theorem instr_615_missing_sec : internalMissingSectionFaults instr_615 = [] := by decide +kernel
theorem instr_615_omitted_sec : internalOmittedSectionFaults instr_615 = [] := by decide +kernel
theorem instr_615_missing_sub : internalMissingSubFaults instr_615 = [] := by decide +kernel
theorem instr_615_omitted_sub : internalOmittedSubFaults instr_615 = [] := by decide +kernel
theorem instr_615_external : externalFaults statuteIndex statuteIndexTree instr_615 = [("body:31", "Pakistan Hotels and Restaurants Ordinance, 1976")] := by decide +kernel
theorem instr_615_defrefs : defRefFaults instr_615 = [] := by decide +kernel
theorem instr_615_dup_secs : duplicateSectionKeys instr_615 = [] := by decide +kernel
theorem instr_615_dup_subs : duplicateSubPaths instr_615 = [] := by decide +kernel
theorem instr_615_body_gaps : bodySectionGaps instr_615 = [] := by decide +kernel

-- ORD-LII-1984: Pakistan Industrial Development Corporation (Dissolution) Ordinance, 1984
def instr_616_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Corporation", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Company", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Managed Company", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:project", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:subsidiary", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_616_defs : List String :=
  ["Corporation", "Company", "Managed Company", "project", "subsidiary"]
def instr_616_internalRefs : List InternalRef :=
  [⟨"body:7", "4", "", 3, 2, "body"⟩]
def instr_616_externalRefs : List (String × String × Nat) :=
  [("body:2", "Pakistan Industrial Development Corporation Ordinance, 1962", 962), ("body:2", "Companies Act, 1913", 962), ("body:2", "Companies Act, 1913", 962), ("body:2", "Companies Act, 1913", 962), ("body:4", "Companies Act, 1913", 962), ("body:7", "Development Corporation Ordinance, 1962", 962)]
def instr_616_defRefs : List (String × String × Nat) :=
  []
def instr_616 : Instr :=
  { code := "ORD-LII-1984",
    title := "Pakistan Industrial Development Corporation (Dissolution) Ordinance, 1984",
    year := 1984,
    sections := instr_616_sections,
    defs := instr_616_defs,
    internalRefs := instr_616_internalRefs,
    externalRefs := instr_616_externalRefs,
    defRefs := instr_616_defRefs }
theorem instr_616_missing_sec : internalMissingSectionFaults instr_616 = [] := by decide +kernel
theorem instr_616_omitted_sec : internalOmittedSectionFaults instr_616 = [] := by decide +kernel
theorem instr_616_missing_sub : internalMissingSubFaults instr_616 = [] := by decide +kernel
theorem instr_616_omitted_sub : internalOmittedSubFaults instr_616 = [] := by decide +kernel
theorem instr_616_external : externalFaults statuteIndex statuteIndexTree instr_616 = [("body:2", "Pakistan Industrial Development Corporation Ordinance, 1962"), ("body:2", "Companies Act, 1913"), ("body:2", "Companies Act, 1913"), ("body:2", "Companies Act, 1913"), ("body:4", "Companies Act, 1913"), ("body:7", "Development Corporation Ordinance, 1962")] := by decide +kernel
theorem instr_616_defrefs : defRefFaults instr_616 = [] := by decide +kernel
theorem instr_616_dup_secs : duplicateSectionKeys instr_616 = [] := by decide +kernel
theorem instr_616_dup_subs : duplicateSubPaths instr_616 = [] := by decide +kernel
theorem instr_616_body_gaps : bodySectionGaps instr_616 = [] := by decide +kernel

-- ACT-XXVIII-1974: Pakistan Industrial Development Corporation (Transfer of Projects and Companies) Act, 1974
def instr_617_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:corporation", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:managed company", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:principal Corporation", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:project", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"def:security", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "14", .omitted, []⟩]
def instr_617_defs : List String :=
  ["corporation", "managed company", "principal Corporation", "project", "security"]
def instr_617_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "2/b", 3, 3, "body"⟩, ⟨"body:5", "4", "2", 3, 1, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:6", "6", "3", 5, 2, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:6", "6", "3", 5, 2, "body"⟩, ⟨"body:7", "6", "", 5, 6, "body"⟩, ⟨"body:7", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "6", "2", 5, 1, "body"⟩, ⟨"body:7", "6", "3", 5, 2, "body"⟩, ⟨"body:8", "6", "", 5, 6, "body"⟩, ⟨"body:8", "6", "", 5, 6, "body"⟩]
def instr_617_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Act, 1913", 962), ("body:2", "Companies Act, 1913", 962), ("body:2", "Economic Reforms Order, 1972", 962), ("body:2", "Pakistan Industrial Development Corporation Ordinance, 1962", 962), ("body:4", "Companies Act, 1913", 962)]
def instr_617_defRefs : List (String × String × Nat) :=
  []
def instr_617 : Instr :=
  { code := "ACT-XXVIII-1974",
    title := "Pakistan Industrial Development Corporation (Transfer of Projects and Companies) Act, 1974",
    year := 1974,
    sections := instr_617_sections,
    defs := instr_617_defs,
    internalRefs := instr_617_internalRefs,
    externalRefs := instr_617_externalRefs,
    defRefs := instr_617_defRefs }
theorem instr_617_missing_sec : internalMissingSectionFaults instr_617 = [] := by decide +kernel
theorem instr_617_omitted_sec : internalOmittedSectionFaults instr_617 = [] := by decide +kernel
theorem instr_617_missing_sub : internalMissingSubFaults instr_617 = [] := by decide +kernel
theorem instr_617_omitted_sub : internalOmittedSubFaults instr_617 = [] := by decide +kernel
theorem instr_617_external : externalFaults statuteIndex statuteIndexTree instr_617 = [("body:2", "Companies Act, 1913"), ("body:2", "Companies Act, 1913"), ("body:2", "Economic Reforms Order, 1972"), ("body:2", "Pakistan Industrial Development Corporation Ordinance, 1962"), ("body:4", "Companies Act, 1913")] := by decide +kernel
theorem instr_617_defrefs : defRefFaults instr_617 = [] := by decide +kernel
theorem instr_617_dup_secs : duplicateSectionKeys instr_617 = [] := by decide +kernel
theorem instr_617_dup_subs : duplicateSubPaths instr_617 = [] := by decide +kernel
theorem instr_617_body_gaps : bodySectionGaps instr_617 = [] := by decide +kernel

-- ACT-LII-2026: Pakistan Infrastructure Development and Assets Management Authority Act, 2026
def instr_618_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:assets", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:construction", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:division concerned", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:infrastructure", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:local government", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:local laws", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:project", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:private sector participant", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:public private partnership", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:road", .inForce⟩, ⟨"1/q/i", .inForce⟩, ⟨"1/q/ii", .inForce⟩, ⟨"1/q/iii", .inForce⟩, ⟨"1/q/iv", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:works", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/xiv", .inForce⟩, ⟨"2/xv", .inForce⟩, ⟨"2/xvi", .inForce⟩, ⟨"2/xvii", .inForce⟩, ⟨"2/xviii", .inForce⟩, ⟨"2/xix", .inForce⟩, ⟨"2/xx", .inForce⟩, ⟨"2/xxi", .inForce⟩, ⟨"2/xxii", .inForce⟩, ⟨"2/xxiii", .inForce⟩, ⟨"2/xxiv", .inForce⟩, ⟨"2/xxv", .inForce⟩, ⟨"2/xxvi", .inForce⟩, ⟨"2/xxvii", .inForce⟩, ⟨"2/xxviii", .inForce⟩, ⟨"2/xxix", .inForce⟩, ⟨"2/xxx", .inForce⟩, ⟨"2/xxxi", .inForce⟩, ⟨"2/xxxii", .inForce⟩, ⟨"2/xxxiii", .inForce⟩, ⟨"2/xxxiv", .inForce⟩, ⟨"2/xxxv", .inForce⟩, ⟨"2/xxxvi", .inForce⟩, ⟨"2/xxxvii", .inForce⟩, ⟨"2/xxxviii", .inForce⟩, ⟨"2/xxxix", .inForce⟩, ⟨"2/xl", .inForce⟩, ⟨"2/xli", .inForce⟩, ⟨"2/xlii", .inForce⟩, ⟨"2/xliii", .inForce⟩, ⟨"2/xliv", .inForce⟩, ⟨"2/xlv", .inForce⟩, ⟨"2/xlvi", .inForce⟩, ⟨"2/xlvii", .inForce⟩, ⟨"2/xlviii", .inForce⟩, ⟨"2/xlix", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/li", .inForce⟩, ⟨"2/liii", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/prov", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩]
def instr_618_defs : List String :=
  ["assets", "Authority", "Chairperson", "construction", "division concerned", "Government", "infrastructure", "local government", "local laws", "member", "person", "prescribed", "project", "private sector participant", "public private partnership", "regulations", "road", "rules", "works"]
def instr_618_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 3, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "6", "2", 5, 8, "body"⟩, ⟨"body:14", "14", "2", 13, 7, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:20", "20", "2", 19, 1, "body"⟩, ⟨"body:29", "29", "2", 28, 1, "body"⟩, ⟨"body:29", "29", "4", 28, 5, "body"⟩, ⟨"body:29", "29", "7/a", 28, 9, "body"⟩, ⟨"body:29", "29", "7", 28, 8, "body"⟩, ⟨"body:30", "30", "1", 29, 0, "body"⟩]
def instr_618_externalRefs : List (String × String × Nat) :=
  [("body:11", "ACT-V-2019-2", 186), ("body:12", "the Constitution", 962), ("body:13", "the Constitution", 962), ("body:13", "ORD-X-1961", 775), ("body:19", "ACT-V-1898", 164), ("body:19", "ACT-V-1898", 164), ("body:19", "ACT-V-1898", 164), ("body:25", "ACT-I-1894", 5), ("body:35", "ACT-XLV-1860", 399)]
def instr_618_defRefs : List (String × String × Nat) :=
  []
def instr_618 : Instr :=
  { code := "ACT-LII-2026",
    title := "Pakistan Infrastructure Development and Assets Management Authority Act, 2026",
    year := 2026,
    sections := instr_618_sections,
    defs := instr_618_defs,
    internalRefs := instr_618_internalRefs,
    externalRefs := instr_618_externalRefs,
    defRefs := instr_618_defRefs }
theorem instr_618_missing_sec : internalMissingSectionFaults instr_618 = [] := by decide +kernel
theorem instr_618_omitted_sec : internalOmittedSectionFaults instr_618 = [] := by decide +kernel
theorem instr_618_missing_sub : internalMissingSubFaults instr_618 = [] := by decide +kernel
theorem instr_618_omitted_sub : internalOmittedSubFaults instr_618 = [] := by decide +kernel
theorem instr_618_external : externalFaults statuteIndex statuteIndexTree instr_618 = [("body:12", "the Constitution"), ("body:13", "the Constitution")] := by decide +kernel
theorem instr_618_defrefs : defRefFaults instr_618 = [] := by decide +kernel
theorem instr_618_dup_secs : duplicateSectionKeys instr_618 = [] := by decide +kernel
theorem instr_618_dup_subs : duplicateSubPaths instr_618 = [] := by decide +kernel
theorem instr_618_body_gaps : bodySectionGaps instr_618 = [] := by decide +kernel

-- ACT-III-2008: Pakistan Institute for Parliamentary Services Act, 2008
def instr_619_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Constitution", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Executive Director", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Federal Government", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:National Assembly", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Parliament", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Parliamentarian", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Parliamentary functionaries", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:President", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Provincial Assembly", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Senate", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"da", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩]
def instr_619_defs : List String :=
  ["Board", "Constitution", "Executive Director", "Federal Government", "Institute", "Member", "National Assembly", "Parliament", "Parliamentarian", "Parliamentary functionaries", "Prescribed", "President", "Provincial Assembly", "Rules", "Senate"]
def instr_619_internalRefs : List InternalRef :=
  [⟨"body:2", "6", "", 5, 12, "body"⟩, ⟨"body:7", "5", "", 4, 0, "body"⟩, ⟨"body:8", "6", "", 5, 12, "body"⟩]
def instr_619_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2", "the Constitution", 962), ("body:20", "ORD-XLIX-2001", 824), ("body:21", "Industrial Relations Ordinance, 2002", 962)]
def instr_619_defRefs : List (String × String × Nat) :=
  []
def instr_619 : Instr :=
  { code := "ACT-III-2008",
    title := "Pakistan Institute for Parliamentary Services Act, 2008",
    year := 2008,
    sections := instr_619_sections,
    defs := instr_619_defs,
    internalRefs := instr_619_internalRefs,
    externalRefs := instr_619_externalRefs,
    defRefs := instr_619_defRefs }
theorem instr_619_missing_sec : internalMissingSectionFaults instr_619 = [] := by decide +kernel
theorem instr_619_omitted_sec : internalOmittedSectionFaults instr_619 = [] := by decide +kernel
theorem instr_619_missing_sub : internalMissingSubFaults instr_619 = [] := by decide +kernel
theorem instr_619_omitted_sub : internalOmittedSubFaults instr_619 = [] := by decide +kernel
theorem instr_619_external : externalFaults statuteIndex statuteIndexTree instr_619 = [("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:2", "the Constitution"), ("body:21", "Industrial Relations Ordinance, 2002")] := by decide +kernel
theorem instr_619_defrefs : defRefFaults instr_619 = [] := by decide +kernel
theorem instr_619_dup_secs : duplicateSectionKeys instr_619 = [] := by decide +kernel
theorem instr_619_dup_subs : duplicateSubPaths instr_619 = [] := by decide +kernel
theorem instr_619_body_gaps : bodySectionGaps instr_619 = [] := by decide +kernel

-- ACT-VIII-2010: Pakistan Institute of Development Economics Act, 2010
def instr_620_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:department", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Institute Teacher", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:Patron", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:Representation Committees", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:Senate", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"def:teachers", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩]
def instr_620_sections_1 : List Section :=
  [⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩]
def instr_620_sections : List Section :=
  instr_620_sections_0 ++ (instr_620_sections_1)
def instr_620_defs : List String :=
  ["Academic Council", "Authority", "Chancellor", "Commission", "Committee", "Dean", "department", "Director", "Faculty", "Institute", "Institute Teacher", "Patron", "prescribed", "Registrar", "Representation Committees", "Review Panel", "Senate", "Rules", "Syndicate", "teachers"]
def instr_620_internalRefs : List InternalRef :=
  [⟨"body:2", "22", "", 21, 11, "body"⟩, ⟨"body:2", "16", "", 15, 15, "body"⟩, ⟨"body:2", "24", "", 23, 16, "body"⟩, ⟨"body:2", "25", "", 24, 3, "body"⟩, ⟨"body:2", "24", "", 23, 16, "body"⟩, ⟨"body:2", "9", "", 8, 6, "body"⟩, ⟨"body:9", "18", "", 17, 22, "body"⟩, ⟨"body:12", "12", "", 11, 9, "body"⟩, ⟨"body:17", "24", "", 23, 16, "body"⟩, ⟨"body:17", "17", "1/i", 16, 9, "body"⟩, ⟨"body:17", "17", "1/j", 16, 10, "body"⟩, ⟨"body:17", "17", "1/i", 16, 9, "body"⟩, ⟨"body:17", "17", "1/g", 16, 7, "body"⟩, ⟨"body:17", "17", "1/h", 16, 8, "body"⟩, ⟨"body:18", "26", "", 25, 18, "body"⟩, ⟨"body:18", "27", "", 26, 13, "body"⟩, ⟨"body:20", "24", "", 23, 16, "body"⟩, ⟨"body:20", "20", "1/d", 19, 4, "body"⟩, ⟨"body:24", "17", "", 16, 23, "body"⟩, ⟨"body:24", "20", "", 19, 12, "body"⟩, ⟨"body:24", "22", "", 21, 11, "body"⟩, ⟨"body:26", "26", "1/a", 25, 1, "body"⟩, ⟨"body:26", "26", "1/l", 25, 12, "body"⟩, ⟨"body:27", "6", "1", 5, 0, "body"⟩, ⟨"body:40", "17", "4", 16, 16, "body"⟩, ⟨"body:40", "17", "4", 16, 16, "body"⟩]
def instr_620_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:3", "ORD-LIII-2002", 717), ("body:6", "ORD-LIII-2002", 717), ("body:21", "ACT-II-1882", 23), ("body:34", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:35", "ACT-XIX-1925", 359)]
def instr_620_defRefs : List (String × String × Nat) :=
  []
def instr_620 : Instr :=
  { code := "ACT-VIII-2010",
    title := "Pakistan Institute of Development Economics Act, 2010",
    year := 2010,
    sections := instr_620_sections,
    defs := instr_620_defs,
    internalRefs := instr_620_internalRefs,
    externalRefs := instr_620_externalRefs,
    defRefs := instr_620_defRefs }
theorem instr_620_missing_sec : internalMissingSectionFaults instr_620 = [] := by decide +kernel
theorem instr_620_omitted_sec : internalOmittedSectionFaults instr_620 = [] := by decide +kernel
theorem instr_620_missing_sub : internalMissingSubFaults instr_620 = [] := by decide +kernel
theorem instr_620_omitted_sub : internalOmittedSubFaults instr_620 = [] := by decide +kernel
theorem instr_620_external : externalFaults statuteIndex statuteIndexTree instr_620 = [("body:34", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_620_defrefs : defRefFaults instr_620 = [] := by decide +kernel
theorem instr_620_dup_secs : duplicateSectionKeys instr_620 = [] := by decide +kernel
def instr_620_dup_subs_expected_0 : List (String × String) := [("body:18", "2/o")]
theorem instr_620_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_620_sections_0, [], [], [], []⟩ = instr_620_dup_subs_expected_0 := by decide +kernel
def instr_620_dup_subs_expected_1 : List (String × String) := []
theorem instr_620_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_620_sections_1, [], [], [], []⟩ = instr_620_dup_subs_expected_1 := by decide +kernel
theorem instr_620_dup_subs : duplicateSubPaths instr_620 = instr_620_dup_subs_expected_0 ++ (instr_620_dup_subs_expected_1) := ((splitDupSub instr_620_sections_0 (instr_620_sections_1)).trans (appEq instr_620_dup_subs_0 instr_620_dup_subs_1))
theorem instr_620_body_gaps : bodySectionGaps instr_620 = [] := by decide +kernel

-- ORD-X-2000: Pakistan Institute of Engineering and Applied Science Ordinance, 2000
def instr_621_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Pro-Rector", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Rector", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩, ⟨"u", .inForce⟩, ⟨"v", .inForce⟩, ⟨"w", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩]
def instr_621_defs : List String :=
  ["Board", "Chairman", "Chancellor", "Commission", "Institute", "prescribed", "Pro-Rector", "Rector", "Rules"]
def instr_621_internalRefs : List InternalRef :=
  [⟨"body:2", "9", "", 8, 22, "body"⟩, ⟨"body:2", "8", "", 7, 3, "body"⟩, ⟨"body:2", "7", "", 6, 3, "body"⟩]
def instr_621_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XVII-1965", 842), ("body:16", "ORD-X-1961", 775)]
def instr_621_defRefs : List (String × String × Nat) :=
  []
def instr_621 : Instr :=
  { code := "ORD-X-2000",
    title := "Pakistan Institute of Engineering and Applied Science Ordinance, 2000",
    year := 2000,
    sections := instr_621_sections,
    defs := instr_621_defs,
    internalRefs := instr_621_internalRefs,
    externalRefs := instr_621_externalRefs,
    defRefs := instr_621_defRefs }
theorem instr_621_missing_sec : internalMissingSectionFaults instr_621 = [] := by decide +kernel
theorem instr_621_omitted_sec : internalOmittedSectionFaults instr_621 = [] := by decide +kernel
theorem instr_621_missing_sub : internalMissingSubFaults instr_621 = [] := by decide +kernel
theorem instr_621_omitted_sub : internalOmittedSubFaults instr_621 = [] := by decide +kernel
theorem instr_621_external : externalFaults statuteIndex statuteIndexTree instr_621 = [] := by decide +kernel
theorem instr_621_defrefs : defRefFaults instr_621 = [] := by decide +kernel
theorem instr_621_dup_secs : duplicateSectionKeys instr_621 = [] := by decide +kernel
theorem instr_621_dup_subs : duplicateSubPaths instr_621 = [] := by decide +kernel
theorem instr_621_body_gaps : bodySectionGaps instr_621 = [] := by decide +kernel

-- ACT-X-2011: Pakistan Institute of Fashion and Design Act, 2011
def instr_622_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:College", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Deputy Chairperson", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:Institute teacher", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:Representation Committees", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:Senate", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"def:teachers", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"xxx", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩]
def instr_622_sections_1 : List Section :=
  [⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/n/i", .inForce⟩, ⟨"2/n/ii", .inForce⟩, ⟨"2/n/iii", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_622_sections : List Section :=
  instr_622_sections_0 ++ (instr_622_sections_1)
def instr_622_defs : List String :=
  ["Academic Council", "Authority", "Chancellor", "College", "Commission", "Dean", "Department", "Deputy Chairperson", "Faculty", "Government", "Institute", "Institute teacher", "prescribed", "Principal", "Representation Committees", "Review Panel", "Search Committee", "Senate", "rules", "Syndicate", "teachers", "Vice-Chancellor"]
def instr_622_internalRefs : List InternalRef :=
  [⟨"body:2", "15", "", 14, 14, "body"⟩, ⟨"body:2", "3", "", 2, 13, "body"⟩, ⟨"body:2", "23", "", 22, 14, "body"⟩, ⟨"body:2", "8", "", 7, 9, "body"⟩, ⟨"body:2", "11", "", 10, 10, "body"⟩, ⟨"body:3", "15", "", 14, 14, "body"⟩, ⟨"body:8", "18", "", 17, 0, "body"⟩, ⟨"body:16", "23", "", 22, 14, "body"⟩, ⟨"body:16", "16", "1/f", 15, 7, "body"⟩, ⟨"body:16", "16", "1/g", 15, 8, "body"⟩, ⟨"body:16", "16", "1/h", 15, 9, "body"⟩, ⟨"body:16", "16", "1/i", 15, 10, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:16", "16", "1/f", 15, 7, "body"⟩, ⟨"body:16", "16", "1/g", 15, 8, "body"⟩, ⟨"body:16", "16", "1/h", 15, 9, "body"⟩, ⟨"body:16", "16", "1/f", 15, 7, "body"⟩, ⟨"body:16", "16", "1/g", 15, 8, "body"⟩, ⟨"body:19", "23", "", 22, 14, "body"⟩, ⟨"body:19", "19", "1/c", 18, 3, "body"⟩, ⟨"body:21", "23", "", 22, 14, "body"⟩, ⟨"body:23", "9", "", 8, 8, "body"⟩, ⟨"body:23", "21", "", 20, 13, "body"⟩, ⟨"body:25", "25", "1/a", 24, 1, "body"⟩, ⟨"body:25", "25", "1/k", 24, 11, "body"⟩, ⟨"body:26", "6", "1", 5, 0, "body"⟩, ⟨"body:27", "27", "2", 26, 1, "body"⟩, ⟨"body:38", "25", "", 24, 18, "body"⟩, ⟨"body:38", "26", "", 25, 13, "body"⟩]
def instr_622_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:3", "ORD-LIII-2002", 717), ("body:20", "ACT-II-1882", 23), ("body:33", "ACT-XIX-1925", 359)]
def instr_622_defRefs : List (String × String × Nat) :=
  []
def instr_622 : Instr :=
  { code := "ACT-X-2011",
    title := "Pakistan Institute of Fashion and Design Act, 2011",
    year := 2011,
    sections := instr_622_sections,
    defs := instr_622_defs,
    internalRefs := instr_622_internalRefs,
    externalRefs := instr_622_externalRefs,
    defRefs := instr_622_defRefs }
theorem instr_622_missing_sec : internalMissingSectionFaults instr_622 = [] := by decide +kernel
theorem instr_622_omitted_sec : internalOmittedSectionFaults instr_622 = [] := by decide +kernel
theorem instr_622_missing_sub : internalMissingSubFaults instr_622 = [] := by decide +kernel
theorem instr_622_omitted_sub : internalOmittedSubFaults instr_622 = [] := by decide +kernel
theorem instr_622_external : externalFaults statuteIndex statuteIndexTree instr_622 = [] := by decide +kernel
theorem instr_622_defrefs : defRefFaults instr_622 = [] := by decide +kernel
theorem instr_622_dup_secs : duplicateSectionKeys instr_622 = [] := by decide +kernel
def instr_622_dup_subs_expected_0 : List (String × String) := []
theorem instr_622_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_622_sections_0, [], [], [], []⟩ = instr_622_dup_subs_expected_0 := by decide +kernel
def instr_622_dup_subs_expected_1 : List (String × String) := []
theorem instr_622_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_622_sections_1, [], [], [], []⟩ = instr_622_dup_subs_expected_1 := by decide +kernel
theorem instr_622_dup_subs : duplicateSubPaths instr_622 = instr_622_dup_subs_expected_0 ++ (instr_622_dup_subs_expected_1) := ((splitDupSub instr_622_sections_0 (instr_622_sections_1)).trans (appEq instr_622_dup_subs_0 instr_622_dup_subs_1))
theorem instr_622_body_gaps : bodySectionGaps instr_622 = [] := by decide +kernel

end PkLaw.Gen
