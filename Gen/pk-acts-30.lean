-- shard-weight: 7562 heavy=false
-- Generated shard pk-acts-30 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-XXII-2010, ORD-XXXI-2002, ACT-III-1930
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

-- ACT-XXII-2010: Sacked Employees (Re-instatement) Act, 2010
def instr_794_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:competent authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:defunct organization", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:employer", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Sacked Employees' Review Board", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:sacked employee", .inForce⟩, ⟨"f/i", .inForce⟩, ⟨"f/ii", .inForce⟩, ⟨"f/iii", .inForce⟩, ⟨"f/iv", .inForce⟩, ⟨"f/v", .inForce⟩, ⟨"f/vi", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Secretary", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩, ⟨"6/f", .inForce⟩, ⟨"6/g", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩]
def instr_794_defs : List String :=
  ["Chairman", "competent authority", "defunct organization", "employer", "Sacked Employees' Review Board", "sacked employee", "Secretary"]
def instr_794_internalRefs : List InternalRef :=
  [⟨"body:2", "12", "", 11, 19, "body"⟩, ⟨"body:3", "2", "", 1, 21, "body"⟩, ⟨"body:4", "3", "", 2, 3, "body"⟩, ⟨"body:4", "3", "", 2, 3, "body"⟩, ⟨"body:4", "3", "", 2, 3, "body"⟩, ⟨"body:4", "3", "", 2, 3, "body"⟩, ⟨"body:4", "3", "", 2, 3, "body"⟩, ⟨"body:4", "4", "c/i", 3, 3, "body"⟩, ⟨"body:4", "4", "c/ii", 3, 4, "body"⟩, ⟨"body:5", "16", "", 15, 7, "body"⟩, ⟨"body:6", "3", "", 2, 3, "body"⟩, ⟨"body:6", "3", "", 2, 3, "body"⟩, ⟨"body:6", "3", "", 2, 3, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "2", 6, 1, "body"⟩, ⟨"body:11", "13", "", 12, 16, "body"⟩, ⟨"body:12", "11", "", 10, 0, "body"⟩, ⟨"body:13", "11", "", 10, 0, "body"⟩, ⟨"body:13", "11", "", 10, 0, "body"⟩, ⟨"body:13", "4", "", 3, 14, "body"⟩, ⟨"body:13", "5", "", 4, 4, "body"⟩, ⟨"body:13", "6", "", 5, 4, "body"⟩, ⟨"body:13", "13", "6", 12, 5, "body"⟩, ⟨"body:13", "13", "4", 12, 3, "body"⟩, ⟨"body:13", "13", "5", 12, 4, "body"⟩, ⟨"body:13", "13", "6", 12, 5, "body"⟩, ⟨"body:13", "13", "7", 12, 13, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:16", "16", "2", 15, 1, "body"⟩, ⟨"body:16", "16", "2", 15, 1, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩]
def instr_794_externalRefs : List (String × String × Nat) :=
  []
def instr_794_defRefs : List (String × String × Nat) :=
  []
def instr_794 : Instr :=
  { code := "ACT-XXII-2010",
    title := "Sacked Employees (Re-instatement) Act, 2010",
    year := 2010,
    sections := instr_794_sections,
    defs := instr_794_defs,
    internalRefs := instr_794_internalRefs,
    externalRefs := instr_794_externalRefs,
    defRefs := instr_794_defRefs }
theorem instr_794_missing_sec : internalMissingSectionFaults instr_794 = [] := by decide +kernel
theorem instr_794_omitted_sec : internalOmittedSectionFaults instr_794 = [] := by decide +kernel
theorem instr_794_missing_sub : internalMissingSubFaults instr_794 = [] := by decide +kernel
theorem instr_794_omitted_sub : internalOmittedSubFaults instr_794 = [] := by decide +kernel
theorem instr_794_external : externalFaults statuteIndex statuteIndexTree instr_794 = [] := by decide +kernel
theorem instr_794_defrefs : defRefFaults instr_794 = [] := by decide +kernel
theorem instr_794_dup_secs : duplicateSectionKeys instr_794 = [] := by decide +kernel
theorem instr_794_dup_subs : duplicateSubPaths instr_794 = [] := by decide +kernel
theorem instr_794_body_gaps : bodySectionGaps instr_794 = [] := by decide +kernel

-- ORD-XXXI-2002: Safeguard Measures Ordinance, 2002
def instr_795_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Agreement on Safeguards", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:country", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:developing country", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:domestic industry", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:interested party", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"g/ii", .inForce⟩, ⟨"g/iii", .inForce⟩, ⟨"g/iv", .inForce⟩, ⟨"g/v", .inForce⟩, ⟨"g/vi", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:investigated product", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:investigation", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:like product", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:participating interested parties", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:public notice", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:quota", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:serious injury", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:threat of serious injury", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:WTO", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/a", .inForce⟩, ⟨"10/b", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .omitted, []⟩,
   ⟨"body", "40", .omitted, []⟩,
   ⟨"body", "41", .omitted, []⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "44", .omitted, []⟩]
def instr_795_sections_1 : List Section :=
  [⟨"body", "45", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_795_sections : List Section :=
  instr_795_sections_0 ++ (instr_795_sections_1)
def instr_795_defs : List String :=
  ["Agreement on Safeguards", "Commission", "Committee", "country", "developing country", "domestic industry", "interested party", "investigated product", "investigation", "like product", "Member", "participating interested parties", "prescribed", "public notice", "quota", "serious injury", "threat of serious injury", "WTO"]
def instr_795_internalRefs : List InternalRef :=
  [⟨"body:2", "10", "1/b", 9, 2, "body"⟩, ⟨"body:2", "11", "", 10, 3, "body"⟩, ⟨"body:5", "4", "", 3, 4, "body"⟩, ⟨"body:7", "7", "1/a", 6, 1, "body"⟩, ⟨"body:8", "7", "1/a", 6, 1, "body"⟩, ⟨"body:8", "7", "2/i", 6, 4, "body"⟩, ⟨"body:9", "7", "1/a", 6, 1, "body"⟩, ⟨"body:9", "7", "2", 6, 3, "body"⟩, ⟨"body:9", "7", "1/a", 6, 1, "body"⟩, ⟨"body:9", "7", "1/a", 6, 1, "body"⟩, ⟨"body:9", "15", "", 14, 2, "body"⟩, ⟨"body:10", "15", "", 14, 2, "body"⟩, ⟨"body:10", "10", "1/b", 9, 2, "body"⟩, ⟨"body:10", "10", "1/b", 9, 2, "body"⟩, ⟨"body:10", "10", "1/b", 9, 2, "body"⟩, ⟨"body:11", "14", "", 13, 15, "body"⟩, ⟨"body:11", "7", "1/a", 6, 1, "body"⟩, ⟨"body:13", "7", "1/a", 6, 1, "body"⟩, ⟨"body:13", "14", "", 13, 15, "body"⟩, ⟨"body:13", "15", "", 14, 2, "body"⟩, ⟨"body:14", "14", "2", 13, 1, "body"⟩, ⟨"body:14", "14", "5", 13, 10, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:18", "19", "3/a", 18, 3, "body"⟩, ⟨"body:19", "18", "1/a", 17, 1, "body"⟩, ⟨"body:19", "18", "1/b", 17, 2, "body"⟩, ⟨"body:19", "17", "a", 16, 0, "body"⟩, ⟨"body:19", "17", "b", 16, 1, "body"⟩, ⟨"body:19", "17", "", 16, 2, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:20", "18", "1/a", 17, 1, "body"⟩, ⟨"body:20", "18", "1/b", 17, 2, "body"⟩, ⟨"body:20", "15", "", 14, 2, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:21", "19", "", 18, 5, "body"⟩, ⟨"body:21", "18", "1/a", 17, 1, "body"⟩, ⟨"body:21", "18", "1/b", 17, 2, "body"⟩, ⟨"body:21", "15", "", 14, 2, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:22", "19", "", 18, 5, "body"⟩, ⟨"body:24", "4", "", 3, 4, "body"⟩, ⟨"body:24", "5", "", 4, 5, "body"⟩, ⟨"body:24", "30", "", 29, 10, "body"⟩, ⟨"body:24", "15", "", 14, 2, "body"⟩, ⟨"body:24", "32", "", 31, 1, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:24", "24", "2", 23, 1, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:24", "24", "2", 23, 1, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:24", "24", "6", 23, 6, "body"⟩, ⟨"body:24", "24", "5", 23, 4, "body"⟩, ⟨"body:24", "24", "8", 23, 9, "body"⟩, ⟨"body:25", "24", "", 23, 14, "body"⟩, ⟨"body:26", "15", "", 14, 2, "body"⟩, ⟨"body:26", "26", "1", 25, 0, "body"⟩, ⟨"body:26", "26", "1", 25, 0, "body"⟩, ⟨"body:26", "26", "1", 25, 0, "body"⟩, ⟨"body:27", "27", "3", 26, 2, "body"⟩, ⟨"body:27", "27", "3", 26, 2, "body"⟩, ⟨"body:27", "27", "2", 26, 1, "body"⟩, ⟨"body:28", "24", "5", 23, 4, "body"⟩, ⟨"body:28", "29", "", 28, 1, "body"⟩, ⟨"body:28", "24", "10/a", 23, 12, "body"⟩, ⟨"body:28", "30", "", 29, 10, "body"⟩, ⟨"body:30", "34", "", 33, 7, "body"⟩, ⟨"body:30", "30", "1", 29, 0, "body"⟩, ⟨"body:30", "30", "3", 29, 2, "body"⟩, ⟨"body:30", "30", "3", 29, 2, "body"⟩, ⟨"body:30", "30", "4", 29, 3, "body"⟩, ⟨"body:30", "30", "3", 29, 2, "body"⟩, ⟨"body:30", "30", "4", 29, 3, "body"⟩, ⟨"body:30", "30", "5", 29, 5, "body"⟩, ⟨"body:32", "35", "", 34, 11, "body"⟩, ⟨"body:32", "36", "", 35, 5, "body"⟩, ⟨"body:33", "26", "", 25, 3, "body"⟩, ⟨"body:34", "10", "", 9, 6, "body"⟩, ⟨"body:34", "11", "", 10, 3, "body"⟩, ⟨"body:34", "12", "", 11, 4, "body"⟩, ⟨"body:34", "13", "", 12, 3, "body"⟩, ⟨"body:34", "14", "", 13, 15, "body"⟩, ⟨"body:34", "15", "", 14, 2, "body"⟩, ⟨"body:34", "16", "", 15, 3, "body"⟩, ⟨"body:34", "17", "", 16, 2, "body"⟩, ⟨"body:34", "26", "", 25, 3, "body"⟩, ⟨"body:34", "34", "2", 33, 1, "body"⟩, ⟨"body:34", "34", "3", 33, 2, "body"⟩, ⟨"body:34", "34", "1", 33, 0, "body"⟩, ⟨"body:35", "25", "", 24, 0, "body"⟩, ⟨"body:35", "26", "", 25, 3, "body"⟩, ⟨"body:35", "27", "", 26, 5, "body"⟩, ⟨"body:35", "28", "", 27, 8, "body"⟩, ⟨"body:35", "26", "", 25, 3, "body"⟩, ⟨"body:35", "23", "6", 22, 2, "body"⟩, ⟨"body:35", "30", "6", 29, 9, "body"⟩, ⟨"body:35", "10", "", 9, 6, "body"⟩, ⟨"body:35", "21", "", 20, 4, "body"⟩, ⟨"body:35", "24", "", 23, 14, "body"⟩, ⟨"body:35", "27", "", 26, 5, "body"⟩, ⟨"body:35", "29", "", 28, 1, "body"⟩, ⟨"body:35", "30", "", 29, 10, "body"⟩, ⟨"body:35", "31", "", 30, 0, "body"⟩, ⟨"body:35", "22", "", 21, 2, "body"⟩, ⟨"body:35", "27", "", 26, 5, "body"⟩, ⟨"body:35", "30", "", 29, 10, "body"⟩, ⟨"body:35", "35", "1", 34, 0, "body"⟩, ⟨"body:35", "35", "1", 34, 0, "body"⟩, ⟨"body:35", "35", "3", 34, 2, "body"⟩, ⟨"body:35", "35", "3", 34, 2, "body"⟩, ⟨"body:35", "35", "7", 34, 6, "body"⟩, ⟨"body:36", "36", "1", 35, 0, "body"⟩, ⟨"body:36", "36", "2", 35, 1, "body"⟩, ⟨"body:37", "37", "1", 36, 0, "body"⟩, ⟨"body:42", "42", "1", 41, 0, "body"⟩, ⟨"body:43", "43", "2", 42, 1, "body"⟩, ⟨"body:43", "43", "1", 42, 0, "body"⟩]
def instr_795_externalRefs : List (String × String × Nat) :=
  [("body:2", "National Tariff Commission Act, 1990", 962), ("body:18", "ACT-IV-1969", 87), ("body:46", "National Tariff Commission Act, 1990", 962)]
def instr_795_defRefs : List (String × String × Nat) :=
  []
def instr_795 : Instr :=
  { code := "ORD-XXXI-2002",
    title := "Safeguard Measures Ordinance, 2002",
    year := 2002,
    sections := instr_795_sections,
    defs := instr_795_defs,
    internalRefs := instr_795_internalRefs,
    externalRefs := instr_795_externalRefs,
    defRefs := instr_795_defRefs }
theorem instr_795_missing_sec : internalMissingSectionFaults instr_795 = [] := by decide +kernel
theorem instr_795_omitted_sec : internalOmittedSectionFaults instr_795 = [] := by decide +kernel
theorem instr_795_missing_sub : internalMissingSubFaults instr_795 = [("body:35", "23", "6")] := by decide +kernel
theorem instr_795_omitted_sub : internalOmittedSubFaults instr_795 = [] := by decide +kernel
theorem instr_795_external : externalFaults statuteIndex statuteIndexTree instr_795 = [("body:2", "National Tariff Commission Act, 1990"), ("body:46", "National Tariff Commission Act, 1990")] := by decide +kernel
theorem instr_795_defrefs : defRefFaults instr_795 = [] := by decide +kernel
theorem instr_795_dup_secs : duplicateSectionKeys instr_795 = [] := by decide +kernel
def instr_795_dup_subs_expected_0 : List (String × String) := []
theorem instr_795_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_795_sections_0, [], [], [], []⟩ = instr_795_dup_subs_expected_0 := by decide +kernel
def instr_795_dup_subs_expected_1 : List (String × String) := []
theorem instr_795_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_795_sections_1, [], [], [], []⟩ = instr_795_dup_subs_expected_1 := by decide +kernel
theorem instr_795_dup_subs : duplicateSubPaths instr_795 = instr_795_dup_subs_expected_0 ++ (instr_795_dup_subs_expected_1) := ((splitDupSub instr_795_sections_0 (instr_795_sections_1)).trans (appEq instr_795_dup_subs_0 instr_795_dup_subs_1))
theorem instr_795_body_gaps : bodySectionGaps instr_795 = [] := by decide +kernel

-- ACT-III-1930: Sale of Goods Act, 1930
def instr_796_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:buyer", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:delivery", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:document of title to goods", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:fault", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:future goods", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:goods", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:mercantile agent", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:price", .inForce⟩, ⟨"11", .inForce⟩, ⟨"def:property", .inForce⟩, ⟨"12", .inForce⟩, ⟨"def:quality of goods", .inForce⟩, ⟨"13", .inForce⟩, ⟨"def:seller", .inForce⟩, ⟨"14", .inForce⟩, ⟨"def:specific goods", .inForce⟩, ⟨"15", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16A", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, []⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "64", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "64A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "65", .repealed, []⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_796_defs : List String :=
  ["buyer", "delivery", "document of title to goods", "fault", "future goods", "goods", "mercantile agent", "price", "property", "quality of goods", "seller", "specific goods"]
def instr_796_internalRefs : List InternalRef :=
  [⟨"body:16A", "16", "", 15, 6, "body"⟩, ⟨"body:19", "20", "", 20, 0, "body"⟩, ⟨"body:19", "24", "", 24, 2, "body"⟩]
def instr_796_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IX-1872", 102), ("body:3", "ACT-IX-1872", 102), ("body:29", "ACT-IX-1872", 102), ("body:29", "ACT-IX-1872", 102), ("body:58", "ACT-I-1877", 1), ("body:64A", "Sales Tax Act, 1951", 962)]
def instr_796_defRefs : List (String × String × Nat) :=
  []
def instr_796 : Instr :=
  { code := "ACT-III-1930",
    title := "Sale of Goods Act, 1930",
    year := 1930,
    sections := instr_796_sections,
    defs := instr_796_defs,
    internalRefs := instr_796_internalRefs,
    externalRefs := instr_796_externalRefs,
    defRefs := instr_796_defRefs }
theorem instr_796_missing_sec : internalMissingSectionFaults instr_796 = [] := by decide +kernel
theorem instr_796_omitted_sec : internalOmittedSectionFaults instr_796 = [] := by decide +kernel
theorem instr_796_missing_sub : internalMissingSubFaults instr_796 = [] := by decide +kernel
theorem instr_796_omitted_sub : internalOmittedSubFaults instr_796 = [] := by decide +kernel
theorem instr_796_external : externalFaults statuteIndex statuteIndexTree instr_796 = [("body:64A", "Sales Tax Act, 1951")] := by decide +kernel
theorem instr_796_defrefs : defRefFaults instr_796 = [] := by decide +kernel
theorem instr_796_dup_secs : duplicateSectionKeys instr_796 = [] := by decide +kernel
theorem instr_796_dup_subs : duplicateSubPaths instr_796 = [] := by decide +kernel
theorem instr_796_body_gaps : bodySectionGaps instr_796 = [] := by decide +kernel

end PkLaw.Gen
