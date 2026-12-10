-- shard-weight: 3365 heavy=false
-- Generated shard pk-acts-06 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-XXX-1939, ACT-X-1974, ACT-XV-1972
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

-- ACT-XXX-1939: Commercial Documents Evidence Act, 1939
def instr_111_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"def:recognised Chamber of Commerce", .inForce⟩]⟩,
   ⟨"sch1", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩, ⟨"21", .inForce⟩, ⟨"22", .omitted⟩, ⟨"23", .inForce⟩, ⟨"24", .inForce⟩]⟩,
   ⟨"sch1", "partI/1", .inForce, []⟩,
   ⟨"sch1", "partI/2", .inForce, []⟩,
   ⟨"sch1", "partI/3", .inForce, []⟩,
   ⟨"sch1", "partI/4", .inForce, []⟩,
   ⟨"sch1", "partI/5", .inForce, []⟩,
   ⟨"sch1", "partI/6", .inForce, []⟩,
   ⟨"sch1", "partI/7", .inForce, []⟩,
   ⟨"sch1", "partI/8", .inForce, []⟩,
   ⟨"sch1", "partI/9", .inForce, []⟩,
   ⟨"sch1", "partI/10", .inForce, []⟩,
   ⟨"sch1", "partI/11", .inForce, []⟩,
   ⟨"sch1", "partI/12", .inForce, []⟩,
   ⟨"sch1", "partI/13", .inForce, []⟩,
   ⟨"sch1", "partI/14", .inForce, []⟩,
   ⟨"sch1", "partI/15", .inForce, []⟩,
   ⟨"sch1", "partI/16", .inForce, []⟩,
   ⟨"sch1", "partI/17", .inForce, []⟩,
   ⟨"sch1", "partI/18", .inForce, []⟩,
   ⟨"sch1", "partI/19", .inForce, []⟩,
   ⟨"sch1", "partI/20", .inForce, []⟩,
   ⟨"sch1", "partI/21", .inForce, []⟩,
   ⟨"sch1", "partI/22", .omitted, []⟩,
   ⟨"sch1", "partI/23", .inForce, []⟩,
   ⟨"sch1", "partI/24", .inForce, []⟩,
   ⟨"sch1", "partII", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩, ⟨"21", .inForce⟩]⟩,
   ⟨"sch1", "partII/1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"sch1", "partII/2", .inForce, []⟩,
   ⟨"sch1", "partII/3", .inForce, []⟩,
   ⟨"sch1", "partII/4", .inForce, []⟩,
   ⟨"sch1", "partII/5", .inForce, []⟩,
   ⟨"sch1", "partII/6", .inForce, []⟩,
   ⟨"sch1", "partII/7", .inForce, []⟩,
   ⟨"sch1", "partII/8", .inForce, []⟩,
   ⟨"sch1", "partII/9", .inForce, []⟩,
   ⟨"sch1", "partII/10", .inForce, []⟩,
   ⟨"sch1", "partII/11", .inForce, []⟩,
   ⟨"sch1", "partII/12", .inForce, []⟩,
   ⟨"sch1", "partII/13", .inForce, []⟩,
   ⟨"sch1", "partII/14", .inForce, []⟩,
   ⟨"sch1", "partII/15", .inForce, []⟩,
   ⟨"sch1", "partII/16", .inForce, []⟩,
   ⟨"sch1", "partII/17", .inForce, []⟩,
   ⟨"sch1", "partII/18", .inForce, []⟩,
   ⟨"sch1", "partII/19", .inForce, []⟩,
   ⟨"sch1", "partII/20", .inForce, []⟩,
   ⟨"sch1", "partII/21", .inForce, []⟩]
def instr_111_defs : List String :=
  ["recognised Chamber of Commerce"]
def instr_111_internalRefs : List InternalRef :=
  []
def instr_111_externalRefs : List (String × String × Nat) :=
  [("body:2", "Evidence Act, 1872", 962), ("body:3", "Evidence Act, 1872", 962), ("sch1:partI/8", "Merchant Shipping Act, 1923", 962), ("sch1:partI/23", "Companies Act, 1913", 962), ("sch1:partII/21", "Companies Act, 1913", 962)]
def instr_111_defRefs : List (String × String × Nat) :=
  []
def instr_111 : Instr :=
  { code := "ACT-XXX-1939",
    title := "Commercial Documents Evidence Act, 1939",
    year := 1939,
    sections := instr_111_sections,
    defs := instr_111_defs,
    internalRefs := instr_111_internalRefs,
    externalRefs := instr_111_externalRefs,
    defRefs := instr_111_defRefs }
theorem instr_111_missing_sec : internalMissingSectionFaults instr_111 = [] := by decide +kernel
theorem instr_111_omitted_sec : internalOmittedSectionFaults instr_111 = [] := by decide +kernel
theorem instr_111_missing_sub : internalMissingSubFaults instr_111 = [] := by decide +kernel
theorem instr_111_omitted_sub : internalOmittedSubFaults instr_111 = [] := by decide +kernel
theorem instr_111_external : externalFaults statuteIndex statuteIndexTree instr_111 = [("body:2", "Evidence Act, 1872"), ("body:3", "Evidence Act, 1872"), ("sch1:partI/8", "Merchant Shipping Act, 1923"), ("sch1:partI/23", "Companies Act, 1913"), ("sch1:partII/21", "Companies Act, 1913")] := by decide +kernel
theorem instr_111_defrefs : defRefFaults instr_111 = [] := by decide +kernel
theorem instr_111_dup_secs : duplicateSectionKeys instr_111 = [] := by decide +kernel
theorem instr_111_dup_subs : duplicateSubPaths instr_111 = [] := by decide +kernel
theorem instr_111_body_gaps : bodySectionGaps instr_111 = [] := by decide +kernel

-- ACT-X-1974: Companies (Appointment of Legal Advisers) Act, 1974
def instr_112_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:advocate", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:company", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Legal Adviser", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:registered firm", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Ordinance", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7A", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_112_defs : List String :=
  ["advocate", "Commission", "company", "Legal Adviser", "registered firm", "Ordinance"]
def instr_112_internalRefs : List InternalRef :=
  [⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "3", "1", 2, 0, "body"⟩, ⟨"body:7", "7", "", 6, 7, "body"⟩, ⟨"body:7", "7", "", 6, 7, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩]
def instr_112_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXV-1973", 638), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "ACT-IX-1932", 109), ("body:2", "Companies Ordinance, 1984", 962), ("body:7", "ACT-III-2015", 69), ("body:7", "ACT-XLII-1997", 389)]
def instr_112_defRefs : List (String × String × Nat) :=
  []
def instr_112 : Instr :=
  { code := "ACT-X-1974",
    title := "Companies (Appointment of Legal Advisers) Act, 1974",
    year := 1974,
    sections := instr_112_sections,
    defs := instr_112_defs,
    internalRefs := instr_112_internalRefs,
    externalRefs := instr_112_externalRefs,
    defRefs := instr_112_defRefs }
theorem instr_112_missing_sec : internalMissingSectionFaults instr_112 = [] := by decide +kernel
theorem instr_112_omitted_sec : internalOmittedSectionFaults instr_112 = [] := by decide +kernel
theorem instr_112_missing_sub : internalMissingSubFaults instr_112 = [] := by decide +kernel
theorem instr_112_omitted_sub : internalOmittedSubFaults instr_112 = [] := by decide +kernel
theorem instr_112_external : externalFaults statuteIndex statuteIndexTree instr_112 = [("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_112_defrefs : defRefFaults instr_112 = [] := by decide +kernel
theorem instr_112_dup_secs : duplicateSectionKeys instr_112 = [] := by decide +kernel
theorem instr_112_dup_subs : duplicateSubPaths instr_112 = [] := by decide +kernel
theorem instr_112_body_gaps : bodySectionGaps instr_112 = [] := by decide +kernel

-- ACT-XV-1972: Companies (Appointment of Trustees) Act, 1972
def instr_113_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"def:assets", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .omitted, []⟩]
def instr_113_defs : List String :=
  ["assets"]
def instr_113_internalRefs : List InternalRef :=
  [⟨"body:3", "4", "", 3, 3, "body"⟩, ⟨"body:5", "4", "", 3, 3, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "5", "", 4, 4, "body"⟩, ⟨"body:7", "4", "", 3, 3, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩]
def instr_113_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Act, 1913", 962), ("body:3", "Companies Act, 1913", 962)]
def instr_113_defRefs : List (String × String × Nat) :=
  []
def instr_113 : Instr :=
  { code := "ACT-XV-1972",
    title := "Companies (Appointment of Trustees) Act, 1972",
    year := 1972,
    sections := instr_113_sections,
    defs := instr_113_defs,
    internalRefs := instr_113_internalRefs,
    externalRefs := instr_113_externalRefs,
    defRefs := instr_113_defRefs }
theorem instr_113_missing_sec : internalMissingSectionFaults instr_113 = [] := by decide +kernel
theorem instr_113_omitted_sec : internalOmittedSectionFaults instr_113 = [] := by decide +kernel
theorem instr_113_missing_sub : internalMissingSubFaults instr_113 = [] := by decide +kernel
theorem instr_113_omitted_sub : internalOmittedSubFaults instr_113 = [] := by decide +kernel
theorem instr_113_external : externalFaults statuteIndex statuteIndexTree instr_113 = [("body:2", "Companies Act, 1913"), ("body:3", "Companies Act, 1913")] := by decide +kernel
theorem instr_113_defrefs : defRefFaults instr_113 = [] := by decide +kernel
theorem instr_113_dup_secs : duplicateSectionKeys instr_113 = [] := by decide +kernel
theorem instr_113_dup_subs : duplicateSubPaths instr_113 = [] := by decide +kernel
theorem instr_113_body_gaps : bodySectionGaps instr_113 = [] := by decide +kernel

end PkLaw.Gen
