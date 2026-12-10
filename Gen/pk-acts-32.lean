-- shard-weight: 77451 heavy=false
-- Generated shard pk-acts-32 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-XXII-1867, ORD-XII-2000, ACT-X-1920, ACT-III-2015, ACT-XLII-1997, ACT-XXXV-1952, ACT-XXIX-1976, ACT-XXII-2017, ACT-LXX-1973, ACT-VI-1972, ACT-XV-2013, ACT-VII-2012, ACT-XXI-1973, ACT-XXIV-1925, ACT-VII-1925, ORD-X-1949, ACT-XX-1896, ACT-X-1876, ACT-XXXII-2018, ORD-XXXIX-2002, ORD-XXVI-2002, ACT-XXXIV-2022, ACT-XXI-1860, ACT-IV-1925, ACT-VI-2013, ACT-XI-1996, ACT-XX-2012, ACT-III-1872, ACT-XVII-2021, ACT-I-1877, ORD-XVI-1962, ACT-XVI-1861, ACT-II-1899, ORD-VI-1943, ACT-IX-1939, ORD-XXX-1978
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

-- ACT-XXII-1867: Sarais Act, 1867
def instr_798_sections : List Section :=
  [⟨"body", "1", .repealed, []⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .omitted, []⟩,
   ⟨"body", "18", .inForce, []⟩]
def instr_798_defs : List String :=
  []
def instr_798_internalRefs : List InternalRef :=
  [⟨"body:12", "14", "", 13, 0, "body"⟩, ⟨"body:16", "8", "", 7, 0, "body"⟩]
def instr_798_externalRefs : List (String × String × Nat) :=
  [("body:14", "ACT-V-1898", 164)]
def instr_798_defRefs : List (String × String × Nat) :=
  []
def instr_798 : Instr :=
  { code := "ACT-XXII-1867",
    title := "Sarais Act, 1867",
    year := 1867,
    sections := instr_798_sections,
    defs := instr_798_defs,
    internalRefs := instr_798_internalRefs,
    externalRefs := instr_798_externalRefs,
    defRefs := instr_798_defRefs }
theorem instr_798_missing_sec : internalMissingSectionFaults instr_798 = [] := by decide +kernel
theorem instr_798_omitted_sec : internalOmittedSectionFaults instr_798 = [] := by decide +kernel
theorem instr_798_missing_sub : internalMissingSubFaults instr_798 = [] := by decide +kernel
theorem instr_798_omitted_sub : internalOmittedSubFaults instr_798 = [] := by decide +kernel
theorem instr_798_external : externalFaults statuteIndex statuteIndexTree instr_798 = [] := by decide +kernel
theorem instr_798_defrefs : defRefFaults instr_798 = [] := by decide +kernel
theorem instr_798_dup_secs : duplicateSectionKeys instr_798 = [] := by decide +kernel
theorem instr_798_dup_subs : duplicateSubPaths instr_798 = [] := by decide +kernel
theorem instr_798_body_gaps : bodySectionGaps instr_798 = [] := by decide +kernel

-- ORD-XII-2000: Secretariat Allowance (Rescission of Orders, etc) Ordinance, 2000
def instr_799_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩]
def instr_799_defs : List String :=
  []
def instr_799_internalRefs : List InternalRef :=
  [⟨"body:2", "2", "2", 1, 1, "body"⟩]
def instr_799_externalRefs : List (String × String × Nat) :=
  []
def instr_799_defRefs : List (String × String × Nat) :=
  []
def instr_799 : Instr :=
  { code := "ORD-XII-2000",
    title := "Secretariat Allowance (Rescission of Orders, etc) Ordinance, 2000",
    year := 2000,
    sections := instr_799_sections,
    defs := instr_799_defs,
    internalRefs := instr_799_internalRefs,
    externalRefs := instr_799_externalRefs,
    defRefs := instr_799_defRefs }
theorem instr_799_missing_sec : internalMissingSectionFaults instr_799 = [] := by decide +kernel
theorem instr_799_omitted_sec : internalOmittedSectionFaults instr_799 = [] := by decide +kernel
theorem instr_799_missing_sub : internalMissingSubFaults instr_799 = [] := by decide +kernel
theorem instr_799_omitted_sub : internalOmittedSubFaults instr_799 = [] := by decide +kernel
theorem instr_799_external : externalFaults statuteIndex statuteIndexTree instr_799 = [] := by decide +kernel
theorem instr_799_defrefs : defRefFaults instr_799 = [] := by decide +kernel
theorem instr_799_dup_secs : duplicateSectionKeys instr_799 = [] := by decide +kernel
theorem instr_799_dup_subs : duplicateSubPaths instr_799 = [] := by decide +kernel
theorem instr_799_body_gaps : bodySectionGaps instr_799 = [] := by decide +kernel

-- ACT-X-1920: Securities Act, 1920
def instr_800_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Government security", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .omitted, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iii/a", .inForce⟩, ⟨"iii/b", .inForce⟩, ⟨"iii/c", .inForce⟩]⟩,
   ⟨"body", "18A", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "25", .repealed, []⟩,
   ⟨"body", "26", .inForce, []⟩]
def instr_800_defs : List String :=
  ["Government security", "prescribed"]
def instr_800_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:12", "13", "", 12, 8, "body"⟩, ⟨"body:13", "12", "", 11, 1, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:14", "11", "", 10, 0, "body"⟩, ⟨"body:14", "12", "", 11, 1, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:16", "12", "", 11, 1, "body"⟩, ⟨"body:16", "15", "", 14, 2, "body"⟩, ⟨"body:17", "11", "", 10, 0, "body"⟩, ⟨"body:17", "13", "", 12, 8, "body"⟩, ⟨"body:17", "15", "", 14, 2, "body"⟩, ⟨"body:17", "13", "", 12, 8, "body"⟩, ⟨"body:18", "10", "", 9, 6, "body"⟩, ⟨"body:18", "12", "", 11, 1, "body"⟩, ⟨"body:18", "13", "", 12, 8, "body"⟩, ⟨"body:18", "15", "", 14, 2, "body"⟩, ⟨"body:19", "19", "1", 19, 0, "body"⟩, ⟨"body:19", "19", "1/b", 19, 2, "body"⟩, ⟨"body:19", "19", "1", 19, 0, "body"⟩, ⟨"body:21", "10", "", 9, 6, "body"⟩, ⟨"body:21", "12", "", 11, 1, "body"⟩, ⟨"body:21", "13", "", 12, 8, "body"⟩, ⟨"body:21", "15", "", 14, 2, "body"⟩, ⟨"body:23", "23", "1", 23, 0, "body"⟩, ⟨"body:24", "10", "2", 9, 3, "body"⟩, ⟨"body:24", "10", "", 9, 6, "body"⟩, ⟨"body:24", "11", "", 10, 0, "body"⟩, ⟨"body:24", "12", "", 11, 1, "body"⟩, ⟨"body:24", "13", "", 12, 8, "body"⟩, ⟨"body:24", "15", "", 14, 2, "body"⟩, ⟨"body:24", "19", "", 19, 5, "body"⟩, ⟨"body:24", "21", "", 21, 2, "body"⟩, ⟨"body:24", "12", "", 11, 1, "body"⟩, ⟨"body:24", "22", "", 22, 0, "body"⟩]
def instr_800_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-IX-1872", 102), ("body:4", "Companies Act, 1913", 962), ("body:4", "ACT-II-1912", 28), ("body:5", "ACT-XXVI-1881", 561), ("body:8", "ACT-XXVI-1881", 561), ("body:19", "ACT-XXXIX-1925", 630)]
def instr_800_defRefs : List (String × String × Nat) :=
  []
def instr_800 : Instr :=
  { code := "ACT-X-1920",
    title := "Securities Act, 1920",
    year := 1920,
    sections := instr_800_sections,
    defs := instr_800_defs,
    internalRefs := instr_800_internalRefs,
    externalRefs := instr_800_externalRefs,
    defRefs := instr_800_defRefs }
theorem instr_800_missing_sec : internalMissingSectionFaults instr_800 = [] := by decide +kernel
theorem instr_800_omitted_sec : internalOmittedSectionFaults instr_800 = [] := by decide +kernel
theorem instr_800_missing_sub : internalMissingSubFaults instr_800 = [] := by decide +kernel
theorem instr_800_omitted_sub : internalOmittedSubFaults instr_800 = [] := by decide +kernel
theorem instr_800_external : externalFaults statuteIndex statuteIndexTree instr_800 = [("body:4", "Companies Act, 1913")] := by decide +kernel
theorem instr_800_defrefs : defRefFaults instr_800 = [] := by decide +kernel
theorem instr_800_dup_secs : duplicateSectionKeys instr_800 = [] := by decide +kernel
theorem instr_800_dup_subs : duplicateSubPaths instr_800 = [] := by decide +kernel
theorem instr_800_body_gaps : bodySectionGaps instr_800 = [] := by decide +kernel

-- ACT-III-2015: Securities Act, 2015
def instr_801_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:accredited", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"ii/a", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:auditor", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:balloter", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:bank", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:central depository", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:clearing facility", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:clearing house", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:clearing member", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:commissioner", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:company", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:control", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:customer", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:customer assets", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:customer money", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:default proceedings", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:default regulations", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:depository receipt", .inForce⟩, ⟨"xx/a", .inForce⟩, ⟨"xx/b", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:expert", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:family", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:futures broker", .inForce⟩, ⟨"xxiv/a", .inForce⟩, ⟨"xxiv/b", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:futures exchange", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:holding company", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:licenced person", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"def:listed company", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"def:listed securities", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"def:majority shareholder", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"def:margin", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"def:market contract", .inForce⟩, ⟨"xxxiii/a", .inForce⟩, ⟨"xxxiii/b", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"def:money", .inForce⟩, ⟨"xxxv", .inForce⟩, ⟨"xxxvi", .inForce⟩, ⟨"def:offeror", .inForce⟩, ⟨"xxxvii", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xxxviii", .inForce⟩, ⟨"xxxix", .inForce⟩, ⟨"def:private company", .inForce⟩, ⟨"xl", .inForce⟩, ⟨"xli", .inForce⟩, ⟨"def:prospectus", .inForce⟩, ⟨"xlii", .inForce⟩, ⟨"def:public company", .inForce⟩, ⟨"xliii", .inForce⟩, ⟨"def:qualified institutional buyer", .inForce⟩, ⟨"xliii/a", .inForce⟩, ⟨"xliii/b", .inForce⟩, ⟨"xliii/c", .inForce⟩, ⟨"xliv", .inForce⟩, ⟨"def:quotation and trade reporting system", .inForce⟩, ⟨"xlv", .inForce⟩, ⟨"def:record", .inForce⟩, ⟨"xlvi", .inForce⟩, ⟨"def:regulated market", .inForce⟩, ⟨"xlvii", .inForce⟩, ⟨"def:regulated person", .inForce⟩, ⟨"xlviii", .inForce⟩, ⟨"def:regulated securities activity", .inForce⟩, ⟨"xlix", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:representative", .inForce⟩, ⟨"li", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"lii", .inForce⟩, ⟨"lii/a", .inForce⟩, ⟨"lii/b", .inForce⟩, ⟨"lii/c", .inForce⟩, ⟨"lii/d", .inForce⟩, ⟨"lii/e", .inForce⟩, ⟨"lii/f", .inForce⟩, ⟨"lii/g", .inForce⟩, ⟨"lii/h", .inForce⟩, ⟨"lii/i", .inForce⟩, ⟨"lii/a", .inForce⟩, ⟨"lii/b", .inForce⟩, ⟨"lii/c", .inForce⟩, ⟨"lii/d", .inForce⟩, ⟨"liii", .inForce⟩, ⟨"def:securities adviser", .inForce⟩, ⟨"liii/a", .inForce⟩, ⟨"liii/b", .inForce⟩, ⟨"liii/c", .inForce⟩, ⟨"liii/c/i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"liv", .inForce⟩, ⟨"def:securities broker", .inForce⟩, ⟨"liv/a", .inForce⟩, ⟨"liv/b", .inForce⟩, ⟨"def:securities exchange", .inForce⟩, ⟨"lvi", .inForce⟩, ⟨"def:securities manager", .inForce⟩, ⟨"lvii", .inForce⟩, ⟨"def:securities market", .inForce⟩, ⟨"lviii", .inForce⟩, ⟨"def:senior management officer", .inForce⟩, ⟨"lix", .inForce⟩, ⟨"lx", .inForce⟩, ⟨"def:shelf registration", .inForce⟩, ⟨"def:subsidiary", .inForce⟩, ⟨"lxii", .inForce⟩, ⟨"lxii/a", .inForce⟩, ⟨"lxii/b", .inForce⟩, ⟨"lxiii", .inForce⟩, ⟨"def:trading in securities", .inForce⟩, ⟨"lxiii/a", .inForce⟩, ⟨"lxiii/b", .inForce⟩, ⟨"def:TRE certificate", .inForce⟩, ⟨"lxv", .inForce⟩, ⟨"def:TRE certificate holder", .inForce⟩, ⟨"lxvi", .inForce⟩, ⟨"def:underwriter", .inForce⟩, ⟨"lxvi/a", .inForce⟩, ⟨"lxvi/b", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/a/i", .inForce⟩, ⟨"5/a/ii", .inForce⟩, ⟨"5/a/iii", .inForce⟩, ⟨"5/a/iv", .inForce⟩, ⟨"5/a/v", .inForce⟩, ⟨"5/a/vi", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/b/i", .inForce⟩, ⟨"5/b/ii", .inForce⟩, ⟨"5/b/iii", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/c/i", .inForce⟩, ⟨"5/c/ii", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"9/c", .inForce⟩, ⟨"9/d", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/a", .inForce⟩, ⟨"11/b", .inForce⟩, ⟨"11/c", .inForce⟩, ⟨"12", .inForce⟩]⟩]
def instr_801_sections_1 : List Section :=
  [⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/w", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/y", .inForce⟩, ⟨"1/z", .inForce⟩, ⟨"1/aa", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/iv/a", .inForce⟩, ⟨"1/iv/b", .inForce⟩, ⟨"1/iv/c", .inForce⟩, ⟨"1/iv/d", .inForce⟩, ⟨"1/iv/e", .inForce⟩, ⟨"1/iv/f", .inForce⟩, ⟨"1/iv/g", .inForce⟩, ⟨"1/iv/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:defaulter", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:market charge", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:market collateral", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/a/i", .inForce⟩, ⟨"5/a/ii", .inForce⟩, ⟨"5/a/iii", .inForce⟩, ⟨"5/a/iv", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/b/i", .inForce⟩, ⟨"5/b/ii", .inForce⟩, ⟨"5/b/iii", .inForce⟩, ⟨"5/b/iv", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"9/c", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩]
def instr_801_sections_2 : List Section :=
  [⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:CDS element", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:investor account", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:investor account holder", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"e", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"e/iii", .inForce⟩, ⟨"e/iv", .inForce⟩, ⟨"e/v", .inForce⟩, ⟨"e/vi", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/a/i", .inForce⟩, ⟨"5/a/ii", .inForce⟩, ⟨"5/a/iii", .inForce⟩, ⟨"5/a/iv", .inForce⟩, ⟨"5/a/v", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/b/i", .inForce⟩, ⟨"5/b/ii", .inForce⟩, ⟨"5/b/iii", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩]
def instr_801_sections_3 : List Section :=
  [⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/iv/a", .inForce⟩, ⟨"1/iv/b", .inForce⟩, ⟨"1/iv/c", .inForce⟩, ⟨"1/iv/d", .inForce⟩, ⟨"1/iv/e", .inForce⟩, ⟨"1/iv/f", .inForce⟩, ⟨"1/iv/g", .inForce⟩, ⟨"1/iv/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, []⟩,
   ⟨"body", "67", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/e/i", .inForce⟩, ⟨"2/e/ii", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, []⟩,
   ⟨"body", "77", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩]⟩,
   ⟨"body", "79", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "81", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "82", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "85", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "86", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩]
def instr_801_sections_4 : List Section :=
  [⟨"body", "87", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/d/i", .inForce⟩, ⟨"4/d/ii", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "88", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"9/c", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩]⟩,
   ⟨"body", "89", .inForce, []⟩,
   ⟨"body", "90", .inForce, []⟩,
   ⟨"body", "91", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "92", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "93", .inForce, []⟩,
   ⟨"body", "94", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "95", .inForce, []⟩,
   ⟨"body", "96", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "97", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "98", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/d/iii", .inForce⟩, ⟨"1/d/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/a/i", .inForce⟩, ⟨"4/a/ii", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "99", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "100", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩]⟩,
   ⟨"body", "101", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "102", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "103", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "104", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "105", .inForce, []⟩,
   ⟨"body", "106", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "107", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "108", .inForce, [⟨"a", .inForce⟩, ⟨"def:acquirer", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:manager to the offer", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:offer period", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:persons acting in concert", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩, ⟨"d/iv", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:public announcement", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:public offer", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:relative", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:voting shares", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:target company", .inForce⟩]⟩,
   ⟨"body", "109", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/i/ii", .inForce⟩, ⟨"1/i/iii", .inForce⟩, ⟨"1/i/iv", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/i/i", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "110", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "111", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "112", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "113", .inForce, []⟩,
   ⟨"body", "114", .inForce, []⟩,
   ⟨"body", "115", .inForce, []⟩,
   ⟨"body", "116", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "117", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "118", .inForce, []⟩,
   ⟨"body", "119", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "120", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "121", .inForce, []⟩,
   ⟨"body", "122", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "123", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_801_sections_5 : List Section :=
  [⟨"body", "124", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩]⟩,
   ⟨"body", "125", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "126", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "127", .inForce, []⟩,
   ⟨"body", "128", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "129", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "130", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "131", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "132", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "133", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩]⟩,
   ⟨"body", "134", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "135", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "136", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "137", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "138", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "139", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩]⟩,
   ⟨"body", "140", .inForce, []⟩,
   ⟨"body", "141", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "142", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "143", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "144", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "145", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "146", .inForce, []⟩,
   ⟨"body", "147", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "148", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩]⟩,
   ⟨"body", "149", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "150", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "151", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/d/i", .inForce⟩, ⟨"2/d/ii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/a/i", .inForce⟩, ⟨"3/a/ii", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_801_sections_6 : List Section :=
  [⟨"body", "152", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/a/v", .inForce⟩, ⟨"1/a/vi", .inForce⟩, ⟨"1/a/vii", .inForce⟩, ⟨"1/a/viii", .inForce⟩, ⟨"1/a/ix", .inForce⟩, ⟨"1/a/x", .inForce⟩, ⟨"1/a/xi", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"1/b/viii", .inForce⟩, ⟨"1/b/ix", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "153", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩]⟩,
   ⟨"body", "154", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩]⟩,
   ⟨"body", "155", .inForce, []⟩,
   ⟨"body", "156", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "157", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "158", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "159", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "160", .inForce, []⟩,
   ⟨"body", "161", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "162", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "163", .inForce, []⟩,
   ⟨"body", "164", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "165", .inForce, []⟩,
   ⟨"body", "166", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "167", .inForce, []⟩,
   ⟨"body", "168", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "169", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/y", .inForce⟩, ⟨"2/z", .inForce⟩, ⟨"2/aa", .inForce⟩, ⟨"2/bb", .inForce⟩, ⟨"2/cc", .inForce⟩, ⟨"2/dd", .inForce⟩, ⟨"2/ee", .inForce⟩, ⟨"2/ff", .inForce⟩, ⟨"2/gg", .inForce⟩, ⟨"2/hh", .inForce⟩, ⟨"2/hh/ii", .inForce⟩, ⟨"2/jj", .inForce⟩, ⟨"2/kk", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "170", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "171", .inForce, []⟩,
   ⟨"body", "172", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "173", .inForce, []⟩,
   ⟨"body", "174", .inForce, []⟩,
   ⟨"body", "175", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "176", .inForce, []⟩,
   ⟨"body", "177", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩]⟩,
   ⟨"body", "178", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"sch1", "32C", .inForce, []⟩]
def instr_801_sections : List Section :=
  instr_801_sections_0 ++ (instr_801_sections_1 ++ (instr_801_sections_2 ++ (instr_801_sections_3 ++ (instr_801_sections_4 ++ (instr_801_sections_5 ++ (instr_801_sections_6))))))
def instr_801_defs : List String :=
  ["accredited", "auditor", "balloter", "bank", "central depository", "clearing facility", "clearing house", "clearing member", "Commission", "commissioner", "company", "control", "Court", "customer", "customer assets", "customer money", "default proceedings", "default regulations", "depository receipt", "expert", "family", "futures broker", "futures exchange", "holding company", "licenced person", "listed company", "listed securities", "majority shareholder", "margin", "market contract", "money", "offeror", "prescribed", "private company", "prospectus", "public company", "qualified institutional buyer", "quotation and trade reporting system", "record", "regulated market", "regulated person", "regulated securities activity", "regulations", "representative", "rules", "securities adviser", "securities broker", "securities exchange", "securities manager", "securities market", "senior management officer", "shelf registration", "subsidiary", "trading in securities", "TRE certificate", "TRE certificate holder", "underwriter", "defaulter", "market charge", "market collateral", "CDS element", "investor account", "investor account holder", "acquirer", "manager to the offer", "offer period", "persons acting in concert", "public announcement", "public offer", "relative", "voting shares", "target company"]
def instr_801_internalRefs_0 : List InternalRef :=
  [⟨"body:2", "67", "", 66, 9, "body"⟩, ⟨"body:2", "49", "", 48, 17, "body"⟩, ⟨"body:2", "24", "", 23, 17, "body"⟩, ⟨"body:2", "63", "", 62, 9, "body"⟩, ⟨"body:2", "5", "", 4, 22, "body"⟩, ⟨"body:2", "2", "a", 1, 159, "body"⟩, ⟨"body:3", "5", "", 4, 22, "body"⟩, ⟨"body:4", "4", "2", 3, 10, "body"⟩, ⟨"body:4", "4", "1/b", 3, 2, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "4", 4, 3, "body"⟩, ⟨"body:5", "5", "5/c/ii", 4, 18, "body"⟩, ⟨"body:6", "7", "", 6, 38, "body"⟩, ⟨"body:6", "8", "", 7, 5, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "5", "4", 4, 3, "body"⟩, ⟨"body:7", "7", "4", 6, 34, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "3", 7, 2, "body"⟩, ⟨"body:8", "8", "3", 7, 2, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:13", "13", "1/c", 12, 3, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:14", "4", "", 3, 14, "body"⟩, ⟨"body:14", "5", "", 4, 22, "body"⟩, ⟨"body:14", "12", "", 11, 11, "body"⟩, ⟨"body:14", "13", "", 12, 16, "body"⟩, ⟨"body:14", "14", "1/b", 13, 22, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "1/h", 13, 22, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:15", "14", "", 13, 22, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:22", "24", "", 23, 17, "body"⟩, ⟨"body:23", "23", "2", 22, 8, "body"⟩, ⟨"body:23", "23", "1/b", 22, 2, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:24", "24", "4", 23, 3, "body"⟩, ⟨"body:25", "26", "", 25, 31, "body"⟩, ⟨"body:25", "27", "", 26, 5, "body"⟩, ⟨"body:25", "25", "1", 24, 0, "body"⟩, ⟨"body:26", "24", "4", 23, 3, "body"⟩, ⟨"body:26", "26", "1", 25, 0, "body"⟩, ⟨"body:26", "26", "6", 25, 27, "body"⟩, ⟨"body:27", "27", "1", 26, 0, "body"⟩, ⟨"body:27", "27", "3", 26, 2, "body"⟩, ⟨"body:27", "27", "3", 26, 2, "body"⟩, ⟨"body:30", "30", "1", 29, 0, "body"⟩, ⟨"body:30", "30", "1", 29, 0, "body"⟩, ⟨"body:31", "31", "1", 30, 0, "body"⟩, ⟨"body:32", "13", "", 12, 16, "body"⟩, ⟨"body:32", "32", "1", 31, 0, "body"⟩, ⟨"body:33", "23", "", 22, 12, "body"⟩, ⟨"body:33", "24", "", 23, 17, "body"⟩, ⟨"body:33", "31", "", 30, 9, "body"⟩, ⟨"body:33", "32", "", 31, 11, "body"⟩, ⟨"body:33", "33", "1/b", 32, 2, "body"⟩, ⟨"body:33", "33", "1", 32, 0, "body"⟩, ⟨"body:33", "33", "1/h", 32, 8, "body"⟩, ⟨"body:33", "33", "1", 32, 0, "body"⟩, ⟨"body:34", "33", "", 32, 18, "body"⟩, ⟨"body:37", "37", "4", 36, 7, "body"⟩, ⟨"body:39", "39", "1", 38, 0, "body"⟩, ⟨"body:39", "39", "2", 38, 4, "body"⟩, ⟨"body:39", "39", "1", 38, 0, "body"⟩, ⟨"body:39", "39", "2", 38, 4, "body"⟩, ⟨"body:39", "39", "1", 38, 0, "body"⟩, ⟨"body:39", "39", "2", 38, 4, "body"⟩, ⟨"body:39", "39", "3", 38, 9, "body"⟩, ⟨"body:39", "39", "4", 38, 10, "body"⟩, ⟨"body:40", "39", "1/b", 38, 2, "body"⟩, ⟨"body:40", "40", "2", 39, 1, "body"⟩, ⟨"body:44", "44", "2", 43, 1, "body"⟩, ⟨"body:44", "44", "1", 43, 0, "body"⟩, ⟨"body:47", "49", "", 48, 17, "body"⟩, ⟨"body:49", "49", "1", 48, 0, "body"⟩, ⟨"body:49", "49", "4", 48, 3, "body"⟩, ⟨"body:50", "49", "4/b", 48, 17, "body"⟩, ⟨"body:50", "50", "1", 49, 0, "body"⟩, ⟨"body:51", "49", "4", 48, 3, "body"⟩, ⟨"body:51", "51", "3", 50, 11, "body"⟩, ⟨"body:52", "52", "1", 51, 0, "body"⟩, ⟨"body:52", "52", "3", 51, 2, "body"⟩, ⟨"body:52", "52", "3", 51, 2, "body"⟩, ⟨"body:55", "55", "1", 54, 0, "body"⟩, ⟨"body:56", "13", "", 12, 16, "body"⟩, ⟨"body:56", "32", "", 31, 11, "body"⟩, ⟨"body:56", "56", "1", 55, 0, "body"⟩, ⟨"body:56", "56", "1", 55, 0, "body"⟩, ⟨"body:57", "48", "", 47, 14, "body"⟩, ⟨"body:57", "49", "", 48, 17, "body"⟩, ⟨"body:57", "57", "1/b", 56, 21, "body"⟩, ⟨"body:57", "57", "1", 56, 0, "body"⟩, ⟨"body:57", "57", "1/h", 56, 21, "body"⟩, ⟨"body:57", "57", "1", 56, 0, "body"⟩, ⟨"body:58", "57", "", 56, 21, "body"⟩, ⟨"body:64", "64", "1", 63, 0, "body"⟩, ⟨"body:67", "72", "", 71, 18, "body"⟩, ⟨"body:68", "151", "", 150, 15, "body"⟩, ⟨"body:69", "68", "", 67, 8, "body"⟩, ⟨"body:69", "151", "", 150, 15, "body"⟩, ⟨"body:69", "68", "1/b", 67, 5, "body"⟩, ⟨"body:69", "69", "2", 68, 1, "body"⟩, ⟨"body:72", "72", "1", 71, 0, "body"⟩, ⟨"body:73", "72", "", 71, 18, "body"⟩, ⟨"body:75", "169", "", 168, 43, "body"⟩, ⟨"body:75", "75", "1", 74, 0, "body"⟩, ⟨"body:77", "77", "1", 76, 0, "body"⟩, ⟨"body:77", "77", "1", 76, 0, "body"⟩, ⟨"body:78", "169", "", 168, 43, "body"⟩, ⟨"body:78", "78", "1/a", 77, 1, "body"⟩, ⟨"body:78", "78", "2", 77, 4, "body"⟩, ⟨"body:79", "79", "1", 78, 0, "body"⟩, ⟨"body:80", "169", "", 168, 43, "body"⟩, ⟨"body:81", "81", "1", 80, 0, "body"⟩, ⟨"body:81", "81", "1", 80, 0, "body"⟩, ⟨"body:81", "81", "4", 80, 6, "body"⟩, ⟨"body:82", "86", "", 85, 3, "body"⟩, ⟨"body:82", "82", "1", 81, 0, "body"⟩, ⟨"body:83", "83", "1", 82, 0, "body"⟩, ⟨"body:85", "78", "", 77, 11, "body"⟩, ⟨"body:85", "79", "", 78, 4, "body"⟩, ⟨"body:86", "84", "", 83, 2, "body"⟩, ⟨"body:86", "85", "", 84, 2, "body"⟩, ⟨"body:86", "78", "", 77, 11, "body"⟩, ⟨"body:86", "79", "", 78, 4, "body"⟩, ⟨"body:87", "87", "2", 86, 1, "body"⟩, ⟨"body:87", "87", "7", 86, 18, "body"⟩, ⟨"body:88", "92", "", 91, 2, "body"⟩, ⟨"body:88", "93", "", 92, 0, "body"⟩, ⟨"body:88", "88", "1", 87, 0, "body"⟩, ⟨"body:93", "89", "", 88, 0, "body"⟩, ⟨"body:94", "89", "", 88, 0, "body"⟩, ⟨"body:94", "88", "", 87, 15, "body"⟩, ⟨"body:96", "96", "4", 95, 6, "body"⟩, ⟨"body:96", "96", "1/a", 95, 1, "body"⟩, ⟨"body:96", "96", "1/b", 95, 2, "body"⟩, ⟨"body:96", "96", "1/c", 95, 3, "body"⟩, ⟨"body:96", "96", "1", 95, 0, "body"⟩, ⟨"body:98", "98", "1", 97, 0, "body"⟩, ⟨"body:98", "98", "1", 97, 0, "body"⟩, ⟨"body:101", "104", "", 103, 1, "body"⟩, ⟨"body:101", "101", "", 100, 14, "body"⟩, ⟨"body:101", "107", "", 106, 2, "body"⟩, ⟨"body:101", "101", "", 100, 14, "body"⟩, ⟨"body:101", "107", "", 106, 2, "body"⟩, ⟨"body:101", "101", "1", 100, 0, "body"⟩, ⟨"body:101", "101", "1", 100, 0, "body"⟩, ⟨"body:101", "101", "2", 100, 3, "body"⟩, ⟨"body:102", "101", "", 100, 14, "body"⟩, ⟨"body:102", "101", "", 100, 14, "body"⟩, ⟨"body:102", "101", "1", 100, 0, "body"⟩, ⟨"body:103", "101", "", 100, 14, "body"⟩, ⟨"body:103", "107", "", 106, 2, "body"⟩, ⟨"body:103", "103", "1", 102, 0, "body"⟩, ⟨"body:105", "104", "", 103, 1, "body"⟩, ⟨"body:106", "105", "", 104, 0, "body"⟩, ⟨"body:106", "101", "", 100, 14, "body"⟩, ⟨"body:106", "102", "", 101, 3, "body"⟩, ⟨"body:106", "103", "", 102, 6, "body"⟩, ⟨"body:106", "104", "", 103, 1, "body"⟩, ⟨"body:106", "105", "", 104, 0, "body"⟩, ⟨"body:106", "107", "", 106, 2, "body"⟩, ⟨"body:107", "107", "1", 106, 0, "body"⟩, ⟨"body:109", "109", "2", 108, 15, "body"⟩, ⟨"body:109", "109", "1", 108, 0, "body"⟩, ⟨"body:110", "110", "2", 109, 1, "body"⟩, ⟨"body:110", "110", "1", 109, 0, "body"⟩, ⟨"body:110", "110", "1", 109, 0, "body"⟩, ⟨"body:110", "110", "1", 109, 0, "body"⟩, ⟨"body:114", "111", "", 110, 4, "body"⟩, ⟨"body:119", "119", "5", 118, 8, "body"⟩, ⟨"body:120", "120", "1", 119, 0, "body"⟩, ⟨"body:122", "121", "", 120, 0, "body"⟩, ⟨"body:122", "122", "2", 121, 1, "body"⟩, ⟨"body:123", "123", "1", 122, 0, "body"⟩, ⟨"body:124", "124", "1", 123, 0, "body"⟩, ⟨"body:126", "122", "", 121, 6, "body"⟩, ⟨"body:127", "130", "", 129, 10, "body"⟩, ⟨"body:128", "128", "2/a", 127, 2, "body"⟩, ⟨"body:128", "128", "2/b", 127, 3, "body"⟩, ⟨"body:130", "130", "a", 129, 0, "body"⟩, ⟨"body:130", "130", "b", 129, 1, "body"⟩, ⟨"body:130", "130", "c", 129, 2, "body"⟩, ⟨"body:130", "130", "d", 129, 3, "body"⟩, ⟨"body:130", "130", "e", 129, 4, "body"⟩, ⟨"body:130", "130", "f", 129, 5, "body"⟩, ⟨"body:130", "130", "g", 129, 6, "body"⟩, ⟨"body:130", "130", "h", 129, 7, "body"⟩, ⟨"body:130", "130", "a", 129, 0, "body"⟩, ⟨"body:130", "130", "b", 129, 1, "body"⟩, ⟨"body:130", "130", "c", 129, 2, "body"⟩, ⟨"body:130", "130", "d", 129, 3, "body"⟩, ⟨"body:130", "130", "e", 129, 4, "body"⟩, ⟨"body:130", "130", "f", 129, 5, "body"⟩]
def instr_801_internalRefs_1 : List InternalRef :=
  [⟨"body:130", "130", "g", 129, 6, "body"⟩, ⟨"body:130", "130", "h", 129, 7, "body"⟩, ⟨"body:130", "130", "i", 129, 8, "body"⟩, ⟨"body:132", "132", "1", 131, 0, "body"⟩, ⟨"body:137", "137", "2", 136, 1, "body"⟩, ⟨"body:138", "138", "1", 137, 0, "body"⟩, ⟨"body:138", "138", "1", 137, 0, "body"⟩, ⟨"body:138", "138", "3", 137, 2, "body"⟩, ⟨"body:139", "139", "1/a", 138, 1, "body"⟩, ⟨"body:139", "139", "1/b", 138, 2, "body"⟩, ⟨"body:139", "139", "1/c", 138, 3, "body"⟩, ⟨"body:139", "139", "2/a", 138, 5, "body"⟩, ⟨"body:139", "139", "2/a", 138, 5, "body"⟩, ⟨"body:139", "139", "2/b", 138, 6, "body"⟩, ⟨"body:139", "139", "2/c", 138, 7, "body"⟩, ⟨"body:139", "139", "2/c", 138, 7, "body"⟩, ⟨"body:139", "139", "2/d", 138, 8, "body"⟩, ⟨"body:140", "138", "", 137, 8, "body"⟩, ⟨"body:140", "139", "", 138, 15, "body"⟩, ⟨"body:141", "141", "1/a", 140, 1, "body"⟩, ⟨"body:141", "141", "1/b", 140, 2, "body"⟩, ⟨"body:141", "141", "1/c", 140, 3, "body"⟩, ⟨"body:142", "143", "", 142, 8, "body"⟩, ⟨"body:142", "144", "", 143, 2, "body"⟩, ⟨"body:142", "145", "", 144, 2, "body"⟩, ⟨"body:147", "147", "2", 146, 1, "body"⟩, ⟨"body:148", "148", "2/a", 147, 2, "body"⟩, ⟨"body:149", "149", "1", 148, 0, "body"⟩, ⟨"body:150", "154", "", 153, 9, "body"⟩, ⟨"body:150", "151", "", 150, 15, "body"⟩, ⟨"body:150", "151", "", 150, 15, "body"⟩, ⟨"body:150", "149", "", 148, 8, "body"⟩, ⟨"body:150", "151", "", 150, 15, "body"⟩, ⟨"body:150", "150", "1/i", 149, 19, "body"⟩, ⟨"body:150", "150", "1/ii", 149, 19, "body"⟩, ⟨"body:150", "150", "1/iii", 149, 19, "body"⟩, ⟨"body:150", "150", "2", 149, 6, "body"⟩, ⟨"body:150", "150", "2", 149, 6, "body"⟩, ⟨"body:150", "150", "1/b", 149, 2, "body"⟩, ⟨"body:151", "151", "2", 150, 1, "body"⟩, ⟨"body:151", "151", "2", 150, 1, "body"⟩, ⟨"body:151", "151", "3/a/ii", 150, 11, "body"⟩, ⟨"body:152", "151", "", 150, 15, "body"⟩, ⟨"body:152", "152", "4", 151, 25, "body"⟩, ⟨"body:152", "152", "3", 151, 24, "body"⟩, ⟨"body:152", "152", "3", 151, 24, "body"⟩, ⟨"body:152", "152", "1/b/iii", 151, 16, "body"⟩, ⟨"body:154", "147", "", 146, 4, "body"⟩, ⟨"body:154", "148", "", 147, 7, "body"⟩, ⟨"body:154", "127", "", 126, 0, "body"⟩, ⟨"body:154", "148", "", 147, 7, "body"⟩, ⟨"body:158", "158", "a", 157, 0, "body"⟩, ⟨"body:158", "158", "b", 157, 1, "body"⟩, ⟨"body:158", "158", "c", 157, 2, "body"⟩, ⟨"body:158", "158", "d", 157, 3, "body"⟩, ⟨"body:159", "128", "", 127, 10, "body"⟩, ⟨"body:159", "132", "", 131, 5, "body"⟩, ⟨"body:159", "133", "", 132, 13, "body"⟩, ⟨"body:159", "134", "", 133, 3, "body"⟩, ⟨"body:159", "135", "", 134, 3, "body"⟩, ⟨"body:159", "136", "", 135, 4, "body"⟩, ⟨"body:159", "3", "", 2, 2, "body"⟩, ⟨"body:159", "22", "", 21, 2, "body"⟩, ⟨"body:159", "64", "1", 63, 0, "body"⟩, ⟨"body:159", "92", "", 91, 2, "body"⟩, ⟨"body:159", "159", "1", 158, 0, "body"⟩, ⟨"body:159", "159", "2", 158, 3, "body"⟩, ⟨"body:159", "159", "3", 158, 6, "body"⟩, ⟨"body:159", "159", "4", 158, 10, "body"⟩, ⟨"body:159", "159", "5", 158, 11, "body"⟩, ⟨"body:159", "159", "5", 158, 11, "body"⟩, ⟨"body:159", "159", "1", 158, 0, "body"⟩, ⟨"body:159", "159", "2", 158, 3, "body"⟩, ⟨"body:159", "159", "3", 158, 6, "body"⟩, ⟨"body:159", "159", "4", 158, 10, "body"⟩, ⟨"body:159", "159", "5", 158, 11, "body"⟩, ⟨"body:159", "159", "6", 158, 17, "body"⟩, ⟨"body:159", "159", "7", 158, 20, "body"⟩, ⟨"body:161", "161", "1", 160, 0, "body"⟩, ⟨"body:161", "161", "1", 160, 0, "body"⟩, ⟨"body:162", "161", "", 160, 7, "body"⟩, ⟨"body:164", "139", "", 138, 15, "body"⟩, ⟨"body:164", "164", "1", 163, 0, "body"⟩, ⟨"body:166", "166", "1", 165, 0, "body"⟩, ⟨"body:169", "169", "1", 168, 0, "body"⟩, ⟨"body:170", "170", "1", 169, 0, "body"⟩, ⟨"body:175", "175", "1", 174, 0, "body"⟩]
def instr_801_internalRefs : List InternalRef :=
  instr_801_internalRefs_0 ++ (instr_801_internalRefs_1)
def instr_801_externalRefs_0 : List (String × String × Nat) :=
  [("body:2", "ORD-X-1961", 775), ("body:2", "ORD-LVII-1962", 726), ("body:2", "ACT-XIX-1997", 371), ("body:2", "ACT-XLII-1997", 389), ("body:2", "ACT-XLII-1997", 389), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "ACT-XV-2012", 422), ("body:2", "ACT-XV-2012", 422), ("body:21", "Companies Ordinance, 1984", 962), ("body:41", "Companies Ordinance, 1984", 962), ("body:41", "Companies Ordinance, 1984", 962), ("body:46", "ACT-XIX-1997", 371), ("body:46", "ACT-XIX-1997", 371), ("body:46", "ACT-XIX-1997", 371), ("body:46", "ACT-XIX-1997", 371), ("body:48", "Companies Ordinance, 1984", 962), ("body:48", "ACT-XIX-1997", 371), ("body:50", "ACT-XIX-1997", 371), ("body:50", "ACT-XIX-1997", 371), ("body:54", "ACT-XIX-1997", 371), ("body:55", "ACT-XIX-1997", 371), ("body:57", "ACT-XIX-1997", 371), ("body:61", "ACT-XIX-1997", 371), ("body:64", "Companies Ordinance, 1984", 962), ("body:83", "Companies Ordinance, 1984", 962), ("body:109", "Companies Ordinance, 1984", 962), ("body:109", "ORD-LII-2000", 714), ("body:119", "Companies Ordinance, 1984", 962), ("body:119", "Companies Ordinance, 1984", 962), ("body:119", "Companies Ordinance, 1984", 962), ("body:119", "Companies Ordinance, 1984", 962), ("body:119", "Companies Ordinance, 1984", 962), ("body:141", "ACT-V-1908", 165), ("body:141", "ACT-XLV-1860", 399), ("body:141", "ACT-XLV-1860", 399), ("body:148", "Companies Ordinance, 1984", 962), ("body:148", "Companies Ordinance, 1984", 962), ("body:161", "ACT-XLII-1997", 389), ("body:162", "ACT-XLII-1997", 389), ("body:162", "ACT-V-1908", 165), ("body:162", "ACT-V-1908", 165), ("body:163", "ACT-V-1898", 164), ("body:164", "ACT-V-1898", 164), ("body:164", "ACT-V-1898", 164), ("body:164", "ACT-V-1898", 164), ("body:168", "ACT-IX-1872", 102), ("body:168", "ACT-XXVI-1881", 561), ("body:168", "ACT-IV-1882", 76), ("body:168", "Companies Ordinance, 1984", 962), ("body:177", "Securities and Exchange Ordinance, 1969", 962), ("body:177", "Securities and Exchange Ordinance, 1969", 962), ("body:177", "Securities and Exchange Ordinance, 1969", 962), ("body:177", "Securities and Exchange Ordinance, 1969", 962), ("body:177", "Securities and Exchange Ordinance 1969", 962)]
def instr_801_externalRefs_1 : List (String × String × Nat) :=
  [("body:177", "Securities and Exchange Ordinance, 1969", 962), ("body:177", "ORD-CIII-2002", 656), ("body:177", "Securities and Exchange Ordinance, 1969", 962), ("body:177", "Securities and Exchange Ordinance, 1969", 962), ("body:177", "Securities and Exchange Ordinance, 1969", 962), ("body:177", "Securities and Exchange Ordinance, 1969", 962), ("body:177", "ORD-CIII-2002", 656), ("sch1:32C", "Companies Ordinance, 1984", 962)]
def instr_801_externalRefs : List (String × String × Nat) :=
  instr_801_externalRefs_0 ++ (instr_801_externalRefs_1)
def instr_801_defRefs : List (String × String × Nat) :=
  [("body:2", "company", 10)]
def instr_801 : Instr :=
  { code := "ACT-III-2015",
    title := "Securities Act, 2015",
    year := 2015,
    sections := instr_801_sections,
    defs := instr_801_defs,
    internalRefs := instr_801_internalRefs,
    externalRefs := instr_801_externalRefs,
    defRefs := instr_801_defRefs }
def instr_801_missing_sec_expected_0 : List (String × String) :=
  []
theorem instr_801_missing_sec_0 : internalMissingSectionFaults ⟨"", "", 0, instr_801_sections, [], instr_801_internalRefs_0, [], []⟩ = instr_801_missing_sec_expected_0 := by decide +kernel
def instr_801_missing_sec_expected_1 : List (String × String) :=
  []
theorem instr_801_missing_sec_1 : internalMissingSectionFaults ⟨"", "", 0, instr_801_sections, [], instr_801_internalRefs_1, [], []⟩ = instr_801_missing_sec_expected_1 := by decide +kernel
theorem instr_801_missing_sec : internalMissingSectionFaults instr_801 = instr_801_missing_sec_expected_0 ++ (instr_801_missing_sec_expected_1) :=
  ((splitMissingSection instr_801 instr_801_sections instr_801_internalRefs_0 (instr_801_internalRefs_1) rfl rfl).trans
    (appEq instr_801_missing_sec_0 instr_801_missing_sec_1))
def instr_801_omitted_sec_expected_0 : List (String × String) :=
  []
theorem instr_801_omitted_sec_0 : internalOmittedSectionFaults ⟨"", "", 0, instr_801_sections, [], instr_801_internalRefs_0, [], []⟩ = instr_801_omitted_sec_expected_0 := by decide +kernel
def instr_801_omitted_sec_expected_1 : List (String × String) :=
  []
theorem instr_801_omitted_sec_1 : internalOmittedSectionFaults ⟨"", "", 0, instr_801_sections, [], instr_801_internalRefs_1, [], []⟩ = instr_801_omitted_sec_expected_1 := by decide +kernel
theorem instr_801_omitted_sec : internalOmittedSectionFaults instr_801 = instr_801_omitted_sec_expected_0 ++ (instr_801_omitted_sec_expected_1) :=
  ((splitOmittedSection instr_801 instr_801_sections instr_801_internalRefs_0 (instr_801_internalRefs_1) rfl rfl).trans
    (appEq instr_801_omitted_sec_0 instr_801_omitted_sec_1))
def instr_801_missing_sub_expected_0 : List (String × String × String) :=
  [("body:2", "2", "a"), ("body:14", "14", "1/b"), ("body:14", "14", "1/h"), ("body:50", "49", "4/b"), ("body:57", "57", "1/b"), ("body:57", "57", "1/h")]
theorem instr_801_missing_sub_0 : internalMissingSubFaults ⟨"", "", 0, instr_801_sections, [], instr_801_internalRefs_0, [], []⟩ = instr_801_missing_sub_expected_0 := by decide +kernel
def instr_801_missing_sub_expected_1 : List (String × String × String) :=
  [("body:150", "150", "1/i"), ("body:150", "150", "1/ii"), ("body:150", "150", "1/iii")]
theorem instr_801_missing_sub_1 : internalMissingSubFaults ⟨"", "", 0, instr_801_sections, [], instr_801_internalRefs_1, [], []⟩ = instr_801_missing_sub_expected_1 := by decide +kernel
theorem instr_801_missing_sub : internalMissingSubFaults instr_801 = instr_801_missing_sub_expected_0 ++ (instr_801_missing_sub_expected_1) :=
  ((splitMissingSub instr_801 instr_801_sections instr_801_internalRefs_0 (instr_801_internalRefs_1) rfl rfl).trans
    (appEq instr_801_missing_sub_0 instr_801_missing_sub_1))
def instr_801_omitted_sub_expected_0 : List (String × String × String) :=
  []
theorem instr_801_omitted_sub_0 : internalOmittedSubFaults ⟨"", "", 0, instr_801_sections, [], instr_801_internalRefs_0, [], []⟩ = instr_801_omitted_sub_expected_0 := by decide +kernel
def instr_801_omitted_sub_expected_1 : List (String × String × String) :=
  []
theorem instr_801_omitted_sub_1 : internalOmittedSubFaults ⟨"", "", 0, instr_801_sections, [], instr_801_internalRefs_1, [], []⟩ = instr_801_omitted_sub_expected_1 := by decide +kernel
theorem instr_801_omitted_sub : internalOmittedSubFaults instr_801 = instr_801_omitted_sub_expected_0 ++ (instr_801_omitted_sub_expected_1) :=
  ((splitOmittedSub instr_801 instr_801_sections instr_801_internalRefs_0 (instr_801_internalRefs_1) rfl rfl).trans
    (appEq instr_801_omitted_sub_0 instr_801_omitted_sub_1))
def instr_801_external_expected_0 : List (String × String) :=
  [("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:21", "Companies Ordinance, 1984"), ("body:41", "Companies Ordinance, 1984"), ("body:41", "Companies Ordinance, 1984"), ("body:48", "Companies Ordinance, 1984"), ("body:64", "Companies Ordinance, 1984"), ("body:83", "Companies Ordinance, 1984"), ("body:109", "Companies Ordinance, 1984"), ("body:119", "Companies Ordinance, 1984"), ("body:119", "Companies Ordinance, 1984"), ("body:119", "Companies Ordinance, 1984"), ("body:119", "Companies Ordinance, 1984"), ("body:119", "Companies Ordinance, 1984"), ("body:148", "Companies Ordinance, 1984"), ("body:148", "Companies Ordinance, 1984"), ("body:168", "Companies Ordinance, 1984"), ("body:177", "Securities and Exchange Ordinance, 1969"), ("body:177", "Securities and Exchange Ordinance, 1969"), ("body:177", "Securities and Exchange Ordinance, 1969"), ("body:177", "Securities and Exchange Ordinance, 1969"), ("body:177", "Securities and Exchange Ordinance 1969")]
theorem instr_801_external_0 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_801_externalRefs_0, []⟩ = instr_801_external_expected_0 := by decide +kernel
def instr_801_external_expected_1 : List (String × String) :=
  [("body:177", "Securities and Exchange Ordinance, 1969"), ("body:177", "Securities and Exchange Ordinance, 1969"), ("body:177", "Securities and Exchange Ordinance, 1969"), ("body:177", "Securities and Exchange Ordinance, 1969"), ("body:177", "Securities and Exchange Ordinance, 1969"), ("sch1:32C", "Companies Ordinance, 1984")]
theorem instr_801_external_1 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_801_externalRefs_1, []⟩ = instr_801_external_expected_1 := by decide +kernel
theorem instr_801_external : externalFaults statuteIndex statuteIndexTree instr_801 = instr_801_external_expected_0 ++ (instr_801_external_expected_1) :=
  ((splitExternal statuteIndex statuteIndexTree instr_801 instr_801_externalRefs_0 (instr_801_externalRefs_1) rfl).trans
    (appEq instr_801_external_0 instr_801_external_1))
theorem instr_801_defrefs : defRefFaults instr_801 = [] := by decide +kernel
theorem instr_801_dup_secs : duplicateSectionKeys instr_801 = [] := by decide +kernel
def instr_801_dup_subs_expected_0 : List (String × String) := [("body:2", "lii/a"), ("body:2", "lii/b"), ("body:2", "lii/c"), ("body:2", "lii/d"), ("body:2", "ii")]
theorem instr_801_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_801_sections_0, [], [], [], []⟩ = instr_801_dup_subs_expected_0 := by decide +kernel
def instr_801_dup_subs_expected_1 : List (String × String) := []
theorem instr_801_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_801_sections_1, [], [], [], []⟩ = instr_801_dup_subs_expected_1 := by decide +kernel
def instr_801_dup_subs_expected_2 : List (String × String) := []
theorem instr_801_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_801_sections_2, [], [], [], []⟩ = instr_801_dup_subs_expected_2 := by decide +kernel
def instr_801_dup_subs_expected_3 : List (String × String) := []
theorem instr_801_dup_subs_3 : duplicateSubPaths ⟨"", "", 0, instr_801_sections_3, [], [], [], []⟩ = instr_801_dup_subs_expected_3 := by decide +kernel
def instr_801_dup_subs_expected_4 : List (String × String) := [("body:108", "d/i"), ("body:108", "d/ii")]
theorem instr_801_dup_subs_4 : duplicateSubPaths ⟨"", "", 0, instr_801_sections_4, [], [], [], []⟩ = instr_801_dup_subs_expected_4 := by decide +kernel
def instr_801_dup_subs_expected_5 : List (String × String) := []
theorem instr_801_dup_subs_5 : duplicateSubPaths ⟨"", "", 0, instr_801_sections_5, [], [], [], []⟩ = instr_801_dup_subs_expected_5 := by decide +kernel
def instr_801_dup_subs_expected_6 : List (String × String) := [("body:159", "5/a"), ("body:159", "5/b"), ("body:169", "2")]
theorem instr_801_dup_subs_6 : duplicateSubPaths ⟨"", "", 0, instr_801_sections_6, [], [], [], []⟩ = instr_801_dup_subs_expected_6 := by decide +kernel
theorem instr_801_dup_subs : duplicateSubPaths instr_801 = instr_801_dup_subs_expected_0 ++ (instr_801_dup_subs_expected_1 ++ (instr_801_dup_subs_expected_2 ++ (instr_801_dup_subs_expected_3 ++ (instr_801_dup_subs_expected_4 ++ (instr_801_dup_subs_expected_5 ++ (instr_801_dup_subs_expected_6)))))) := ((splitDupSub instr_801_sections_0 (instr_801_sections_1 ++ (instr_801_sections_2 ++ (instr_801_sections_3 ++ (instr_801_sections_4 ++ (instr_801_sections_5 ++ (instr_801_sections_6))))))).trans (appEq instr_801_dup_subs_0 ((splitDupSub instr_801_sections_1 (instr_801_sections_2 ++ (instr_801_sections_3 ++ (instr_801_sections_4 ++ (instr_801_sections_5 ++ (instr_801_sections_6)))))).trans (appEq instr_801_dup_subs_1 ((splitDupSub instr_801_sections_2 (instr_801_sections_3 ++ (instr_801_sections_4 ++ (instr_801_sections_5 ++ (instr_801_sections_6))))).trans (appEq instr_801_dup_subs_2 ((splitDupSub instr_801_sections_3 (instr_801_sections_4 ++ (instr_801_sections_5 ++ (instr_801_sections_6)))).trans (appEq instr_801_dup_subs_3 ((splitDupSub instr_801_sections_4 (instr_801_sections_5 ++ (instr_801_sections_6))).trans (appEq instr_801_dup_subs_4 ((splitDupSub instr_801_sections_5 (instr_801_sections_6)).trans (appEq instr_801_dup_subs_5 instr_801_dup_subs_6))))))))))))
theorem instr_801_body_gaps : bodySectionGaps instr_801 = [] := by decide +kernel

-- ACT-XLII-1997: Securities and Exchange Commission of Pakistan Act, 1997
def instr_802_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:appointed day", .inForce⟩, ⟨"1/aa", .inForce⟩, ⟨"def:administered legislation", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:civil servant", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:clearing house", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:Commissioner", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:committee", .inForce⟩, ⟨"1/i/ia", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:dealing in securities", .inForce⟩, ⟨"1/j/i", .inForce⟩, ⟨"1/j/ii", .inForce⟩, ⟨"1/ja", .inForce⟩, ⟨"def:document", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:employee'", .inForce⟩, ⟨"1/ka", .inForce⟩, ⟨"def:financial services", .inForce⟩, ⟨"1/kb", .inForce⟩, ⟨"def:financial services market", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"1/l/la", .inForce⟩, ⟨"def:Law of insurance", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:NBFI", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:Ordinance", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:private sector person", .inForce⟩, ⟨"1/pa", .inForce⟩, ⟨"def:regulated activity", .inForce⟩, ⟨"1/pb", .inForce⟩, ⟨"def:regulated person", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"def:self regulatory organization", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"def:specified", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:subordinate legislation", .inForce⟩, ⟨"1/w", .inForce⟩, ⟨"def:systemic risk", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "11A", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iia", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/a/iv", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/fa", .inForce⟩, ⟨"4/fb", .inForce⟩, ⟨"4/fc", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"4/ha", .inForce⟩, ⟨"4/ha/i", .inForce⟩, ⟨"4/ha/ia", .inForce⟩, ⟨"4/j", .inForce⟩, ⟨"4/ja", .inForce⟩, ⟨"4/jb", .inForce⟩, ⟨"4/k", .inForce⟩, ⟨"4/l", .inForce⟩, ⟨"4/m", .inForce⟩, ⟨"4/n", .inForce⟩, ⟨"4/o", .inForce⟩, ⟨"4/p", .inForce⟩, ⟨"4/q", .inForce⟩, ⟨"4/r", .inForce⟩, ⟨"4/s", .inForce⟩, ⟨"4/t", .inForce⟩, ⟨"4/u", .inForce⟩, ⟨"4/v", .inForce⟩, ⟨"4/w", .inForce⟩, ⟨"4/x", .inForce⟩, ⟨"4/y", .inForce⟩, ⟨"4/z", .inForce⟩, ⟨"4/za", .inForce⟩, ⟨"4/zb", .inForce⟩, ⟨"4/zc", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/ba", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩, ⟨"6/f", .inForce⟩, ⟨"6/fa", .inForce⟩, ⟨"6/fb", .inForce⟩, ⟨"6/fc", .inForce⟩, ⟨"6/fd", .inForce⟩, ⟨"6/fe", .inForce⟩, ⟨"6/g", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iia", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/a/v", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_802_sections_1 : List Section :=
  [⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/da", .inForce⟩, ⟨"4/db", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "28A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1A/a", .inForce⟩, ⟨"1A/b", .inForce⟩, ⟨"1A/c", .inForce⟩, ⟨"1A/d", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"1B/b", .inForce⟩, ⟨"1C", .inForce⟩, ⟨"1D", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "31A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩]⟩,
   ⟨"body", "32A", .inForce, []⟩,
   ⟨"body", "32B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/a/i", .inForce⟩, ⟨"5/a/ii", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/a/i", .inForce⟩, ⟨"8/a/ii", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"9/c", .inForce⟩, ⟨"9/d", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/a", .inForce⟩, ⟨"11/b", .inForce⟩, ⟨"11/b/i", .inForce⟩, ⟨"11/b/ii", .inForce⟩, ⟨"12", .inForce⟩, ⟨"7", .inForce⟩, ⟨"13", .inForce⟩, ⟨"13/a", .inForce⟩, ⟨"13/b", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "36A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "36B", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36C", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "36D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"5/g", .inForce⟩, ⟨"5/h", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/j", .inForce⟩, ⟨"5/k", .inForce⟩, ⟨"5/m", .inForce⟩, ⟨"5/n", .inForce⟩]⟩]
def instr_802_sections_2 : List Section :=
  [⟨"body", "36E", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "36F", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "36G", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "36H", .inForce, [⟨"a", .inForce⟩, ⟨"def:auditor", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:audit firm", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:AOB", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:employee", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:fund", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:member AOB", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:nominating committee", .inForce⟩, ⟨"i", .inForce⟩, ⟨"i/ii", .inForce⟩, ⟨"i/iii", .inForce⟩, ⟨"i/iv", .inForce⟩, ⟨"i/v", .inForce⟩, ⟨"i/i", .inForce⟩, ⟨"def:public interest company", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:QAB", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:registered audit firm", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:specified", .inForce⟩]⟩,
   ⟨"body", "36I", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "36J", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "36K", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "36L", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36M", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "36N", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "36O", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "36P", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "36Q", .inForce, []⟩,
   ⟨"body", "36R", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36S", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36T", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36U", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "36V", .inForce, []⟩,
   ⟨"body", "36W", .inForce, []⟩,
   ⟨"body", "36X", .inForce, []⟩,
   ⟨"body", "36Y", .inForce, []⟩,
   ⟨"body", "36Z", .inForce, []⟩,
   ⟨"body", "36AA", .inForce, []⟩,
   ⟨"body", "36BB", .inForce, []⟩,
   ⟨"body", "36CC", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "38A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40AA", .inForce, []⟩,
   ⟨"body", "40B", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "41A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩]⟩,
   ⟨"body", "41B", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42B", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "42C", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "42D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "42E", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"ea", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩]
def instr_802_sections_3 : List Section :=
  [⟨"body", "43A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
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
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "9", .inForce, []⟩]
def instr_802_sections : List Section :=
  instr_802_sections_0 ++ (instr_802_sections_1 ++ (instr_802_sections_2 ++ (instr_802_sections_3)))
def instr_802_defs : List String :=
  ["appointed day", "administered legislation", "Authority", "Board", "Chairman", "civil servant", "clearing house", "Commission", "Commissioner", "committee", "Court", "dealing in securities", "document", "employee'", "financial services", "financial services market", "Fund", "Law of insurance", "Member", "NBFI", "Ordinance", "private sector person", "regulated activity", "regulated person", "regulations", "rules", "Schedule", "self regulatory organization", "specified", "subordinate legislation", "systemic risk", "auditor", "audit firm", "AOB", "employee", "fund", "Institute", "member AOB", "nominating committee", "public interest company", "QAB", "registered audit firm"]
def instr_802_internalRefs : List InternalRef :=
  [⟨"body:1", "43", "", 88, 11, "body"⟩, ⟨"body:1", "43", "", 88, 11, "body"⟩, ⟨"body:2", "43", "", 88, 11, "body"⟩, ⟨"body:2", "12", "", 13, 17, "body"⟩, ⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:2", "23", "", 24, 8, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩, ⟨"body:7", "7", "1", 7, 0, "body"⟩, ⟨"body:7", "7", "1", 7, 0, "body"⟩, ⟨"body:7", "7", "2", 7, 1, "body"⟩, ⟨"body:9", "9", "2", 9, 1, "body"⟩, ⟨"body:12", "12", "2/a/i", 13, 3, "body"⟩, ⟨"body:12", "12", "2/a/ii", 13, 4, "body"⟩, ⟨"body:16", "25", "", 26, 6, "body"⟩, ⟨"body:16", "16", "2", 17, 1, "body"⟩, ⟨"body:16", "16", "7", 17, 9, "body"⟩, ⟨"body:16", "16", "8", 17, 12, "body"⟩, ⟨"body:16", "16", "9", 17, 4, "body"⟩, ⟨"body:16", "16", "4", 17, 6, "body"⟩, ⟨"body:16", "16", "7/a", 17, 10, "body"⟩, ⟨"body:16", "16", "7", 17, 9, "body"⟩, ⟨"body:17", "17", "1", 18, 0, "body"⟩, ⟨"body:18", "12", "5", 13, 12, "body"⟩, ⟨"body:19", "18", "", 19, 5, "body"⟩, ⟨"body:19", "18", "", 19, 5, "body"⟩, ⟨"body:19", "19", "2", 20, 1, "body"⟩, ⟨"body:20", "10", "", 10, 2, "body"⟩, ⟨"body:20", "20", "4", 21, 3, "body"⟩, ⟨"body:20", "20", "6/e", 21, 50, "body"⟩, ⟨"body:21", "24", "2", 25, 6, "body"⟩, ⟨"body:25", "25", "2", 26, 1, "body"⟩, ⟨"body:27", "27", "2", 28, 1, "body"⟩, ⟨"body:28A", "28A", "1", 30, 0, "body"⟩, ⟨"body:28A", "28A", "1", 30, 0, "body"⟩, ⟨"body:28A", "28A", "3", 30, 2, "body"⟩, ⟨"body:28A", "28A", "3", 30, 2, "body"⟩, ⟨"body:29", "29", "2/a", 31, 6, "body"⟩, ⟨"body:29", "29", "2/a", 31, 6, "body"⟩, ⟨"body:29", "29", "2/b", 31, 7, "body"⟩, ⟨"body:29", "29", "2/c", 31, 8, "body"⟩, ⟨"body:29", "29", "2/c", 31, 8, "body"⟩, ⟨"body:29", "29", "2/d", 31, 9, "body"⟩, ⟨"body:30", "30", "3", 32, 13, "body"⟩, ⟨"body:30", "30", "1", 32, 0, "body"⟩, ⟨"body:30", "30", "1", 32, 0, "body"⟩, ⟨"body:30", "30", "6", 32, 18, "body"⟩, ⟨"body:31", "30", "1", 32, 0, "body"⟩, ⟨"body:31", "30", "2", 32, 12, "body"⟩, ⟨"body:31", "31", "1", 33, 0, "body"⟩, ⟨"body:31", "31", "2", 33, 1, "body"⟩, ⟨"body:31", "31", "3", 33, 3, "body"⟩, ⟨"body:31", "31", "4", 33, 4, "body"⟩, ⟨"body:32", "29", "1", 31, 0, "body"⟩, ⟨"body:32", "32", "4", 35, 3, "body"⟩, ⟨"body:32", "32", "1", 35, 0, "body"⟩, ⟨"body:32", "32", "2", 35, 1, "body"⟩, ⟨"body:32B", "34", "", 39, 6, "body"⟩, ⟨"body:33", "33", "2", 38, 6, "body"⟩, ⟨"body:33", "33", "1", 38, 0, "body"⟩, ⟨"body:34", "32B", "2", 37, 1, "body"⟩, ⟨"body:34", "34", "1", 39, 0, "body"⟩, ⟨"body:34", "34", "1", 39, 0, "body"⟩, ⟨"body:34", "34", "1", 39, 0, "body"⟩, ⟨"body:35", "35", "1", 40, 0, "body"⟩, ⟨"body:35", "35", "1", 40, 0, "body"⟩, ⟨"body:35", "35", "1", 40, 0, "body"⟩, ⟨"body:35", "35", "6", 40, 12, "body"⟩, ⟨"body:35", "35", "9", 40, 22, "body"⟩, ⟨"body:35", "35", "8", 40, 17, "body"⟩, ⟨"body:35", "35", "8", 40, 17, "body"⟩, ⟨"body:35", "35", "8", 40, 17, "body"⟩, ⟨"body:35", "35", "6", 40, 12, "body"⟩, ⟨"body:35", "35", "7", 40, 16, "body"⟩, ⟨"body:35", "35", "8", 40, 17, "body"⟩, ⟨"body:35", "35", "10", 40, 27, "body"⟩, ⟨"body:35", "35", "11", 40, 28, "body"⟩, ⟨"body:35", "35", "4", 40, 6, "body"⟩, ⟨"body:35", "35", "5", 40, 7, "body"⟩, ⟨"body:35", "35", "7", 40, 16, "body"⟩, ⟨"body:35", "35", "8", 40, 17, "body"⟩, ⟨"body:35", "35", "1", 40, 0, "body"⟩, ⟨"body:36", "35", "", 40, 38, "body"⟩, ⟨"body:36", "36", "a", 41, 0, "body"⟩, ⟨"body:36A", "36B", "", 43, 8, "body"⟩, ⟨"body:36A", "28A", "", 30, 8, "body"⟩, ⟨"body:36A", "29", "", 31, 17, "body"⟩, ⟨"body:36B", "36A", "", 42, 6, "body"⟩, ⟨"body:36D", "36D", "1", 45, 0, "body"⟩, ⟨"body:36E", "36E", "3", 46, 18, "body"⟩, ⟨"body:36G", "40B", "", 78, 0, "body"⟩, ⟨"body:36H", "36", "", 41, 5, "body"⟩, ⟨"body:36H", "36Z", "", 67, 0, "body"⟩, ⟨"body:36K", "36T", "1", 61, 0, "body"⟩, ⟨"body:36K", "36T", "2", 61, 2, "body"⟩, ⟨"body:36M", "36M", "1", 54, 0, "body"⟩, ⟨"body:36M", "36M", "1", 54, 0, "body"⟩, ⟨"body:36N", "36Q", "", 58, 0, "body"⟩, ⟨"body:36O", "36O", "2", 56, 1, "body"⟩, ⟨"body:36P", "36P", "1", 57, 0, "body"⟩, ⟨"body:36T", "36W", "", 64, 0, "body"⟩, ⟨"body:36U", "36U", "1", 62, 0, "body"⟩, ⟨"body:36U", "36U", "2/b", 62, 4, "body"⟩, ⟨"body:36CC", "36CC", "2", 70, 7, "body"⟩, ⟨"body:36CC", "36CC", "1", 70, 0, "body"⟩, ⟨"body:37", "37", "1", 71, 0, "body"⟩, ⟨"body:38", "32", "", 35, 9, "body"⟩, ⟨"body:38", "38", "1", 72, 0, "body"⟩, ⟨"body:38", "38", "1", 72, 0, "body"⟩, ⟨"body:39", "39", "2", 74, 1, "body"⟩, ⟨"body:40", "20", "4", 21, 3, "body"⟩, ⟨"body:40A", "39", "", 74, 2, "body"⟩, ⟨"body:40A", "40", "", 75, 4, "body"⟩, ⟨"body:40A", "40A", "1", 76, 0, "body"⟩, ⟨"body:42B", "34", "", 39, 6, "body"⟩, ⟨"body:42B", "33", "", 38, 10, "body"⟩, ⟨"body:42B", "34", "", 39, 6, "body"⟩, ⟨"body:42B", "42B", "1", 84, 0, "body"⟩, ⟨"body:42B", "42B", "2", 84, 3, "body"⟩, ⟨"body:42B", "42B", "3", 84, 5, "body"⟩, ⟨"body:42D", "42D", "1", 86, 0, "body"⟩, ⟨"body:43", "43", "3", 88, 11, "body"⟩, ⟨"body:43", "43", "4", 88, 11, "body"⟩, ⟨"body:43", "43", "5", 88, 11, "body"⟩, ⟨"body:43", "43", "6", 88, 11, "body"⟩, ⟨"body:43", "43", "7", 88, 11, "body"⟩, ⟨"body:43", "43", "b", 88, 1, "body"⟩, ⟨"body:43", "43", "e", 88, 4, "body"⟩, ⟨"body:43", "43", "e", 88, 4, "body"⟩, ⟨"body:43", "43", "e", 88, 4, "body"⟩, ⟨"body:43", "43", "e", 88, 4, "body"⟩, ⟨"body:43", "43", "e", 88, 4, "body"⟩, ⟨"body:43", "43", "h", 88, 8, "body"⟩, ⟨"body:43A", "43A", "1/b", 89, 2, "body"⟩, ⟨"body:43A", "43A", "1/b", 89, 2, "body"⟩, ⟨"body:43A", "43A", "1/b", 89, 2, "body"⟩]
def instr_802_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Ordinance, 1984", 962), ("body:2", "ACT-LXXI-1973", 151), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Insurance Ordinance, 2000", 962), ("body:2", "ORD-LVII-1962", 726), ("body:2", "Companies Ordinance, 1984", 962), ("body:20", "Securities and Exchange Ordinance, 1969", 962), ("body:20", "ORD-XXXI-1980", 911), ("body:22", "ACT-X-1897", 260), ("body:23", "Securities and Exchange Ordinance, 1969", 962), ("body:23", "ORD-XXXI-1980", 911), ("body:27", "ACT-II-1882", 23), ("body:30", "ACT-V-1908", 165), ("body:30", "PO-X-1984", 961), ("body:30", "ACT-XLV-1860", 399), ("body:30", "ACT-XLV-1860", 399), ("body:31A", "ORD-LVII-1962", 726), ("body:36H", "ORD-X-1961", 775), ("body:36H", "ACT-IX-1932", 109), ("body:36H", "ORD-X-1961", 775), ("body:36U", "ACT-V-1908", 165), ("body:37", "ACT-V-1898", 164), ("body:38", "ACT-V-1898", 164), ("body:38", "ACT-V-1898", 164), ("body:38", "ACT-V-1898", 164), ("body:41B", "ORD-XVIII-1999", 848), ("body:41B", "ACT-VIII-1975", 248), ("body:42", "ACT-XLV-1860", 399), ("body:42B", "ACT-V-1908", 165), ("body:42B", "ACT-V-1908", 165), ("body:42C", "ACT-V-1898", 164), ("body:42C", "PO-X-1984", 961), ("body:42D", "ORD-LVII-1962", 726), ("body:42D", "PO-X-1984", 961), ("sch1:1", "ACT-IV-1939", 85), ("sch1:2", "Securities and Exchange Ordinance, 1969", 962), ("sch1:3", "ACT-X-1974", 267), ("sch1:4", "ORD-XXXI-1980", 911), ("sch1:5", "Companies Ordinance, 1984", 962), ("sch1:6", "ACT-XIX-1997", 371), ("sch1:7", "Insurance Ordinance, 2000", 962), ("sch1:8", "ACT-XV-2012", 422), ("sch1:9", "ACT-III-2015", 69)]
def instr_802_defRefs : List (String × String × Nat) :=
  []
def instr_802 : Instr :=
  { code := "ACT-XLII-1997",
    title := "Securities and Exchange Commission of Pakistan Act, 1997",
    year := 1997,
    sections := instr_802_sections,
    defs := instr_802_defs,
    internalRefs := instr_802_internalRefs,
    externalRefs := instr_802_externalRefs,
    defRefs := instr_802_defRefs }
theorem instr_802_missing_sec : internalMissingSectionFaults instr_802 = [] := by decide +kernel
theorem instr_802_omitted_sec : internalOmittedSectionFaults instr_802 = [] := by decide +kernel
theorem instr_802_missing_sub : internalMissingSubFaults instr_802 = [("body:43", "43", "3"), ("body:43", "43", "4"), ("body:43", "43", "5"), ("body:43", "43", "6"), ("body:43", "43", "7")] := by decide +kernel
theorem instr_802_omitted_sub : internalOmittedSubFaults instr_802 = [] := by decide +kernel
theorem instr_802_external : externalFaults statuteIndex statuteIndexTree instr_802 = [("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Insurance Ordinance, 2000"), ("body:2", "Companies Ordinance, 1984"), ("body:20", "Securities and Exchange Ordinance, 1969"), ("body:23", "Securities and Exchange Ordinance, 1969"), ("sch1:2", "Securities and Exchange Ordinance, 1969"), ("sch1:5", "Companies Ordinance, 1984"), ("sch1:7", "Insurance Ordinance, 2000")] := by decide +kernel
theorem instr_802_defrefs : defRefFaults instr_802 = [] := by decide +kernel
theorem instr_802_dup_secs : duplicateSectionKeys instr_802 = ["sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:5", "sch1:6", "sch1:7", "sch1:8", "sch1:9"] := by decide +kernel
def instr_802_dup_subs_expected_0 : List (String × String) := [("body:16", "9")]
theorem instr_802_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_802_sections_0, [], [], [], []⟩ = instr_802_dup_subs_expected_0 := by decide +kernel
def instr_802_dup_subs_expected_1 : List (String × String) := [("body:31", "2"), ("body:35", "7")]
theorem instr_802_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_802_sections_1, [], [], [], []⟩ = instr_802_dup_subs_expected_1 := by decide +kernel
def instr_802_dup_subs_expected_2 : List (String × String) := []
theorem instr_802_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_802_sections_2, [], [], [], []⟩ = instr_802_dup_subs_expected_2 := by decide +kernel
def instr_802_dup_subs_expected_3 : List (String × String) := []
theorem instr_802_dup_subs_3 : duplicateSubPaths ⟨"", "", 0, instr_802_sections_3, [], [], [], []⟩ = instr_802_dup_subs_expected_3 := by decide +kernel
theorem instr_802_dup_subs : duplicateSubPaths instr_802 = instr_802_dup_subs_expected_0 ++ (instr_802_dup_subs_expected_1 ++ (instr_802_dup_subs_expected_2 ++ (instr_802_dup_subs_expected_3))) := ((splitDupSub instr_802_sections_0 (instr_802_sections_1 ++ (instr_802_sections_2 ++ (instr_802_sections_3)))).trans (appEq instr_802_dup_subs_0 ((splitDupSub instr_802_sections_1 (instr_802_sections_2 ++ (instr_802_sections_3))).trans (appEq instr_802_dup_subs_1 ((splitDupSub instr_802_sections_2 (instr_802_sections_3)).trans (appEq instr_802_dup_subs_2 instr_802_dup_subs_3))))))
theorem instr_802_body_gaps : bodySectionGaps instr_802 = [] := by decide +kernel

-- ACT-XXXV-1952: Security of Pakistan Act, 1952
def instr_803_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:document", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:press", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/prov", .inForce⟩, ⟨"9/expl", .inForce⟩]⟩,
   ⟨"body", "3A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "3B", .inForce, []⟩,
   ⟨"body", "3C", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .omitted, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .omitted, []⟩,
   ⟨"body", "8", .omitted, []⟩,
   ⟨"body", "9", .omitted, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/expl", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "11B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "18", .omitted, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩]
def instr_803_defs : List String :=
  ["Board", "Code", "document", "press"]
def instr_803_internalRefs : List InternalRef :=
  [⟨"body:3", "6A", "", 9, 4, "body"⟩, ⟨"body:3", "6A", "", 9, 4, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "5", 2, 12, "body"⟩, ⟨"body:3", "3", "1/b", 2, 2, "body"⟩, ⟨"body:3", "3", "2", 2, 9, "body"⟩, ⟨"body:3", "3", "1/b", 2, 2, "body"⟩, ⟨"body:3A", "3A", "1", 3, 0, "body"⟩, ⟨"body:3A", "3A", "1", 3, 0, "body"⟩, ⟨"body:3A", "3A", "3", 3, 2, "body"⟩, ⟨"body:3A", "3A", "1", 3, 0, "body"⟩, ⟨"body:4", "3", "1", 2, 0, "body"⟩, ⟨"body:6", "3", "1", 2, 0, "body"⟩, ⟨"body:6", "10", "", 13, 13, "body"⟩, ⟨"body:6", "11", "", 14, 7, "body"⟩, ⟨"body:6", "11A", "", 15, 12, "body"⟩, ⟨"body:6", "3", "1/b", 2, 2, "body"⟩, ⟨"body:6", "6", "2", 8, 2, "body"⟩, ⟨"body:6A", "3", "1/b", 2, 2, "body"⟩, ⟨"body:6A", "3", "1/b", 2, 2, "body"⟩, ⟨"body:6A", "6A", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "1", 13, 0, "body"⟩, ⟨"body:10", "10", "1", 13, 0, "body"⟩, ⟨"body:10", "10", "1", 13, 0, "body"⟩, ⟨"body:10", "10", "3", 13, 2, "body"⟩, ⟨"body:10", "10", "3", 13, 2, "body"⟩, ⟨"body:10", "10", "1", 13, 0, "body"⟩, ⟨"body:11", "11", "1/a", 14, 1, "body"⟩, ⟨"body:11", "11", "1/b", 14, 2, "body"⟩, ⟨"body:11", "11", "1/d", 14, 4, "body"⟩, ⟨"body:11A", "11B", "5", 16, 4, "body"⟩, ⟨"body:11A", "11A", "1", 15, 0, "body"⟩, ⟨"body:11A", "11A", "2", 15, 1, "body"⟩, ⟨"body:11A", "11A", "2", 15, 1, "body"⟩, ⟨"body:11A", "11A", "1", 15, 0, "body"⟩, ⟨"body:11A", "11A", "4", 15, 3, "body"⟩, ⟨"body:11A", "11A", "1", 15, 0, "body"⟩, ⟨"body:11A", "11A", "1", 15, 0, "body"⟩, ⟨"body:11A", "11A", "2", 15, 1, "body"⟩, ⟨"body:11A", "11A", "7", 15, 6, "body"⟩, ⟨"body:11B", "11A", "1", 15, 0, "body"⟩, ⟨"body:11B", "11B", "1", 16, 0, "body"⟩, ⟨"body:11B", "11B", "4", 16, 3, "body"⟩, ⟨"body:11C", "11A", "", 15, 12, "body"⟩, ⟨"body:11C", "11A", "", 15, 12, "body"⟩, ⟨"body:11C", "11A", "", 15, 12, "body"⟩, ⟨"body:11C", "11A", "", 15, 12, "body"⟩, ⟨"body:11C", "11B", "", 16, 5, "body"⟩, ⟨"body:11C", "11A", "1", 15, 0, "body"⟩, ⟨"body:12", "12", "1", 18, 0, "body"⟩, ⟨"body:12", "12", "2", 18, 1, "body"⟩, ⟨"body:12", "12", "1", 18, 0, "body"⟩, ⟨"body:13", "11", "", 14, 7, "body"⟩, ⟨"body:13", "12", "", 18, 6, "body"⟩, ⟨"body:17", "3", "5/b", 2, 14, "body"⟩, ⟨"body:17", "3", "6", 2, 15, "body"⟩, ⟨"body:17", "4", "2", 6, 4, "body"⟩, ⟨"body:17", "13", "", 19, 0, "body"⟩]
def instr_803_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:2", "ACT-V-1898", 164), ("body:3B", "ACT-V-1898", 164), ("body:10", "Political Parties Act, 1962", 962), ("body:11A", "Pakistan (Amendment) Ordinance, 1961", 962), ("body:11B", "Companies Act, 1913", 962), ("body:11C", "Companies Act, 1913", 962), ("body:14", "ACT-XLV-1860", 399)]
def instr_803_defRefs : List (String × String × Nat) :=
  []
def instr_803 : Instr :=
  { code := "ACT-XXXV-1952",
    title := "Security of Pakistan Act, 1952",
    year := 1952,
    sections := instr_803_sections,
    defs := instr_803_defs,
    internalRefs := instr_803_internalRefs,
    externalRefs := instr_803_externalRefs,
    defRefs := instr_803_defRefs }
theorem instr_803_missing_sec : internalMissingSectionFaults instr_803 = [] := by decide +kernel
theorem instr_803_omitted_sec : internalOmittedSectionFaults instr_803 = [] := by decide +kernel
theorem instr_803_missing_sub : internalMissingSubFaults instr_803 = [] := by decide +kernel
theorem instr_803_omitted_sub : internalOmittedSubFaults instr_803 = [] := by decide +kernel
theorem instr_803_external : externalFaults statuteIndex statuteIndexTree instr_803 = [("body:2", "the Constitution"), ("body:10", "Political Parties Act, 1962"), ("body:11A", "Pakistan (Amendment) Ordinance, 1961"), ("body:11B", "Companies Act, 1913"), ("body:11C", "Companies Act, 1913")] := by decide +kernel
theorem instr_803_defrefs : defRefFaults instr_803 = [] := by decide +kernel
theorem instr_803_dup_secs : duplicateSectionKeys instr_803 = [] := by decide +kernel
theorem instr_803_dup_subs : duplicateSubPaths instr_803 = [] := by decide +kernel
theorem instr_803_body_gaps : bodySectionGaps instr_803 = [] := by decide +kernel

-- ACT-XXIX-1976: Seed Act, 1976
def instr_804_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:accredited laboratory", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:approved seed", .inForce⟩, ⟨"iia", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:basic seed", .inForce⟩, ⟨"iiia", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:certified seed", .inForce⟩, ⟨"iva", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:enlisted variety", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:genetically modified variety", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:horticulture nursery", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:hybrid", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/xa", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:misbranded seed", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .omitted⟩, ⟨"xiii", .inForce⟩, ⟨"def:notified variety or species", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:postcontrol", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:pre-basic seed", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xviia", .inForce⟩, ⟨"def:President", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:Provincial Seed Council", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:registered grower", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:registered variety", .inForce⟩, ⟨"xxa", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:released variety", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:seed", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:Seed Analyst", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:seed business", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:Seed Certification Officer", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:seed dealer", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:Seed Inspector", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"def:seed processing", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"def:species", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"def:terminator technology", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"def:truthfully labeled seed", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"def:variety", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"def:variety evaluation committee", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "3A", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "3B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "3C", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "3D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "3E", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "4A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"k/i", .inForce⟩, ⟨"k/ii", .inForce⟩, ⟨"k/iii", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩]⟩,
   ⟨"body", "7", .omitted, []⟩,
   ⟨"body", "8", .omitted, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_804_sections_1 : List Section :=
  [⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "22B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩]⟩,
   ⟨"body", "22C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "22D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "22E", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "22F", .inForce, []⟩,
   ⟨"body", "22G", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "22H", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22I", .omitted, []⟩,
   ⟨"body", "22J", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "24A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "24B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "24C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "28A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩]
def instr_804_sections : List Section :=
  instr_804_sections_0 ++ (instr_804_sections_1)
def instr_804_defs : List String :=
  ["accredited laboratory", "approved seed", "Authority", "basic seed", "Board", "certified seed", "Chairperson", "enlisted variety", "Fund", "genetically modified variety", "horticulture nursery", "hybrid", "Member", "misbranded seed", "notified variety or species", "person", "postcontrol", "pre-basic seed", "prescribed", "President", "Provincial Seed Council", "registered grower", "registered variety", "regulations", "released variety", "rules", "seed", "Seed Analyst", "seed business", "Seed Certification Officer", "seed dealer", "Seed Inspector", "seed processing", "species", "terminator technology", "truthfully labeled seed", "variety", "variety evaluation committee"]
def instr_804_internalRefs : List InternalRef :=
  [⟨"body:2", "22A", "", 28, 6, "body"⟩, ⟨"body:2", "5", "", 10, 0, "body"⟩, ⟨"body:2", "10", "", 15, 3, "body"⟩, ⟨"body:2", "9", "", 14, 0, "body"⟩, ⟨"body:2", "22A", "", 28, 6, "body"⟩, ⟨"body:2", "17", "", 22, 0, "body"⟩, ⟨"body:2", "18", "", 23, 2, "body"⟩, ⟨"body:2", "19", "", 24, 0, "body"⟩, ⟨"body:6", "6", "k", 11, 10, "body"⟩, ⟨"body:11", "10", "", 15, 3, "body"⟩, ⟨"body:13", "13", "1", 18, 0, "body"⟩, ⟨"body:13", "13", "1", 18, 0, "body"⟩, ⟨"body:15", "13", "3", 18, 2, "body"⟩, ⟨"body:16", "15", "", 20, 2, "body"⟩, ⟨"body:16", "16", "1", 21, 0, "body"⟩, ⟨"body:20", "20", "2/a", 25, 2, "body"⟩, ⟨"body:20", "20", "1", 25, 0, "body"⟩, ⟨"body:21", "20", "2/a", 25, 2, "body"⟩, ⟨"body:21", "10", "", 15, 3, "body"⟩, ⟨"body:21", "20", "2/b", 25, 3, "body"⟩, ⟨"body:21", "21", "1", 26, 0, "body"⟩, ⟨"body:22", "21", "", 26, 12, "body"⟩, ⟨"body:22A", "22E", "", 32, 3, "body"⟩, ⟨"body:22B", "22B", "1", 29, 0, "body"⟩, ⟨"body:22B", "22B", "1", 29, 0, "body"⟩, ⟨"body:22B", "22B", "5", 29, 4, "body"⟩, ⟨"body:22B", "22B", "5", 29, 4, "body"⟩, ⟨"body:22C", "22C", "6", 30, 5, "body"⟩, ⟨"body:22E", "22B", "", 29, 11, "body"⟩, ⟨"body:22E", "22C", "", 30, 9, "body"⟩, ⟨"body:22E", "22D", "", 31, 8, "body"⟩, ⟨"body:22H", "22H", "1", 35, 0, "body"⟩, ⟨"body:24C", "24A", "", 40, 1, "body"⟩, ⟨"body:28A", "28A", "1", 47, 0, "body"⟩, ⟨"body:29", "13", "", 18, 3, "body"⟩, ⟨"body:29", "13", "", 18, 3, "body"⟩, ⟨"body:29", "16", "", 21, 3, "body"⟩, ⟨"body:29", "22", "1", 27, 0, "body"⟩]
def instr_804_externalRefs : List (String × String × Nat) :=
  [("body:3E", "the Constitution", 962), ("body:4", "ACT-LXXI-1973", 151), ("body:20", "ACT-V-1898", 164), ("body:25", "ACT-V-1898", 164), ("body:26", "Evidence Act, 1872", 962), ("body:31", "Seed (Amendment) Ordinance, 2024", 962), ("body:31", "Seed (Amendment) Act, 2024", 962)]
def instr_804_defRefs : List (String × String × Nat) :=
  []
def instr_804 : Instr :=
  { code := "ACT-XXIX-1976",
    title := "Seed Act, 1976",
    year := 1976,
    sections := instr_804_sections,
    defs := instr_804_defs,
    internalRefs := instr_804_internalRefs,
    externalRefs := instr_804_externalRefs,
    defRefs := instr_804_defRefs }
theorem instr_804_missing_sec : internalMissingSectionFaults instr_804 = [] := by decide +kernel
theorem instr_804_omitted_sec : internalOmittedSectionFaults instr_804 = [] := by decide +kernel
theorem instr_804_missing_sub : internalMissingSubFaults instr_804 = [] := by decide +kernel
theorem instr_804_omitted_sub : internalOmittedSubFaults instr_804 = [] := by decide +kernel
theorem instr_804_external : externalFaults statuteIndex statuteIndexTree instr_804 = [("body:3E", "the Constitution"), ("body:26", "Evidence Act, 1872"), ("body:31", "Seed (Amendment) Ordinance, 2024"), ("body:31", "Seed (Amendment) Act, 2024")] := by decide +kernel
theorem instr_804_defrefs : defRefFaults instr_804 = [] := by decide +kernel
theorem instr_804_dup_secs : duplicateSectionKeys instr_804 = [] := by decide +kernel
def instr_804_dup_subs_expected_0 : List (String × String) := [("body:2", "i"), ("body:2", "ii"), ("body:2", "iii"), ("body:2", "iv"), ("body:2", "v"), ("body:2", "vi"), ("body:2", "vii"), ("body:2", "viii"), ("body:2", "ix"), ("body:2", "x"), ("body:2", "xi")]
theorem instr_804_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_804_sections_0, [], [], [], []⟩ = instr_804_dup_subs_expected_0 := by decide +kernel
def instr_804_dup_subs_expected_1 : List (String × String) := []
theorem instr_804_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_804_sections_1, [], [], [], []⟩ = instr_804_dup_subs_expected_1 := by decide +kernel
theorem instr_804_dup_subs : duplicateSubPaths instr_804 = instr_804_dup_subs_expected_0 ++ (instr_804_dup_subs_expected_1) := ((splitDupSub instr_804_sections_0 (instr_804_sections_1)).trans (appEq instr_804_dup_subs_0 instr_804_dup_subs_1))
theorem instr_804_body_gaps : bodySectionGaps instr_804 = [] := by decide +kernel

-- ACT-XXII-2017: Senate Secretariat Services Act, 2017
def instr_805_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .omitted⟩, ⟨"1/b", .inForce⟩, ⟨"def:BPS", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:competent authority", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:Constitution", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:employee", .inForce⟩, ⟨"1/f/i", .inForce⟩, ⟨"1/f/ii", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:Finance Committee", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:general parliamentary group", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:initial appointment", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:other categories", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:pay and allowances", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:post", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:Secretariat", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:Secretary", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:specialized parliamentary group", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:standing orders", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"1B/prov", .inForce⟩, ⟨"1C", .inForce⟩, ⟨"1C/prov", .inForce⟩, ⟨"1D", .inForce⟩, ⟨"1E", .inForce⟩, ⟨"1F", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_805_defs : List String :=
  ["BPS", "competent authority", "Chairman", "Constitution", "employee", "Finance Committee", "general parliamentary group", "Government", "initial appointment", "other categories", "pay and allowances", "post", "prescribed", "rules", "Secretariat", "Secretary", "specialized parliamentary group", "standing orders"]
def instr_805_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1A", 3, 3, "body"⟩, ⟨"body:6", "4", "", 3, 13, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "3", 5, 2, "body"⟩]
def instr_805_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2", "the Constitution", 962), ("body:19", "ACT-LXX-1973", 150)]
def instr_805_defRefs : List (String × String × Nat) :=
  []
def instr_805 : Instr :=
  { code := "ACT-XXII-2017",
    title := "Senate Secretariat Services Act, 2017",
    year := 2017,
    sections := instr_805_sections,
    defs := instr_805_defs,
    internalRefs := instr_805_internalRefs,
    externalRefs := instr_805_externalRefs,
    defRefs := instr_805_defRefs }
theorem instr_805_missing_sec : internalMissingSectionFaults instr_805 = [] := by decide +kernel
theorem instr_805_omitted_sec : internalOmittedSectionFaults instr_805 = [] := by decide +kernel
theorem instr_805_missing_sub : internalMissingSubFaults instr_805 = [] := by decide +kernel
theorem instr_805_omitted_sub : internalOmittedSubFaults instr_805 = [] := by decide +kernel
theorem instr_805_external : externalFaults statuteIndex statuteIndexTree instr_805 = [("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:2", "the Constitution")] := by decide +kernel
theorem instr_805_defrefs : defRefFaults instr_805 = [] := by decide +kernel
theorem instr_805_dup_secs : duplicateSectionKeys instr_805 = [] := by decide +kernel
theorem instr_805_dup_subs : duplicateSubPaths instr_805 = [] := by decide +kernel
theorem instr_805_body_gaps : bodySectionGaps instr_805 = [] := by decide +kernel

-- ACT-LXX-1973: Service Tribunals Act, 1973
def instr_806_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:civil servant", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Tribunal", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/c/i", .inForce⟩, ⟨"3/c/ii", .inForce⟩, ⟨"3/c/iii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/i", .inForce⟩, ⟨"7/ii", .inForce⟩]⟩,
   ⟨"body", "3A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "4A", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩]
def instr_806_defs : List String :=
  ["civil servant", "Tribunal"]
def instr_806_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 15, "body"⟩, ⟨"body:4", "3", "3", 2, 2, "body"⟩]
def instr_806_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-LXXI-1973", 151), ("body:4", "ACT-LXXI-1973", 151), ("body:5", "ACT-V-1908", 165), ("body:7", "ACT-IX-1908", 106), ("body:7", "ACT-IX-1908", 106), ("body:8", "Repeal Omitted by the Federal Laws (Revision and Declaration) Ordinance, 1981", 962)]
def instr_806_defRefs : List (String × String × Nat) :=
  []
def instr_806 : Instr :=
  { code := "ACT-LXX-1973",
    title := "Service Tribunals Act, 1973",
    year := 1973,
    sections := instr_806_sections,
    defs := instr_806_defs,
    internalRefs := instr_806_internalRefs,
    externalRefs := instr_806_externalRefs,
    defRefs := instr_806_defRefs }
theorem instr_806_missing_sec : internalMissingSectionFaults instr_806 = [] := by decide +kernel
theorem instr_806_omitted_sec : internalOmittedSectionFaults instr_806 = [] := by decide +kernel
theorem instr_806_missing_sub : internalMissingSubFaults instr_806 = [] := by decide +kernel
theorem instr_806_omitted_sub : internalOmittedSubFaults instr_806 = [] := by decide +kernel
theorem instr_806_external : externalFaults statuteIndex statuteIndexTree instr_806 = [("body:8", "Repeal Omitted by the Federal Laws (Revision and Declaration) Ordinance, 1981")] := by decide +kernel
theorem instr_806_defrefs : defRefFaults instr_806 = [] := by decide +kernel
theorem instr_806_dup_secs : duplicateSectionKeys instr_806 = [] := by decide +kernel
theorem instr_806_dup_subs : duplicateSubPaths instr_806 = [] := by decide +kernel
theorem instr_806_body_gaps : bodySectionGaps instr_806 = [] := by decide +kernel

-- ACT-VI-1972: Settlement Commissioners (Validation of Orders) Act, 1972
def instr_807_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩]
def instr_807_defs : List String :=
  []
def instr_807_internalRefs : List InternalRef :=
  []
def instr_807_externalRefs : List (String × String × Nat) :=
  [("body:2", "Displaced Persons (Compensation and Rehabilitation) Act, 1958", 962)]
def instr_807_defRefs : List (String × String × Nat) :=
  []
def instr_807 : Instr :=
  { code := "ACT-VI-1972",
    title := "Settlement Commissioners (Validation of Orders) Act, 1972",
    year := 1972,
    sections := instr_807_sections,
    defs := instr_807_defs,
    internalRefs := instr_807_internalRefs,
    externalRefs := instr_807_externalRefs,
    defRefs := instr_807_defRefs }
theorem instr_807_missing_sec : internalMissingSectionFaults instr_807 = [] := by decide +kernel
theorem instr_807_omitted_sec : internalOmittedSectionFaults instr_807 = [] := by decide +kernel
theorem instr_807_missing_sub : internalMissingSubFaults instr_807 = [] := by decide +kernel
theorem instr_807_omitted_sub : internalOmittedSubFaults instr_807 = [] := by decide +kernel
theorem instr_807_external : externalFaults statuteIndex statuteIndexTree instr_807 = [("body:2", "Displaced Persons (Compensation and Rehabilitation) Act, 1958")] := by decide +kernel
theorem instr_807_defrefs : defRefFaults instr_807 = [] := by decide +kernel
theorem instr_807_dup_secs : duplicateSectionKeys instr_807 = [] := by decide +kernel
theorem instr_807_dup_subs : duplicateSubPaths instr_807 = [] := by decide +kernel
theorem instr_807_body_gaps : bodySectionGaps instr_807 = [] := by decide +kernel

-- ACT-XV-2013: Shaheed Zulfiqar Ali Bhutto Medical University, Islamabad, Act, 2013
def instr_808_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"ga", .inForce⟩, ⟨"def:FMDC", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:hospital", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Pro-Vice Chancellor", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:registered graduate", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:constituent college or institution", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:affiliated college", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:college", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Senate", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:Teacher", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Teaching department", .inForce⟩, ⟨"v/va", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:Vice Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .omitted⟩, ⟨"7", .omitted⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩, ⟨"u", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"3B", .inForce⟩, ⟨"3B/prov", .inForce⟩, ⟨"3B/a", .inForce⟩, ⟨"3B/b", .inForce⟩, ⟨"3B/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩, ⟨"6/f", .inForce⟩, ⟨"6/g", .inForce⟩, ⟨"6/h", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"6/j", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩]
def instr_808_sections_1 : List Section :=
  [⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩, ⟨"u", .inForce⟩, ⟨"v", .inForce⟩, ⟨"w", .inForce⟩, ⟨"x", .inForce⟩, ⟨"y", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"sch1", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"sch1", "10", .inForce, []⟩,
   ⟨"sch1", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch1", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩]
def instr_808_sections_2 : List Section :=
  [⟨"sch1", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩]
def instr_808_sections : List Section :=
  instr_808_sections_0 ++ (instr_808_sections_1 ++ (instr_808_sections_2))
def instr_808_defs : List String :=
  ["Academic Council", "Authority", "Chairman", "Chancellor", "Dean", "Director", "Faculty", "FMDC", "Government", "hospital", "prescribed", "Pro-Vice Chancellor", "registered graduate", "regulations", "constituent college or institution", "affiliated college", "college", "rules", "Schedule", "Senate", "Syndicate", "Teacher", "Teaching department", "University", "Vice Chancellor"]
def instr_808_internalRefs : List InternalRef :=
  [⟨"body:2", "26", "", 25, 12, "body"⟩, ⟨"body:2", "20", "", 19, 11, "body"⟩, ⟨"body:2", "9", "", 8, 9, "body"⟩, ⟨"body:2", "14", "", 13, 3, "body"⟩, ⟨"body:2", "31", "", 30, 18, "body"⟩, ⟨"body:2", "30", "", 29, 11, "body"⟩, ⟨"body:2", "21", "", 20, 20, "body"⟩, ⟨"body:2", "24", "", 23, 17, "body"⟩, ⟨"body:2", "3", "", 2, 7, "body"⟩, ⟨"body:2", "12", "", 11, 9, "body"⟩, ⟨"body:5", "5", "3A", 4, 4, "body"⟩, ⟨"body:13", "22", "", 21, 5, "body"⟩, ⟨"body:13", "24", "", 23, 17, "body"⟩, ⟨"body:13", "13", "4", 12, 6, "body"⟩, ⟨"body:19", "34", "1", 33, 0, "body"⟩, ⟨"body:19", "19", "4", 18, 5, "body"⟩, ⟨"body:19", "19", "3", 18, 2, "body"⟩, ⟨"body:19", "19", "4", 18, 5, "body"⟩, ⟨"body:19", "19", "5", 18, 6, "body"⟩, ⟨"body:19", "19", "6", 18, 7, "body"⟩, ⟨"body:19", "19", "3", 18, 2, "body"⟩, ⟨"body:19", "19", "4", 18, 5, "body"⟩, ⟨"body:22", "30", "2", 29, 9, "body"⟩, ⟨"body:25", "30", "1", 29, 0, "body"⟩, ⟨"body:30", "30", "1", 29, 0, "body"⟩, ⟨"body:31", "7", "1", 6, 0, "body"⟩, ⟨"body:31", "31", "1", 30, 0, "body"⟩, ⟨"body:38", "38", "1", 37, 0, "body"⟩]
def instr_808_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-LXXI-1973", 151), ("body:5", "Islamabad (Amendment) Act, 2018", 962), ("body:19", "ACT-LXXI-1973", 151), ("body:19", "ACT-LXXI-1973", 151), ("body:19", "Islamabad (Amendment) Act, 2018", 962), ("body:19", "ACT-LXXI-1973", 151), ("body:19", "ACT-LXXI-1973", 151), ("body:19", "ACT-LXXI-1973", 151), ("body:19", "ACT-LXXI-1973", 151), ("body:25", "ACT-II-1882", 23), ("body:34", "Islamabad (Amendment) Act, 2018", 962), ("body:37", "ACT-XIX-1925", 359)]
def instr_808_defRefs : List (String × String × Nat) :=
  []
def instr_808 : Instr :=
  { code := "ACT-XV-2013",
    title := "Shaheed Zulfiqar Ali Bhutto Medical University, Islamabad, Act, 2013",
    year := 2013,
    sections := instr_808_sections,
    defs := instr_808_defs,
    internalRefs := instr_808_internalRefs,
    externalRefs := instr_808_externalRefs,
    defRefs := instr_808_defRefs }
theorem instr_808_missing_sec : internalMissingSectionFaults instr_808 = [] := by decide +kernel
theorem instr_808_omitted_sec : internalOmittedSectionFaults instr_808 = [] := by decide +kernel
theorem instr_808_missing_sub : internalMissingSubFaults instr_808 = [] := by decide +kernel
theorem instr_808_omitted_sub : internalOmittedSubFaults instr_808 = [] := by decide +kernel
theorem instr_808_external : externalFaults statuteIndex statuteIndexTree instr_808 = [("body:5", "Islamabad (Amendment) Act, 2018"), ("body:19", "Islamabad (Amendment) Act, 2018"), ("body:34", "Islamabad (Amendment) Act, 2018")] := by decide +kernel
theorem instr_808_defrefs : defRefFaults instr_808 = [] := by decide +kernel
theorem instr_808_dup_secs : duplicateSectionKeys instr_808 = [] := by decide +kernel
def instr_808_dup_subs_expected_0 : List (String × String) := [("body:21", "1/l")]
theorem instr_808_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_808_sections_0, [], [], [], []⟩ = instr_808_dup_subs_expected_0 := by decide +kernel
def instr_808_dup_subs_expected_1 : List (String × String) := []
theorem instr_808_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_808_sections_1, [], [], [], []⟩ = instr_808_dup_subs_expected_1 := by decide +kernel
def instr_808_dup_subs_expected_2 : List (String × String) := []
theorem instr_808_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_808_sections_2, [], [], [], []⟩ = instr_808_dup_subs_expected_2 := by decide +kernel
theorem instr_808_dup_subs : duplicateSubPaths instr_808 = instr_808_dup_subs_expected_0 ++ (instr_808_dup_subs_expected_1 ++ (instr_808_dup_subs_expected_2)) := ((splitDupSub instr_808_sections_0 (instr_808_sections_1 ++ (instr_808_sections_2))).trans (appEq instr_808_dup_subs_0 ((splitDupSub instr_808_sections_1 (instr_808_sections_2)).trans (appEq instr_808_dup_subs_1 instr_808_dup_subs_2))))
theorem instr_808_body_gaps : bodySectionGaps instr_808 = [] := by decide +kernel

-- ACT-VII-2012: Shifa Tameer-e-Millat University Act, 2012
def instr_809_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:College", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:constituent college", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:department", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Representation Committees", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Senate", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:University teachers", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/n/i", .inForce⟩, ⟨"2/n/ii", .inForce⟩, ⟨"2/n/iii", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩]
def instr_809_sections_1 : List Section :=
  [⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩]
def instr_809_sections : List Section :=
  instr_809_sections_0 ++ (instr_809_sections_1)
def instr_809_defs : List String :=
  ["Academic Council", "Authority", "Chancellor", "College", "Commission", "constituent college", "Dean", "department", "Director", "Faculty", "Government", "prescribed", "Principal", "Representation Committees", "Search Committee", "Senate", "rules", "Syndicate", "University teachers", "University", "Vice-Chancellor"]
def instr_809_internalRefs : List InternalRef :=
  [⟨"body:2", "15", "", 14, 14, "body"⟩, ⟨"body:2", "23", "", 22, 14, "body"⟩, ⟨"body:2", "8", "", 7, 13, "body"⟩, ⟨"body:2", "11", "", 10, 10, "body"⟩, ⟨"body:3", "15", "", 14, 14, "body"⟩, ⟨"body:8", "17", "", 16, 22, "body"⟩, ⟨"body:16", "23", "", 22, 14, "body"⟩, ⟨"body:16", "16", "1/e", 15, 5, "body"⟩, ⟨"body:16", "16", "1/f", 15, 6, "body"⟩, ⟨"body:16", "16", "1/g", 15, 7, "body"⟩, ⟨"body:16", "16", "1/h", 15, 8, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:16", "16", "1/e", 15, 5, "body"⟩, ⟨"body:16", "16", "1/f", 15, 6, "body"⟩, ⟨"body:16", "16", "1/g", 15, 7, "body"⟩, ⟨"body:16", "16", "1/e", 15, 5, "body"⟩, ⟨"body:16", "16", "1/f", 15, 6, "body"⟩, ⟨"body:17", "26", "", 25, 13, "body"⟩, ⟨"body:17", "27", "", 26, 2, "body"⟩, ⟨"body:19", "23", "", 22, 14, "body"⟩, ⟨"body:19", "19", "1/c", 18, 3, "body"⟩, ⟨"body:21", "23", "", 22, 14, "body"⟩, ⟨"body:23", "16", "", 15, 22, "body"⟩, ⟨"body:23", "19", "", 18, 12, "body"⟩, ⟨"body:23", "21", "", 20, 13, "body"⟩, ⟨"body:25", "25", "1/a", 24, 1, "body"⟩, ⟨"body:25", "25", "1/k", 24, 11, "body"⟩, ⟨"body:26", "6", "1", 5, 0, "body"⟩, ⟨"body:27", "27", "2", 26, 1, "body"⟩, ⟨"body:38", "25", "", 24, 18, "body"⟩, ⟨"body:38", "26", "", 25, 13, "body"⟩]
def instr_809_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:20", "ACT-II-1882", 23)]
def instr_809_defRefs : List (String × String × Nat) :=
  []
def instr_809 : Instr :=
  { code := "ACT-VII-2012",
    title := "Shifa Tameer-e-Millat University Act, 2012",
    year := 2012,
    sections := instr_809_sections,
    defs := instr_809_defs,
    internalRefs := instr_809_internalRefs,
    externalRefs := instr_809_externalRefs,
    defRefs := instr_809_defRefs }
theorem instr_809_missing_sec : internalMissingSectionFaults instr_809 = [] := by decide +kernel
theorem instr_809_omitted_sec : internalOmittedSectionFaults instr_809 = [] := by decide +kernel
theorem instr_809_missing_sub : internalMissingSubFaults instr_809 = [] := by decide +kernel
theorem instr_809_omitted_sub : internalOmittedSubFaults instr_809 = [] := by decide +kernel
theorem instr_809_external : externalFaults statuteIndex statuteIndexTree instr_809 = [] := by decide +kernel
theorem instr_809_defrefs : defRefFaults instr_809 = [] := by decide +kernel
theorem instr_809_dup_secs : duplicateSectionKeys instr_809 = [] := by decide +kernel
def instr_809_dup_subs_expected_0 : List (String × String) := [("body:16", "1"), ("body:16", "1")]
theorem instr_809_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_809_sections_0, [], [], [], []⟩ = instr_809_dup_subs_expected_0 := by decide +kernel
def instr_809_dup_subs_expected_1 : List (String × String) := []
theorem instr_809_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_809_sections_1, [], [], [], []⟩ = instr_809_dup_subs_expected_1 := by decide +kernel
theorem instr_809_dup_subs : duplicateSubPaths instr_809 = instr_809_dup_subs_expected_0 ++ (instr_809_dup_subs_expected_1) := ((splitDupSub instr_809_sections_0 (instr_809_sections_1)).trans (appEq instr_809_dup_subs_0 instr_809_dup_subs_1))
theorem instr_809_body_gaps : bodySectionGaps instr_809 = [] := by decide +kernel

-- ACT-XXI-1973: Short Titles Act, 1973
def instr_810_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .omitted, []⟩,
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
   ⟨"sch1", "30", .inForce, []⟩]
def instr_810_defs : List String :=
  []
def instr_810_internalRefs : List InternalRef :=
  []
def instr_810_externalRefs : List (String × String × Nat) :=
  [("sch1:1", "Rawalpindi (Requisition of Property) Regulation, 1959", 962), ("sch1:2", "Pakistan Capital Regulation, 1960", 962), ("sch1:4", "West Pakistan Border Area Regulation, 1959", 962), ("sch1:5", "Income Tax (Correction of Returns and False Returns a n d F a l s e Declaration) Regulation, 1969", 962), ("sch1:6", "Property Regulation, 1969", 962), ("sch1:7", "Removal from Service (Special Provisions) Regulation, 1969", 962), ("sch1:11", "(High Denominations) Regulation, 1971", 962), ("sch1:12", "(Improvement of Management) Regulation, 1971", 962), ("sch1:14", "Peshawar Areas (Settlement of Disputes) District and the Tribal Areas of Regulation, 1971", 962), ("sch1:15", "Convention Muslim League League (Convention) and Awami and Awami League (Scrutiny of League. Funds) Regulation, 1971", 962), ("sch1:16", "Foreign Exchange Repatriation Regulation, 1972", 962), ("sch1:17", "Foreign Assets (Declaration) Regulation, 1972", 962), ("sch1:18", "Removal from Service (Special 114 The Removal from Civil Service Provisions) Regulation, 1972", 962), ("sch1:18", "(Special Provisions) Regulation, 1972", 962), ("sch1:19", "Land Reforms Regulation, 1972", 962), ("sch1:20", "Removal from Service (Review Petition) Regulation, 1972", 962), ("sch1:22", "Colleges (Taking Over) Regulation, 1972", 962), ("sch1:23", "Enemy Property (Revocation of Property Regulation, 1972. Sales) Regulation, 1972", 962), ("sch1:23", "Property Regulation, 1972", 962), ("sch1:27", "Reforms Order, 1972", 962), ("sch1:28", "National Press Trust the National Press Trust of (Suspension of Board of Trustees Pakistan. and Directors) Regulation, 1972", 962), ("sch1:29", "West Pakistan Co-operative Societies and Co-operative Banks (Repayment of Loans) Ordinance, 1966", 962), ("sch1:30", "ACT-VII-1925", 220)]
def instr_810_defRefs : List (String × String × Nat) :=
  []
def instr_810 : Instr :=
  { code := "ACT-XXI-1973",
    title := "Short Titles Act, 1973",
    year := 1973,
    sections := instr_810_sections,
    defs := instr_810_defs,
    internalRefs := instr_810_internalRefs,
    externalRefs := instr_810_externalRefs,
    defRefs := instr_810_defRefs }
theorem instr_810_missing_sec : internalMissingSectionFaults instr_810 = [] := by decide +kernel
theorem instr_810_omitted_sec : internalOmittedSectionFaults instr_810 = [] := by decide +kernel
theorem instr_810_missing_sub : internalMissingSubFaults instr_810 = [] := by decide +kernel
theorem instr_810_omitted_sub : internalOmittedSubFaults instr_810 = [] := by decide +kernel
theorem instr_810_external : externalFaults statuteIndex statuteIndexTree instr_810 = [("sch1:1", "Rawalpindi (Requisition of Property) Regulation, 1959"), ("sch1:2", "Pakistan Capital Regulation, 1960"), ("sch1:4", "West Pakistan Border Area Regulation, 1959"), ("sch1:5", "Income Tax (Correction of Returns and False Returns a n d F a l s e Declaration) Regulation, 1969"), ("sch1:6", "Property Regulation, 1969"), ("sch1:7", "Removal from Service (Special Provisions) Regulation, 1969"), ("sch1:11", "(High Denominations) Regulation, 1971"), ("sch1:12", "(Improvement of Management) Regulation, 1971"), ("sch1:14", "Peshawar Areas (Settlement of Disputes) District and the Tribal Areas of Regulation, 1971"), ("sch1:15", "Convention Muslim League League (Convention) and Awami and Awami League (Scrutiny of League. Funds) Regulation, 1971"), ("sch1:16", "Foreign Exchange Repatriation Regulation, 1972"), ("sch1:17", "Foreign Assets (Declaration) Regulation, 1972"), ("sch1:18", "Removal from Service (Special 114 The Removal from Civil Service Provisions) Regulation, 1972"), ("sch1:18", "(Special Provisions) Regulation, 1972"), ("sch1:19", "Land Reforms Regulation, 1972"), ("sch1:20", "Removal from Service (Review Petition) Regulation, 1972"), ("sch1:22", "Colleges (Taking Over) Regulation, 1972"), ("sch1:23", "Enemy Property (Revocation of Property Regulation, 1972. Sales) Regulation, 1972"), ("sch1:23", "Property Regulation, 1972"), ("sch1:27", "Reforms Order, 1972"), ("sch1:28", "National Press Trust the National Press Trust of (Suspension of Board of Trustees Pakistan. and Directors) Regulation, 1972"), ("sch1:29", "West Pakistan Co-operative Societies and Co-operative Banks (Repayment of Loans) Ordinance, 1966")] := by decide +kernel
theorem instr_810_defrefs : defRefFaults instr_810 = [] := by decide +kernel
theorem instr_810_dup_secs : duplicateSectionKeys instr_810 = [] := by decide +kernel
theorem instr_810_dup_subs : duplicateSubPaths instr_810 = [] := by decide +kernel
theorem instr_810_body_gaps : bodySectionGaps instr_810 = [] := by decide +kernel

-- ACT-XXIV-1925: Sikh Gurdwaras (Supplementary) Act, 1925
def instr_811_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .repealed, []⟩]
def instr_811_defs : List String :=
  []
def instr_811_internalRefs : List InternalRef :=
  []
def instr_811_externalRefs : List (String × String × Nat) :=
  [("body:1", "Sikh Gurdwaras Act, 1925", 962), ("body:2", "Sikh Gurdwaras Act, 1925", 962)]
def instr_811_defRefs : List (String × String × Nat) :=
  []
def instr_811 : Instr :=
  { code := "ACT-XXIV-1925",
    title := "Sikh Gurdwaras (Supplementary) Act, 1925",
    year := 1925,
    sections := instr_811_sections,
    defs := instr_811_defs,
    internalRefs := instr_811_internalRefs,
    externalRefs := instr_811_externalRefs,
    defRefs := instr_811_defRefs }
theorem instr_811_missing_sec : internalMissingSectionFaults instr_811 = [] := by decide +kernel
theorem instr_811_omitted_sec : internalOmittedSectionFaults instr_811 = [] := by decide +kernel
theorem instr_811_missing_sub : internalMissingSubFaults instr_811 = [] := by decide +kernel
theorem instr_811_omitted_sub : internalOmittedSubFaults instr_811 = [] := by decide +kernel
theorem instr_811_external : externalFaults statuteIndex statuteIndexTree instr_811 = [("body:1", "Sikh Gurdwaras Act, 1925"), ("body:2", "Sikh Gurdwaras Act, 1925")] := by decide +kernel
theorem instr_811_defrefs : defRefFaults instr_811 = [] := by decide +kernel
theorem instr_811_dup_secs : duplicateSectionKeys instr_811 = [] := by decide +kernel
theorem instr_811_dup_subs : duplicateSubPaths instr_811 = [] := by decide +kernel
theorem instr_811_body_gaps : bodySectionGaps instr_811 = [] := by decide +kernel

-- ACT-VII-1925: Sind Co-operative Societies Act, 1925
def instr_812_sections_0 : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:beneficial owner", .inForce⟩, ⟨"1/aa", .inForce⟩, ⟨"def:by-laws", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"1/ba", .inForce⟩, ⟨"def:competent authority", .inForce⟩, ⟨"1/bb", .inForce⟩, ⟨"def:Financing Bank", .inForce⟩, ⟨"1/bbb", .inForce⟩, ⟨"def:loan", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Officer", .inForce⟩, ⟨"1/da", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:Society", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:Resource society", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:Producers' society", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:Consumers' society", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:Housing society", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:General society", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "4A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "17A", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "20A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20B", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "21A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩]⟩,
   ⟨"body", "22A", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "33A", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "34A", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "44A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "44B", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "49A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "50A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"prov", .inForce⟩]⟩]
def instr_812_sections_1 : List Section :=
  [⟨"body", "54A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "59A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "59B", .inForce, [⟨"a", .inForce⟩, ⟨"def:Collector", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:defaulter", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "59C", .inForce, []⟩,
   ⟨"body", "59D", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "59E", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "59F", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "59G", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "59H", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "59I", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "59J", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "59K", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "59L", .inForce, []⟩,
   ⟨"body", "59M", .inForce, []⟩,
   ⟨"body", "59N", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "59O", .inForce, []⟩,
   ⟨"body", "59P", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "59Q", .inForce, []⟩,
   ⟨"body", "59R", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "59S", .inForce, []⟩,
   ⟨"body", "59T", .inForce, []⟩,
   ⟨"body", "59U", .inForce, []⟩,
   ⟨"body", "60", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "61A", .inForce, []⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "64A", .inForce, []⟩,
   ⟨"body", "64AA", .inForce, []⟩,
   ⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "65A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "65B", .inForce, []⟩,
   ⟨"body", "66", .inForce, []⟩,
   ⟨"body", "67", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, []⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/ga", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/m/i", .inForce⟩, ⟨"2/m/ii", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/y", .inForce⟩, ⟨"2/z", .inForce⟩, ⟨"2/aa", .inForce⟩, ⟨"2/bb", .inForce⟩, ⟨"2/cc", .inForce⟩, ⟨"2/ccb", .inForce⟩, ⟨"2/ccc", .inForce⟩, ⟨"2/dd", .inForce⟩, ⟨"2/ee", .inForce⟩, ⟨"2/ff", .inForce⟩, ⟨"2/gg", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .omitted⟩]⟩,
   ⟨"body", "72", .omitted, []⟩,
   ⟨"body", "72A", .inForce, []⟩,
   ⟨"body", "72B", .repealed, []⟩,
   ⟨"body", "73", .repealed, []⟩]
def instr_812_sections : List Section :=
  instr_812_sections_0 ++ (instr_812_sections_1)
def instr_812_defs : List String :=
  ["beneficial owner", "by-laws", "Committee", "competent authority", "Financing Bank", "loan", "Member", "Officer", "prescribed", "Society", "Registrar", "Rules", "Resource society", "Producers' society", "Consumers' society", "Housing society", "General society", "Collector", "defaulter"]
def instr_812_internalRefs : List InternalRef :=
  [⟨"body:9", "7", "1", 7, 0, "body"⟩, ⟨"body:15", "15", "1", 15, 0, "body"⟩, ⟨"body:17A", "17A", "1/i", 18, 1, "body"⟩, ⟨"body:17A", "17A", "1/i", 18, 1, "body"⟩, ⟨"body:17A", "17A", "1/ii", 18, 2, "body"⟩, ⟨"body:17A", "17A", "1/i", 18, 1, "body"⟩, ⟨"body:17A", "17A", "1/ii", 18, 2, "body"⟩, ⟨"body:17A", "17A", "1/i", 18, 1, "body"⟩, ⟨"body:17A", "17A", "1/ii", 18, 2, "body"⟩, ⟨"body:17A", "17A", "1/i", 18, 1, "body"⟩, ⟨"body:17A", "17A", "1/ii", 18, 2, "body"⟩, ⟨"body:17A", "17A", "1/i", 18, 1, "body"⟩, ⟨"body:17A", "17A", "1/ii", 18, 2, "body"⟩, ⟨"body:17A", "17A", "1/iii", 18, 3, "body"⟩, ⟨"body:17A", "17A", "2", 18, 9, "body"⟩, ⟨"body:17A", "17A", "1", 18, 0, "body"⟩, ⟨"body:21A", "21A", "1", 26, 0, "body"⟩, ⟨"body:22", "22", "1", 27, 0, "body"⟩, ⟨"body:22A", "22", "", 27, 6, "body"⟩, ⟨"body:22A", "50A", "", 62, 2, "body"⟩, ⟨"body:22A", "22", "", 27, 6, "body"⟩, ⟨"body:22A", "50A", "", 62, 2, "body"⟩, ⟨"body:26", "25", "", 31, 0, "body"⟩, ⟨"body:26", "41", "", 49, 0, "body"⟩, ⟨"body:27", "25", "", 31, 0, "body"⟩, ⟨"body:31", "31", "1", 37, 0, "body"⟩, ⟨"body:34", "34", "1", 41, 0, "body"⟩, ⟨"body:36", "34", "", 41, 4, "body"⟩, ⟨"body:36", "35", "", 43, 0, "body"⟩, ⟨"body:39", "37", "", 45, 5, "body"⟩, ⟨"body:40", "38", "", 46, 0, "body"⟩, ⟨"body:41", "37", "", 45, 5, "body"⟩, ⟨"body:42", "39", "2", 47, 1, "body"⟩, ⟨"body:43", "43", "1", 51, 0, "body"⟩, ⟨"body:44B", "43", "", 51, 6, "body"⟩, ⟨"body:44B", "44", "", 52, 5, "body"⟩, ⟨"body:44B", "44A", "", 53, 2, "body"⟩, ⟨"body:44B", "50A", "", 62, 2, "body"⟩, ⟨"body:44B", "43", "", 51, 6, "body"⟩, ⟨"body:44B", "44", "", 52, 5, "body"⟩, ⟨"body:44B", "44A", "", 53, 2, "body"⟩, ⟨"body:44B", "50A", "", 62, 2, "body"⟩, ⟨"body:45", "43", "", 51, 6, "body"⟩, ⟨"body:45", "44", "", 52, 5, "body"⟩, ⟨"body:46", "45", "", 55, 4, "body"⟩, ⟨"body:47", "43", "", 51, 6, "body"⟩, ⟨"body:47", "44", "", 52, 5, "body"⟩, ⟨"body:47", "44A", "", 53, 2, "body"⟩, ⟨"body:49", "47", "", 57, 0, "body"⟩, ⟨"body:49", "47", "", 57, 0, "body"⟩, ⟨"body:50", "47", "", 57, 0, "body"⟩, ⟨"body:50", "59", "", 72, 10, "body"⟩, ⟨"body:50A", "34", "4", 41, 3, "body"⟩, ⟨"body:53", "52", "", 64, 3, "body"⟩, ⟨"body:54A", "54", "", 66, 6, "body"⟩, ⟨"body:54A", "59", "", 72, 10, "body"⟩, ⟨"body:54A", "54A", "1/a", 67, 1, "body"⟩, ⟨"body:54A", "54A", "1/c", 67, 5, "body"⟩, ⟨"body:55", "54", "", 66, 6, "body"⟩, ⟨"body:55", "50", "g", 61, 6, "body"⟩, ⟨"body:56", "54", "", 66, 6, "body"⟩, ⟨"body:56", "54A", "3", 67, 13, "body"⟩, ⟨"body:56", "55", "", 68, 2, "body"⟩, ⟨"body:57", "54", "", 66, 6, "body"⟩, ⟨"body:57", "54A", "", 67, 14, "body"⟩, ⟨"body:57", "56", "", 69, 0, "body"⟩, ⟨"body:57", "64", "", 99, 0, "body"⟩, ⟨"body:57", "64A", "", 100, 0, "body"⟩, ⟨"body:58", "43", "", 51, 6, "body"⟩, ⟨"body:58", "44", "", 52, 5, "body"⟩, ⟨"body:59", "50", "", 61, 13, "body"⟩, ⟨"body:59", "50A", "", 62, 2, "body"⟩, ⟨"body:59", "50", "g", 61, 6, "body"⟩, ⟨"body:59", "54", "", 66, 6, "body"⟩, ⟨"body:59", "54A", "3", 67, 13, "body"⟩, ⟨"body:59", "56", "", 69, 0, "body"⟩, ⟨"body:59", "50", "", 61, 13, "body"⟩, ⟨"body:59", "50A", "", 62, 2, "body"⟩, ⟨"body:59", "54", "", 66, 6, "body"⟩, ⟨"body:59", "54A", "3", 67, 13, "body"⟩, ⟨"body:59", "64A", "", 100, 0, "body"⟩, ⟨"body:59", "44B", "", 54, 0, "body"⟩, ⟨"body:59", "45", "", 55, 4, "body"⟩, ⟨"body:59", "22A", "", 28, 0, "body"⟩, ⟨"body:59", "50A", "", 62, 2, "body"⟩, ⟨"body:59", "61", "", 95, 0, "body"⟩, ⟨"body:59", "62", "", 97, 3, "body"⟩, ⟨"body:59", "65", "", 102, 3, "body"⟩, ⟨"body:59A", "59", "", 72, 10, "body"⟩, ⟨"body:59A", "59", "", 72, 10, "body"⟩, ⟨"body:59A", "59A", "1/a", 73, 3, "body"⟩, ⟨"body:59A", "59A", "1/b", 73, 3, "body"⟩, ⟨"body:59B", "59C", "", 75, 0, "body"⟩, ⟨"body:59C", "34", "1", 41, 0, "body"⟩, ⟨"body:59E", "59C", "", 75, 0, "body"⟩, ⟨"body:59E", "59E", "3", 77, 3, "body"⟩, ⟨"body:59E", "59E", "4", 77, 4, "body"⟩, ⟨"body:59E", "59E", "4", 77, 4, "body"⟩, ⟨"body:59F", "59F", "1", 78, 0, "body"⟩, ⟨"body:59R", "59R", "1", 90, 0, "body"⟩, ⟨"body:59S", "59P", "", 88, 2, "body"⟩, ⟨"body:59T", "59C", "", 75, 0, "body"⟩, ⟨"body:61A", "60", "e", 94, 4, "body"⟩, ⟨"body:61A", "60", "e", 94, 4, "body"⟩, ⟨"body:64", "10", "", 10, 0, "body"⟩, ⟨"body:64", "16", "", 16, 3, "body"⟩, ⟨"body:64", "45", "", 55, 4, "body"⟩, ⟨"body:64", "47", "", 57, 0, "body"⟩, ⟨"body:64", "50", "", 61, 13, "body"⟩, ⟨"body:64", "50A", "", 62, 2, "body"⟩, ⟨"body:64", "54A", "3", 67, 13, "body"⟩, ⟨"body:64AA", "64", "", 99, 0, "body"⟩, ⟨"body:64AA", "64A", "", 100, 0, "body"⟩, ⟨"body:65", "28", "", 34, 0, "body"⟩, ⟨"body:65", "65", "1", 102, 0, "body"⟩, ⟨"body:70", "70", "1/a", 109, 1, "body"⟩, ⟨"body:70", "70", "1/a", 109, 1, "body"⟩, ⟨"body:70", "70", "1", 109, 0, "body"⟩, ⟨"body:71", "6", "", 6, 3, "body"⟩, ⟨"body:71", "47", "", 57, 0, "body"⟩, ⟨"body:71", "47", "", 57, 0, "body"⟩, ⟨"body:71", "55", "", 68, 2, "body"⟩, ⟨"body:71", "59E", "", 77, 7, "body"⟩, ⟨"body:71", "59F", "1", 78, 0, "body"⟩, ⟨"body:71", "59F", "2", 78, 1, "body"⟩, ⟨"body:71", "59A", "", 73, 3, "body"⟩, ⟨"body:71", "71", "2/x", 110, 28, "body"⟩]
def instr_812_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-VII-2010", 231), ("body:3", "Banking Tribunals Ordinance, 1984", 962), ("body:4A", "ACT-V-1898", 164), ("body:7", "Sind Co-operative Societies ( ***Amendment) Act, 1943", 962), ("body:17A", "Sind Land Revenue Act, 1967", 962), ("body:21A", "Cooperative Societies (Amendment) Act, 2020", 962), ("body:26", "ACT-V-1920", 169), ("body:32", "ACT-XVI-1908", 433), ("body:37", "ACT-II-1882", 23), ("body:42", "ACT-VI-1890", 193), ("body:50", "Sind Land Revenue Act, 1967", 962), ("body:52", "ACT-VI-1890", 193), ("body:58", "ACT-V-1908", 165), ("body:59", "Sind Land Revenue Act, 1967", 962), ("body:59", "ACT-IX-1908", 106), ("body:59B", "Sind Land Revenue Act, 1967", 962), ("body:59D", "ACT-V-1908", 165), ("body:59E", "ACT-XLV-1860", 399), ("body:59U", "VIII of the Sind Land Revenue Act, 1967", 962), ("body:63", "ACT-V-1898", 164), ("body:65A", "Sind Co-operative Societies ( * Second Amendment) Act, 1940", 962), ("body:65B", "ACT-XLV-1860", 399), ("body:70", "Co-operative Societies (Amendment) Ordinance, 1966", 962), ("body:72A", "ACT-II-1912", 28), ("body:72A", "ACT-II-1912", 28)]
def instr_812_defRefs : List (String × String × Nat) :=
  []
def instr_812 : Instr :=
  { code := "ACT-VII-1925",
    title := "Sind Co-operative Societies Act, 1925",
    year := 1925,
    sections := instr_812_sections,
    defs := instr_812_defs,
    internalRefs := instr_812_internalRefs,
    externalRefs := instr_812_externalRefs,
    defRefs := instr_812_defRefs }
theorem instr_812_missing_sec : internalMissingSectionFaults instr_812 = [] := by decide +kernel
theorem instr_812_omitted_sec : internalOmittedSectionFaults instr_812 = [] := by decide +kernel
theorem instr_812_missing_sub : internalMissingSubFaults instr_812 = [("body:59A", "59A", "1/a"), ("body:59A", "59A", "1/b")] := by decide +kernel
theorem instr_812_omitted_sub : internalOmittedSubFaults instr_812 = [] := by decide +kernel
theorem instr_812_external : externalFaults statuteIndex statuteIndexTree instr_812 = [("body:3", "Banking Tribunals Ordinance, 1984"), ("body:7", "Sind Co-operative Societies ( ***Amendment) Act, 1943"), ("body:17A", "Sind Land Revenue Act, 1967"), ("body:21A", "Cooperative Societies (Amendment) Act, 2020"), ("body:50", "Sind Land Revenue Act, 1967"), ("body:59", "Sind Land Revenue Act, 1967"), ("body:59B", "Sind Land Revenue Act, 1967"), ("body:59U", "VIII of the Sind Land Revenue Act, 1967"), ("body:65A", "Sind Co-operative Societies ( * Second Amendment) Act, 1940"), ("body:70", "Co-operative Societies (Amendment) Ordinance, 1966")] := by decide +kernel
theorem instr_812_defrefs : defRefFaults instr_812 = [] := by decide +kernel
theorem instr_812_dup_secs : duplicateSectionKeys instr_812 = [] := by decide +kernel
def instr_812_dup_subs_expected_0 : List (String × String) := []
theorem instr_812_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_812_sections_0, [], [], [], []⟩ = instr_812_dup_subs_expected_0 := by decide +kernel
def instr_812_dup_subs_expected_1 : List (String × String) := [("body:54A", "1/a"), ("body:54A", "1/b"), ("body:54A", "1/b/i"), ("body:54A", "1/b/ii")]
theorem instr_812_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_812_sections_1, [], [], [], []⟩ = instr_812_dup_subs_expected_1 := by decide +kernel
theorem instr_812_dup_subs : duplicateSubPaths instr_812 = instr_812_dup_subs_expected_0 ++ (instr_812_dup_subs_expected_1) := ((splitDupSub instr_812_sections_0 (instr_812_sections_1)).trans (appEq instr_812_dup_subs_0 instr_812_dup_subs_1))
theorem instr_812_body_gaps : bodySectionGaps instr_812 = [] := by decide +kernel

-- ORD-X-1949: Sind Textile Board Ordinance, 1949
def instr_813_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:cloth", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:scheduled bank", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:wholesale dealer", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_813_defs : List String :=
  ["cloth", "Director", "Government", "prescribed", "regulations", "scheduled bank", "wholesale dealer"]
def instr_813_internalRefs : List InternalRef :=
  [⟨"body:2", "13", "", 12, 6, "body"⟩, ⟨"body:14", "14", "2/b", 13, 3, "body"⟩, ⟨"body:15", "12", "", 11, 3, "body"⟩, ⟨"body:18", "4", "", 3, 0, "body"⟩]
def instr_813_externalRefs : List (String × String × Nat) :=
  [("body:2", "State Bank of Pakistan Order, 1948", 962), ("body:15", "Companies Act, 1913", 962), ("body:16", "Companies Act, 1913", 962)]
def instr_813_defRefs : List (String × String × Nat) :=
  []
def instr_813 : Instr :=
  { code := "ORD-X-1949",
    title := "Sind Textile Board Ordinance, 1949",
    year := 1949,
    sections := instr_813_sections,
    defs := instr_813_defs,
    internalRefs := instr_813_internalRefs,
    externalRefs := instr_813_externalRefs,
    defRefs := instr_813_defRefs }
theorem instr_813_missing_sec : internalMissingSectionFaults instr_813 = [] := by decide +kernel
theorem instr_813_omitted_sec : internalOmittedSectionFaults instr_813 = [] := by decide +kernel
theorem instr_813_missing_sub : internalMissingSubFaults instr_813 = [] := by decide +kernel
theorem instr_813_omitted_sub : internalOmittedSubFaults instr_813 = [] := by decide +kernel
theorem instr_813_external : externalFaults statuteIndex statuteIndexTree instr_813 = [("body:2", "State Bank of Pakistan Order, 1948"), ("body:15", "Companies Act, 1913"), ("body:16", "Companies Act, 1913")] := by decide +kernel
theorem instr_813_defrefs : defRefFaults instr_813 = [] := by decide +kernel
theorem instr_813_dup_secs : duplicateSectionKeys instr_813 = [] := by decide +kernel
theorem instr_813_dup_subs : duplicateSubPaths instr_813 = [] := by decide +kernel
theorem instr_813_body_gaps : bodySectionGaps instr_813 = [] := by decide +kernel

-- ACT-XX-1896: Sindh Incumbered Estates Act, 1896
def instr_814_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:Jagir land", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:jagirdar", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:zamindar", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:Commissioner", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩]
def instr_814_defs : List String :=
  ["Jagir land", "jagirdar", "zamindar", "Commissioner"]
def instr_814_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 2, "body"⟩, ⟨"body:5", "4", "", 3, 2, "body"⟩, ⟨"body:5", "7", "2/c", 6, 4, "body"⟩, ⟨"body:5", "7", "2/c", 6, 4, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "4", "", 3, 2, "body"⟩, ⟨"body:8", "7", "2/c", 6, 4, "body"⟩, ⟨"body:9", "8", "", 7, 2, "body"⟩, ⟨"body:9", "7", "2/c", 6, 4, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "2", 8, 1, "body"⟩, ⟨"body:11", "10", "", 9, 1, "body"⟩, ⟨"body:11", "8", "", 7, 2, "body"⟩, ⟨"body:14", "19", "2/d", 18, 5, "body"⟩, ⟨"body:14", "12", "", 11, 0, "body"⟩, ⟨"body:15", "12", "", 11, 0, "body"⟩, ⟨"body:15", "14", "", 13, 1, "body"⟩, ⟨"body:17", "11", "", 10, 2, "body"⟩, ⟨"body:19", "18", "", 17, 2, "body"⟩, ⟨"body:19", "10", "", 9, 1, "body"⟩, ⟨"body:19", "11", "2", 10, 1, "body"⟩, ⟨"body:19", "9", "", 8, 9, "body"⟩, ⟨"body:19", "14", "", 13, 1, "body"⟩, ⟨"body:20", "9", "", 8, 9, "body"⟩, ⟨"body:22", "8", "", 7, 2, "body"⟩, ⟨"body:22", "22", "1", 21, 0, "body"⟩, ⟨"body:22", "22", "2", 21, 1, "body"⟩, ⟨"body:23", "33", "", 32, 7, "body"⟩, ⟨"body:25", "23", "", 22, 0, "body"⟩, ⟨"body:25", "24", "", 23, 3, "body"⟩, ⟨"body:27", "24", "c", 23, 2, "body"⟩, ⟨"body:27", "24", "", 23, 3, "body"⟩, ⟨"body:27", "10", "", 9, 1, "body"⟩, ⟨"body:27", "23", "", 22, 0, "body"⟩, ⟨"body:27", "24", "", 23, 3, "body"⟩, ⟨"body:28", "9", "3/b", 8, 5, "body"⟩, ⟨"body:28", "9", "3/c", 8, 6, "body"⟩, ⟨"body:29", "27", "2", 26, 1, "body"⟩, ⟨"body:31", "14", "", 13, 1, "body"⟩, ⟨"body:31", "15", "", 14, 0, "body"⟩, ⟨"body:31", "16", "", 15, 0, "body"⟩, ⟨"body:31", "22", "", 21, 4, "body"⟩, ⟨"body:31", "37", "", 36, 0, "body"⟩]
def instr_814_externalRefs : List (String × String × Nat) :=
  [("body:6", "ACT-XLV-1860", 399), ("body:29", "ACT-XIX-1883", 357), ("body:29", "ACT-XII-1884", 302), ("body:35", "ACT-XLV-1860", 399), ("body:36", "ACT-XLV-1860", 399), ("body:37", "ACT-V-1908", 165)]
def instr_814_defRefs : List (String × String × Nat) :=
  []
def instr_814 : Instr :=
  { code := "ACT-XX-1896",
    title := "Sindh Incumbered Estates Act, 1896",
    year := 1896,
    sections := instr_814_sections,
    defs := instr_814_defs,
    internalRefs := instr_814_internalRefs,
    externalRefs := instr_814_externalRefs,
    defRefs := instr_814_defRefs }
theorem instr_814_missing_sec : internalMissingSectionFaults instr_814 = [] := by decide +kernel
theorem instr_814_omitted_sec : internalOmittedSectionFaults instr_814 = [] := by decide +kernel
theorem instr_814_missing_sub : internalMissingSubFaults instr_814 = [] := by decide +kernel
theorem instr_814_omitted_sub : internalOmittedSubFaults instr_814 = [] := by decide +kernel
theorem instr_814_external : externalFaults statuteIndex statuteIndexTree instr_814 = [] := by decide +kernel
theorem instr_814_defrefs : defRefFaults instr_814 = [] := by decide +kernel
theorem instr_814_dup_secs : duplicateSectionKeys instr_814 = [] := by decide +kernel
theorem instr_814_dup_subs : duplicateSubPaths instr_814 = [] := by decide +kernel
theorem instr_814_body_gaps : bodySectionGaps instr_814 = [] := by decide +kernel

-- ACT-X-1876: Sindh Revenue Jurisdiction Act, 1876
def instr_815_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, [⟨"def:land", .inForce⟩, ⟨"def:land-revenue", .inForce⟩, ⟨"def:Revenue-officer", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"a", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/k", .inForce⟩, ⟨"3/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .repealed, []⟩,
   ⟨"body", "9", .repealed, []⟩,
   ⟨"body", "10", .repealed, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .repealed, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .repealed, []⟩]
def instr_815_defs : List String :=
  ["land", "land-revenue", "Revenue-officer"]
def instr_815_internalRefs : List InternalRef :=
  [⟨"body:5", "4", "", 3, 19, "body"⟩, ⟨"body:5", "4", "3/g", 3, 9, "body"⟩, ⟨"body:14", "12", "", 11, 0, "body"⟩, ⟨"body:14", "13", "", 12, 0, "body"⟩]
def instr_815_externalRefs : List (String × String × Nat) :=
  []
def instr_815_defRefs : List (String × String × Nat) :=
  []
def instr_815 : Instr :=
  { code := "ACT-X-1876",
    title := "Sindh Revenue Jurisdiction Act, 1876",
    year := 1876,
    sections := instr_815_sections,
    defs := instr_815_defs,
    internalRefs := instr_815_internalRefs,
    externalRefs := instr_815_externalRefs,
    defRefs := instr_815_defRefs }
theorem instr_815_missing_sec : internalMissingSectionFaults instr_815 = [] := by decide +kernel
theorem instr_815_omitted_sec : internalOmittedSectionFaults instr_815 = [] := by decide +kernel
theorem instr_815_missing_sub : internalMissingSubFaults instr_815 = [] := by decide +kernel
theorem instr_815_omitted_sub : internalOmittedSubFaults instr_815 = [] := by decide +kernel
theorem instr_815_external : externalFaults statuteIndex statuteIndexTree instr_815 = [] := by decide +kernel
theorem instr_815_defrefs : defRefFaults instr_815 = [] := by decide +kernel
theorem instr_815_dup_secs : duplicateSectionKeys instr_815 = [] := by decide +kernel
theorem instr_815_dup_subs : duplicateSubPaths instr_815 = [("body:4", "a"), ("body:4", "2"), ("body:4", "3")] := by decide +kernel
theorem instr_815_body_gaps : bodySectionGaps instr_815 = [] := by decide +kernel

-- ACT-XXXII-2018: Sir Syed-CASE (Center for Advanced Studies in Engineering) lnstitute of Technology Islamabad Act 2018
def instr_816_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Board of Governors", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Board of Trustees", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Head", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:Patron", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:Teachers", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:Teaching Department", .inForce⟩, ⟨"1/r", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/prov", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/prov", .inForce⟩, ⟨"12", .inForce⟩, ⟨"12/prov", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/l/i", .inForce⟩, ⟨"1/l/ii", .inForce⟩, ⟨"1/l/iii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩]
def instr_816_sections_1 : List Section :=
  [⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"sch1", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"sch1", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def instr_816_sections : List Section :=
  instr_816_sections_0 ++ (instr_816_sections_1)
def instr_816_defs : List String :=
  ["Academic Council", "Authority", "Board of Governors", "Board of Trustees", "Chancellor", "Commission", "Dean", "Faculty", "Government", "Head", "Institute", "Patron", "Prescribed", "Rules", "Registrar", "Teachers", "Teaching Department"]
def instr_816_internalRefs : List InternalRef :=
  [⟨"body:2", "20", "", 19, 10, "body"⟩, ⟨"body:2", "17", "", 16, 16, "body"⟩, ⟨"body:2", "15", "", 14, 11, "body"⟩, ⟨"body:2", "9", "", 8, 20, "body"⟩, ⟨"body:17", "17", "1/g", 16, 7, "body"⟩, ⟨"body:17", "17", "1/e", 16, 5, "body"⟩, ⟨"body:17", "17", "1/f", 16, 6, "body"⟩, ⟨"body:24", "24", "2", 23, 13, "body"⟩, ⟨"sch1:8", "17", "", 16, 16, "body"⟩, ⟨"sch1:8", "20", "", 19, 10, "body"⟩]
def instr_816_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717)]
def instr_816_defRefs : List (String × String × Nat) :=
  []
def instr_816 : Instr :=
  { code := "ACT-XXXII-2018",
    title := "Sir Syed-CASE (Center for Advanced Studies in Engineering) lnstitute of Technology Islamabad Act 2018",
    year := 2018,
    sections := instr_816_sections,
    defs := instr_816_defs,
    internalRefs := instr_816_internalRefs,
    externalRefs := instr_816_externalRefs,
    defRefs := instr_816_defRefs }
theorem instr_816_missing_sec : internalMissingSectionFaults instr_816 = [] := by decide +kernel
theorem instr_816_omitted_sec : internalOmittedSectionFaults instr_816 = [] := by decide +kernel
theorem instr_816_missing_sub : internalMissingSubFaults instr_816 = [] := by decide +kernel
theorem instr_816_omitted_sub : internalOmittedSubFaults instr_816 = [] := by decide +kernel
theorem instr_816_external : externalFaults statuteIndex statuteIndexTree instr_816 = [] := by decide +kernel
theorem instr_816_defrefs : defRefFaults instr_816 = [] := by decide +kernel
theorem instr_816_dup_secs : duplicateSectionKeys instr_816 = [] := by decide +kernel
def instr_816_dup_subs_expected_0 : List (String × String) := [("body:17", "1/f")]
theorem instr_816_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_816_sections_0, [], [], [], []⟩ = instr_816_dup_subs_expected_0 := by decide +kernel
def instr_816_dup_subs_expected_1 : List (String × String) := []
theorem instr_816_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_816_sections_1, [], [], [], []⟩ = instr_816_dup_subs_expected_1 := by decide +kernel
theorem instr_816_dup_subs : duplicateSubPaths instr_816 = instr_816_dup_subs_expected_0 ++ (instr_816_dup_subs_expected_1) := ((splitDupSub instr_816_sections_0 (instr_816_sections_1)).trans (appEq instr_816_dup_subs_0 instr_816_dup_subs_1))
theorem instr_816_body_gaps : bodySectionGaps instr_816 = [] := by decide +kernel

-- ORD-XXXIX-2002: Small and Medium Exterprises Development Authority Ordinance, 2002
def instr_817_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chief Executive Officer", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:employee", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Executive Secretary", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Person", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:private sector", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:S.M.E.s", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"xxxv", .inForce⟩, ⟨"xxxvi", .inForce⟩, ⟨"xxxvii", .inForce⟩, ⟨"xxxviii", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩]
def instr_817_defs : List String :=
  ["Authority", "Board", "Chairman", "Chief Executive Officer", "Committee", "employee", "Executive Secretary", "Fund", "Member", "Person", "prescribed", "private sector", "regulations", "rules", "S.M.E.s"]
def instr_817_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 5, "body"⟩, ⟨"body:2", "5", "", 4, 0, "body"⟩, ⟨"body:2", "22", "", 21, 7, "body"⟩, ⟨"body:4", "7", "", 6, 38, "body"⟩, ⟨"body:4", "11", "", 10, 3, "body"⟩, ⟨"body:4", "15", "", 14, 0, "body"⟩, ⟨"body:6", "6", "1/b", 5, 2, "body"⟩, ⟨"body:6", "6", "1/c", 5, 3, "body"⟩, ⟨"body:6", "6", "1/d", 5, 4, "body"⟩, ⟨"body:6", "6", "1/e", 5, 5, "body"⟩, ⟨"body:6", "6", "1/b", 5, 2, "body"⟩, ⟨"body:6", "6", "1/c", 5, 3, "body"⟩, ⟨"body:6", "6", "1/d", 5, 4, "body"⟩, ⟨"body:6", "6", "1/e", 5, 5, "body"⟩, ⟨"body:21", "14", "", 13, 11, "body"⟩]
def instr_817_externalRefs : List (String × String × Nat) :=
  [("body:29", "ACT-XVII-1967", 452), ("body:31", "ACT-XLV-1860", 399)]
def instr_817_defRefs : List (String × String × Nat) :=
  []
def instr_817 : Instr :=
  { code := "ORD-XXXIX-2002",
    title := "Small and Medium Exterprises Development Authority Ordinance, 2002",
    year := 2002,
    sections := instr_817_sections,
    defs := instr_817_defs,
    internalRefs := instr_817_internalRefs,
    externalRefs := instr_817_externalRefs,
    defRefs := instr_817_defRefs }
theorem instr_817_missing_sec : internalMissingSectionFaults instr_817 = [] := by decide +kernel
theorem instr_817_omitted_sec : internalOmittedSectionFaults instr_817 = [] := by decide +kernel
theorem instr_817_missing_sub : internalMissingSubFaults instr_817 = [] := by decide +kernel
theorem instr_817_omitted_sub : internalOmittedSubFaults instr_817 = [] := by decide +kernel
theorem instr_817_external : externalFaults statuteIndex statuteIndexTree instr_817 = [] := by decide +kernel
theorem instr_817_defrefs : defRefFaults instr_817 = [] := by decide +kernel
theorem instr_817_dup_secs : duplicateSectionKeys instr_817 = [] := by decide +kernel
theorem instr_817_dup_subs : duplicateSubPaths instr_817 = [] := by decide +kernel
theorem instr_817_body_gaps : bodySectionGaps instr_817 = [] := by decide +kernel

-- ORD-XXVI-2002: Small Claims and Minor Offences Courts Ordinance, 2002
def instr_818_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:amicable settlement", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:award", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:Salis", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩]
def instr_818_defs : List String :=
  ["amicable settlement", "award", "Court", "Government", "prescribed", "rules", "Salis"]
def instr_818_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 3, "body"⟩, ⟨"body:2", "42", "", 41, 7, "body"⟩, ⟨"body:6", "6", "4", 5, 6, "body"⟩, ⟨"body:9", "11", "1", 10, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:26", "14", "1", 13, 0, "body"⟩, ⟨"body:42", "5", "", 4, 4, "body"⟩]
def instr_818_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-X-1940", 265), ("body:2", "ACT-V-1908", 165), ("body:34", "ACT-V-1898", 164), ("body:34", "ACT-V-1898", 164), ("body:37", "ACT-V-1908", 165), ("body:39", "ACT-V-1898", 164), ("body:42", "Provincial Small Cause Courts Act, 1887", 962), ("body:42", "ACT-XLV-1860", 399)]
def instr_818_defRefs : List (String × String × Nat) :=
  []
def instr_818 : Instr :=
  { code := "ORD-XXVI-2002",
    title := "Small Claims and Minor Offences Courts Ordinance, 2002",
    year := 2002,
    sections := instr_818_sections,
    defs := instr_818_defs,
    internalRefs := instr_818_internalRefs,
    externalRefs := instr_818_externalRefs,
    defRefs := instr_818_defRefs }
theorem instr_818_missing_sec : internalMissingSectionFaults instr_818 = [] := by decide +kernel
theorem instr_818_omitted_sec : internalOmittedSectionFaults instr_818 = [] := by decide +kernel
theorem instr_818_missing_sub : internalMissingSubFaults instr_818 = [("body:6", "6", "4")] := by decide +kernel
theorem instr_818_omitted_sub : internalOmittedSubFaults instr_818 = [] := by decide +kernel
theorem instr_818_external : externalFaults statuteIndex statuteIndexTree instr_818 = [("body:42", "Provincial Small Cause Courts Act, 1887")] := by decide +kernel
theorem instr_818_defrefs : defRefFaults instr_818 = [] := by decide +kernel
theorem instr_818_dup_secs : duplicateSectionKeys instr_818 = [] := by decide +kernel
theorem instr_818_dup_subs : duplicateSubPaths instr_818 = [] := by decide +kernel
theorem instr_818_body_gaps : bodySectionGaps instr_818 = [] := by decide +kernel

-- ACT-XXXIV-2022: Smart Institute of Science and Technology Act, 2022
def instr_819_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:College", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Constituent College", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Company", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Officer", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Patron", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:Professor Emeritus", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Representation Committees", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:Search Committees", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"y", .inForce⟩, ⟨"def:Teacher", .inForce⟩, ⟨"z", .inForce⟩, ⟨"def:Institute Teacher", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩, ⟨"ab", .inForce⟩, ⟨"def:Schedule", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/w", .inForce⟩, ⟨"1/x", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"1/b/viii", .inForce⟩, ⟨"1/b/ix", .inForce⟩]⟩]
def instr_819_sections_1 : List Section :=
  [⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/n/i", .inForce⟩, ⟨"2/n/ii", .inForce⟩, ⟨"2/n/iii", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩, ⟨"4/iv", .inForce⟩, ⟨"4/v", .inForce⟩, ⟨"4/vi", .inForce⟩, ⟨"4/vii", .inForce⟩, ⟨"4/viii", .inForce⟩, ⟨"4/ix", .inForce⟩, ⟨"4/x", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"3/vi", .inForce⟩, ⟨"3/vii", .inForce⟩, ⟨"3/viii", .inForce⟩, ⟨"3/viii/a", .inForce⟩, ⟨"3/viii/b", .inForce⟩, ⟨"3/viii/c", .inForce⟩, ⟨"3/viii/d", .inForce⟩, ⟨"3/viii/e", .inForce⟩, ⟨"3/viii/f", .inForce⟩, ⟨"3/viii/g", .inForce⟩, ⟨"3/viii/h", .inForce⟩, ⟨"3/viii/i", .inForce⟩, ⟨"3/ix", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"3/vi", .inForce⟩, ⟨"3/vii", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_819_sections_2 : List Section :=
  [⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, []⟩]
def instr_819_sections : List Section :=
  instr_819_sections_0 ++ (instr_819_sections_1 ++ (instr_819_sections_2))
def instr_819_defs : List String :=
  ["Academic Council", "Authority", "Chancellor", "College", "Commission", "Constituent College", "Company", "Dean", "Department", "Director", "Syndicate", "Faculty", "Government", "Institute", "Officer", "Patron", "Prescribed", "Professor Emeritus", "Principal", "Registrar", "Review Panel", "Representation Committees", "Search Committees", "Rules", "Teacher", "Institute Teacher", "Vice-Chancellor", "Schedule"]
def instr_819_internalRefs : List InternalRef :=
  [⟨"body:2", "18", "", 17, 15, "body"⟩, ⟨"body:2", "25", "", 24, 11, "body"⟩, ⟨"body:19", "25", "", 24, 11, "body"⟩, ⟨"body:19", "19", "1/e", 18, 5, "body"⟩, ⟨"body:19", "19", "1/f", 18, 6, "body"⟩, ⟨"body:19", "19", "1/g", 18, 7, "body"⟩, ⟨"body:19", "19", "1/h", 18, 8, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:19", "19", "1/g", 18, 7, "body"⟩, ⟨"body:19", "19", "1/e", 18, 5, "body"⟩, ⟨"body:19", "19", "1/f", 18, 6, "body"⟩, ⟨"body:20", "27", "", 26, 14, "body"⟩, ⟨"body:20", "28", "", 27, 14, "body"⟩, ⟨"body:21", "25", "", 24, 11, "body"⟩, ⟨"body:21", "21", "1/c", 20, 3, "body"⟩, ⟨"body:28", "19", "", 18, 23, "body"⟩, ⟨"body:28", "21", "", 20, 12, "body"⟩, ⟨"body:28", "23", "", 22, 15, "body"⟩, ⟨"body:30", "30", "1/a", 29, 1, "body"⟩, ⟨"body:30", "30", "1/l", 29, 12, "body"⟩, ⟨"body:31", "6", "1", 5, 0, "body"⟩, ⟨"body:31", "31", "1/g", 30, 7, "body"⟩, ⟨"body:31", "31", "1/i", 30, 9, "body"⟩, ⟨"body:44", "19", "4", 18, 14, "body"⟩]
def instr_819_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:3", "ORD-LIII-2002", 717), ("body:22", "ACT-II-1882", 23), ("body:39", "ACT-XIX-1925", 359)]
def instr_819_defRefs : List (String × String × Nat) :=
  []
def instr_819 : Instr :=
  { code := "ACT-XXXIV-2022",
    title := "Smart Institute of Science and Technology Act, 2022",
    year := 2022,
    sections := instr_819_sections,
    defs := instr_819_defs,
    internalRefs := instr_819_internalRefs,
    externalRefs := instr_819_externalRefs,
    defRefs := instr_819_defRefs }
theorem instr_819_missing_sec : internalMissingSectionFaults instr_819 = [] := by decide +kernel
theorem instr_819_omitted_sec : internalOmittedSectionFaults instr_819 = [] := by decide +kernel
theorem instr_819_missing_sub : internalMissingSubFaults instr_819 = [] := by decide +kernel
theorem instr_819_omitted_sub : internalOmittedSubFaults instr_819 = [] := by decide +kernel
theorem instr_819_external : externalFaults statuteIndex statuteIndexTree instr_819 = [] := by decide +kernel
theorem instr_819_defrefs : defRefFaults instr_819 = [] := by decide +kernel
theorem instr_819_dup_secs : duplicateSectionKeys instr_819 = [] := by decide +kernel
def instr_819_dup_subs_expected_0 : List (String × String) := []
theorem instr_819_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_819_sections_0, [], [], [], []⟩ = instr_819_dup_subs_expected_0 := by decide +kernel
def instr_819_dup_subs_expected_1 : List (String × String) := []
theorem instr_819_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_819_sections_1, [], [], [], []⟩ = instr_819_dup_subs_expected_1 := by decide +kernel
def instr_819_dup_subs_expected_2 : List (String × String) := []
theorem instr_819_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_819_sections_2, [], [], [], []⟩ = instr_819_dup_subs_expected_2 := by decide +kernel
theorem instr_819_dup_subs : duplicateSubPaths instr_819 = instr_819_dup_subs_expected_0 ++ (instr_819_dup_subs_expected_1 ++ (instr_819_dup_subs_expected_2)) := ((splitDupSub instr_819_sections_0 (instr_819_sections_1 ++ (instr_819_sections_2))).trans (appEq instr_819_dup_subs_0 ((splitDupSub instr_819_sections_1 (instr_819_sections_2)).trans (appEq instr_819_dup_subs_1 instr_819_dup_subs_2))))
theorem instr_819_body_gaps : bodySectionGaps instr_819 = [] := by decide +kernel

-- ACT-XXI-1860: Societies Registration Act, 1860
def instr_820_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"prov", .inForce⟩]⟩,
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
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/expl", .inForce⟩]⟩]
def instr_820_defs : List String :=
  []
def instr_820_internalRefs : List InternalRef :=
  [⟨"body:1", "20", "", 19, 0, "body"⟩, ⟨"body:18", "2", "", 1, 0, "body"⟩]
def instr_820_externalRefs : List (String × String × Nat) :=
  [("body:21", "Societies Registration (Amendment) Act, 2024", 962), ("body:21", "Societies Registration (Amendment) Act, 2024", 962), ("body:21", "Societies Registration (Amendment) Act, 2024", 962)]
def instr_820_defRefs : List (String × String × Nat) :=
  []
def instr_820 : Instr :=
  { code := "ACT-XXI-1860",
    title := "Societies Registration Act, 1860",
    year := 1860,
    sections := instr_820_sections,
    defs := instr_820_defs,
    internalRefs := instr_820_internalRefs,
    externalRefs := instr_820_externalRefs,
    defRefs := instr_820_defRefs }
theorem instr_820_missing_sec : internalMissingSectionFaults instr_820 = [] := by decide +kernel
theorem instr_820_omitted_sec : internalOmittedSectionFaults instr_820 = [] := by decide +kernel
theorem instr_820_missing_sub : internalMissingSubFaults instr_820 = [] := by decide +kernel
theorem instr_820_omitted_sub : internalOmittedSubFaults instr_820 = [] := by decide +kernel
theorem instr_820_external : externalFaults statuteIndex statuteIndexTree instr_820 = [("body:21", "Societies Registration (Amendment) Act, 2024"), ("body:21", "Societies Registration (Amendment) Act, 2024"), ("body:21", "Societies Registration (Amendment) Act, 2024")] := by decide +kernel
theorem instr_820_defrefs : defRefFaults instr_820 = [] := by decide +kernel
theorem instr_820_dup_secs : duplicateSectionKeys instr_820 = [] := by decide +kernel
theorem instr_820_dup_subs : duplicateSubPaths instr_820 = [] := by decide +kernel
theorem instr_820_body_gaps : bodySectionGaps instr_820 = [] := by decide +kernel

-- ACT-IV-1925: Soldiers (Litigation) Act, 1925
def instr_821_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"def:Northern Areas", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:proceeding", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14A", .omitted, []⟩,
   ⟨"body", "15", .repealed, []⟩]
def instr_821_defs : List String :=
  ["Court", "Northern Areas", "prescribed", "proceeding"]
def instr_821_internalRefs : List InternalRef :=
  [⟨"body:6", "5", "", 4, 0, "body"⟩, ⟨"body:7", "6", "", 5, 5, "body"⟩, ⟨"body:8", "6", "", 5, 5, "body"⟩, ⟨"body:9", "6", "1", 5, 0, "body"⟩, ⟨"body:9", "7", "", 6, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:11", "10", "2", 9, 1, "body"⟩, ⟨"body:12", "10", "", 9, 4, "body"⟩, ⟨"body:12", "11", "", 10, 1, "body"⟩, ⟨"body:13", "7", "", 6, 0, "body"⟩, ⟨"body:14", "3", "", 2, 9, "body"⟩, ⟨"body:14", "13", "", 12, 5, "body"⟩]
def instr_821_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIX-1952", 632), ("body:2", "ACT-VI-1953", 199), ("body:2", "ORD-XXXV-1961", 933), ("body:10", "ACT-IX-1908", 106)]
def instr_821_defRefs : List (String × String × Nat) :=
  []
def instr_821 : Instr :=
  { code := "ACT-IV-1925",
    title := "Soldiers (Litigation) Act, 1925",
    year := 1925,
    sections := instr_821_sections,
    defs := instr_821_defs,
    internalRefs := instr_821_internalRefs,
    externalRefs := instr_821_externalRefs,
    defRefs := instr_821_defRefs }
theorem instr_821_missing_sec : internalMissingSectionFaults instr_821 = [] := by decide +kernel
theorem instr_821_omitted_sec : internalOmittedSectionFaults instr_821 = [] := by decide +kernel
theorem instr_821_missing_sub : internalMissingSubFaults instr_821 = [] := by decide +kernel
theorem instr_821_omitted_sub : internalOmittedSubFaults instr_821 = [] := by decide +kernel
theorem instr_821_external : externalFaults statuteIndex statuteIndexTree instr_821 = [] := by decide +kernel
theorem instr_821_defrefs : defRefFaults instr_821 = [] := by decide +kernel
theorem instr_821_dup_secs : duplicateSectionKeys instr_821 = [] := by decide +kernel
theorem instr_821_dup_subs : duplicateSubPaths instr_821 = [] := by decide +kernel
theorem instr_821_body_gaps : bodySectionGaps instr_821 = [] := by decide +kernel

-- ACT-VI-2013: South Asian Strategic Stability Institute University Islamabad Act, 2013
def instr_822_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Affiliated institution", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Board of trustees", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:College", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:Constituent college", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Controller", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:Executive Committee", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:Officer", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:Patron", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:Professor Emeritus", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:Trust", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"xxxv", .inForce⟩, ⟨"xxxvi", .inForce⟩, ⟨"xxxvii", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/a", .inForce⟩, ⟨"10/b", .inForce⟩, ⟨"10/c", .inForce⟩, ⟨"10/d", .inForce⟩, ⟨"10/e", .inForce⟩, ⟨"10/f", .inForce⟩, ⟨"10/g", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"1/b/viii", .inForce⟩, ⟨"1/b/ix", .inForce⟩]⟩]
def instr_822_sections_1 : List Section :=
  [⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/k", .inForce⟩, ⟨"3/l", .inForce⟩, ⟨"3/m", .inForce⟩, ⟨"3/n", .inForce⟩, ⟨"3/n/i", .inForce⟩, ⟨"3/n/ii", .inForce⟩, ⟨"3/n/iii", .inForce⟩, ⟨"3/o", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"7/e", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩]
def instr_822_sections : List Section :=
  instr_822_sections_0 ++ (instr_822_sections_1)
def instr_822_defs : List String :=
  ["Academic Council", "Authority", "Affiliated institution", "Board", "Board of trustees", "Chancellor", "College", "Commission", "Constituent college", "Controller", "Dean", "Department", "Director", "Executive Committee", "Faculty", "Government", "Institute", "Officer", "Patron", "prescribed", "Professor Emeritus", "Principal", "Registrar", "Committee", "rules", "Trust", "University", "Vice-Chancellor"]
def instr_822_internalRefs : List InternalRef :=
  [⟨"body:19", "19", "1/e", 18, 5, "body"⟩, ⟨"body:19", "19", "1/f", 18, 7, "body"⟩, ⟨"body:19", "19", "1/g", 18, 8, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:19", "19", "1/e", 18, 5, "body"⟩, ⟨"body:20", "27", "", 26, 0, "body"⟩, ⟨"body:20", "28", "", 27, 2, "body"⟩, ⟨"body:21", "25", "", 24, 3, "body"⟩, ⟨"body:21", "21", "1/c", 20, 3, "body"⟩, ⟨"body:26", "6", "1", 5, 0, "body"⟩, ⟨"body:26", "26", "1/g", 25, 7, "body"⟩, ⟨"body:26", "26", "1/i", 25, 9, "body"⟩]
def instr_822_externalRefs : List (String × String × Nat) :=
  [("body:22", "ACT-II-1882", 23)]
def instr_822_defRefs : List (String × String × Nat) :=
  []
def instr_822 : Instr :=
  { code := "ACT-VI-2013",
    title := "South Asian Strategic Stability Institute University Islamabad Act, 2013",
    year := 2013,
    sections := instr_822_sections,
    defs := instr_822_defs,
    internalRefs := instr_822_internalRefs,
    externalRefs := instr_822_externalRefs,
    defRefs := instr_822_defRefs }
theorem instr_822_missing_sec : internalMissingSectionFaults instr_822 = [] := by decide +kernel
theorem instr_822_omitted_sec : internalOmittedSectionFaults instr_822 = [] := by decide +kernel
theorem instr_822_missing_sub : internalMissingSubFaults instr_822 = [] := by decide +kernel
theorem instr_822_omitted_sub : internalOmittedSubFaults instr_822 = [] := by decide +kernel
theorem instr_822_external : externalFaults statuteIndex statuteIndexTree instr_822 = [] := by decide +kernel
theorem instr_822_defrefs : defRefFaults instr_822 = [] := by decide +kernel
theorem instr_822_dup_secs : duplicateSectionKeys instr_822 = [] := by decide +kernel
def instr_822_dup_subs_expected_0 : List (String × String) := []
theorem instr_822_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_822_sections_0, [], [], [], []⟩ = instr_822_dup_subs_expected_0 := by decide +kernel
def instr_822_dup_subs_expected_1 : List (String × String) := [("body:20", "3"), ("body:26", "1")]
theorem instr_822_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_822_sections_1, [], [], [], []⟩ = instr_822_dup_subs_expected_1 := by decide +kernel
theorem instr_822_dup_subs : duplicateSubPaths instr_822 = instr_822_dup_subs_expected_0 ++ (instr_822_dup_subs_expected_1) := ((splitDupSub instr_822_sections_0 (instr_822_sections_1)).trans (appEq instr_822_dup_subs_0 instr_822_dup_subs_1))
theorem instr_822_body_gaps : bodySectionGaps instr_822 = [] := by decide +kernel

-- ACT-XI-1996: Special Courts for Speedy Trials (Repeal) Act, 1996
def instr_823_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩]
def instr_823_defs : List String :=
  []
def instr_823_internalRefs : List InternalRef :=
  [⟨"body:2", "2", "2/d", 1, 5, "body"⟩, ⟨"body:2", "2", "2/f", 1, 7, "body"⟩, ⟨"body:2", "2", "2/d", 1, 5, "body"⟩]
def instr_823_externalRefs : List (String × String × Nat) :=
  [("body:2", "Special Courts for Speedy Trials Act, 1992", 962), ("body:2", "ACT-V-1898", 164), ("body:2", "ACT-V-1898", 164), ("body:2", "ACT-V-1898", 164)]
def instr_823_defRefs : List (String × String × Nat) :=
  []
def instr_823 : Instr :=
  { code := "ACT-XI-1996",
    title := "Special Courts for Speedy Trials (Repeal) Act, 1996",
    year := 1996,
    sections := instr_823_sections,
    defs := instr_823_defs,
    internalRefs := instr_823_internalRefs,
    externalRefs := instr_823_externalRefs,
    defRefs := instr_823_defRefs }
theorem instr_823_missing_sec : internalMissingSectionFaults instr_823 = [] := by decide +kernel
theorem instr_823_omitted_sec : internalOmittedSectionFaults instr_823 = [] := by decide +kernel
theorem instr_823_missing_sub : internalMissingSubFaults instr_823 = [] := by decide +kernel
theorem instr_823_omitted_sub : internalOmittedSubFaults instr_823 = [] := by decide +kernel
theorem instr_823_external : externalFaults statuteIndex statuteIndexTree instr_823 = [("body:2", "Special Courts for Speedy Trials Act, 1992")] := by decide +kernel
theorem instr_823_defrefs : defRefFaults instr_823 = [] := by decide +kernel
theorem instr_823_dup_secs : duplicateSectionKeys instr_823 = [] := by decide +kernel
theorem instr_823_dup_subs : duplicateSubPaths instr_823 = [] := by decide +kernel
theorem instr_823_body_gaps : bodySectionGaps instr_823 = [] := by decide +kernel

-- ACT-XX-2012: Special Economic Zones Act, 2012
def instr_824_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"def:Approvals Committee", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:arbitration", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:BOA", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:BOI", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:capital equipment", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:developer", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:development agreement", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:economic zone", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:existing zones", .inForce⟩, ⟨"i/i", .inForce⟩, ⟨"def:export processing zones", .inForce⟩, ⟨"i/ii", .inForce⟩, ⟨"def:extraterritorial zone", .inForce⟩, ⟨"i/iii", .inForce⟩, ⟨"def:free trade zone", .inForce⟩, ⟨"i/iv", .inForce⟩, ⟨"def:hybrid export processing zone", .inForce⟩, ⟨"i/v", .inForce⟩, ⟨"def:multilateral economic zone", .inForce⟩, ⟨"i/vi", .inForce⟩, ⟨"def:reconstruction opportunity zone", .inForce⟩, ⟨"i/vii", .inForce⟩, ⟨"def:regional development zone", .inForce⟩, ⟨"i/viii", .inForce⟩, ⟨"def:sector development zone", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:misconduct", .inForce⟩, ⟨"j/i", .inForce⟩, ⟨"j/ii", .inForce⟩, ⟨"j/iii", .inForce⟩, ⟨"j/iv", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Provincial investment promotion authority", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:SEZ Committee", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:zone admission criteria", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:zone application", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:zone development plan", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:zone enterprise", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:zone regulations", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"1/xii", .inForce⟩, ⟨"1/xiii", .inForce⟩, ⟨"1/xiv", .inForce⟩, ⟨"1/xv", .inForce⟩, ⟨"1/xvi", .inForce⟩, ⟨"1/xvii", .inForce⟩, ⟨"1/xviii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"3A/a", .inForce⟩, ⟨"3A/b", .inForce⟩, ⟨"3A/c", .inForce⟩, ⟨"3A/d", .inForce⟩, ⟨"3A/e", .inForce⟩, ⟨"3A/f", .inForce⟩, ⟨"3A/g", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/c/iv", .inForce⟩, ⟨"1/c/v", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .omitted⟩, ⟨"5", .omitted⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .omitted⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"6/ii", .inForce⟩, ⟨"7", .omitted⟩]⟩]
def instr_824_sections_1 : List Section :=
  [⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .omitted⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/ii", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .omitted⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .omitted, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/expl", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_824_sections : List Section :=
  instr_824_sections_0 ++ (instr_824_sections_1)
def instr_824_defs : List String :=
  ["Approvals Committee", "arbitration", "BOA", "BOI", "capital equipment", "developer", "development agreement", "economic zone", "existing zones", "export processing zones", "extraterritorial zone", "free trade zone", "hybrid export processing zone", "multilateral economic zone", "reconstruction opportunity zone", "regional development zone", "sector development zone", "misconduct", "Provincial investment promotion authority", "SEZ Committee", "zone admission criteria", "zone application", "zone development plan", "zone enterprise", "zone regulations"]
def instr_824_internalRefs : List InternalRef :=
  [⟨"body:3", "7", "", 6, 9, "body"⟩, ⟨"body:3", "5", "", 4, 26, "body"⟩, ⟨"body:3", "23", "", 22, 12, "body"⟩, ⟨"body:6", "34", "2", 33, 1, "body"⟩, ⟨"body:8", "34", "2", 33, 1, "body"⟩, ⟨"body:11", "14", "", 13, 2, "body"⟩, ⟨"body:13", "4", "", 3, 0, "body"⟩, ⟨"body:14", "34", "2", 33, 1, "body"⟩, ⟨"body:17", "29", "", 28, 9, "body"⟩, ⟨"body:17", "28", "", 27, 8, "body"⟩, ⟨"body:25", "25", "1", 24, 0, "body"⟩, ⟨"body:25", "25", "5", 24, 6, "body"⟩, ⟨"body:28", "28", "1", 27, 0, "body"⟩, ⟨"body:29", "29", "1", 28, 0, "body"⟩, ⟨"body:34", "36", "", 35, 2, "body"⟩, ⟨"body:34", "37", "", 36, 2, "body"⟩, ⟨"body:38", "38", "1", 37, 0, "body"⟩, ⟨"body:38", "38", "1", 37, 0, "body"⟩]
def instr_824_externalRefs : List (String × String × Nat) :=
  [("body:3", "ORD-XV-2001", 836), ("body:3", "ORD-IV-1980", 694), ("body:10", "ACT-I-1894", 5), ("body:11", "ACT-I-1894", 5), ("body:15", "Special Economic Zones (Amendment) Ordinance, 2015", 962), ("body:27", "ACT-XL-1997", 381), ("body:38", "ACT-LXXI-1973", 151), ("body:38", "ACT-V-1908", 165)]
def instr_824_defRefs : List (String × String × Nat) :=
  []
def instr_824 : Instr :=
  { code := "ACT-XX-2012",
    title := "Special Economic Zones Act, 2012",
    year := 2012,
    sections := instr_824_sections,
    defs := instr_824_defs,
    internalRefs := instr_824_internalRefs,
    externalRefs := instr_824_externalRefs,
    defRefs := instr_824_defRefs }
theorem instr_824_missing_sec : internalMissingSectionFaults instr_824 = [] := by decide +kernel
theorem instr_824_omitted_sec : internalOmittedSectionFaults instr_824 = [] := by decide +kernel
theorem instr_824_missing_sub : internalMissingSubFaults instr_824 = [] := by decide +kernel
theorem instr_824_omitted_sub : internalOmittedSubFaults instr_824 = [] := by decide +kernel
theorem instr_824_external : externalFaults statuteIndex statuteIndexTree instr_824 = [("body:15", "Special Economic Zones (Amendment) Ordinance, 2015")] := by decide +kernel
theorem instr_824_defrefs : defRefFaults instr_824 = [] := by decide +kernel
theorem instr_824_dup_secs : duplicateSectionKeys instr_824 = [] := by decide +kernel
def instr_824_dup_subs_expected_0 : List (String × String) := [("body:16", "1")]
theorem instr_824_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_824_sections_0, [], [], [], []⟩ = instr_824_dup_subs_expected_0 := by decide +kernel
def instr_824_dup_subs_expected_1 : List (String × String) := []
theorem instr_824_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_824_sections_1, [], [], [], []⟩ = instr_824_dup_subs_expected_1 := by decide +kernel
theorem instr_824_dup_subs : duplicateSubPaths instr_824 = instr_824_dup_subs_expected_0 ++ (instr_824_dup_subs_expected_1) := ((splitDupSub instr_824_sections_0 (instr_824_sections_1)).trans (appEq instr_824_dup_subs_0 instr_824_dup_subs_1))
theorem instr_824_body_gaps : bodySectionGaps instr_824 = [] := by decide +kernel

-- ACT-III-1872: Special Marriage Act, 1872
def instr_825_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "13A", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .repealed, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩]
def instr_825_defs : List String :=
  []
def instr_825_internalRefs : List InternalRef :=
  [⟨"body:6", "4", "", 3, 0, "body"⟩, ⟨"body:6", "2", "1", 1, 0, "body"⟩, ⟨"body:6", "2", "2", 1, 1, "body"⟩, ⟨"body:6", "2", "3", 1, 2, "body"⟩, ⟨"body:6", "2", "4", 1, 3, "body"⟩, ⟨"body:8", "2", "1", 1, 0, "body"⟩, ⟨"body:8", "2", "2", 1, 1, "body"⟩, ⟨"body:8", "2", "3", 1, 2, "body"⟩, ⟨"body:8", "2", "4", 1, 3, "body"⟩, ⟨"body:9", "2", "1", 1, 0, "body"⟩, ⟨"body:9", "2", "2", 1, 1, "body"⟩, ⟨"body:9", "2", "3", 1, 2, "body"⟩, ⟨"body:9", "2", "4", 1, 3, "body"⟩, ⟨"body:9", "2", "1", 1, 0, "body"⟩, ⟨"body:9", "2", "2", 1, 1, "body"⟩, ⟨"body:9", "2", "3", 1, 2, "body"⟩, ⟨"body:9", "2", "4", 1, 3, "body"⟩, ⟨"body:10", "7", "", 6, 0, "body"⟩, ⟨"body:17", "2", "1", 1, 0, "body"⟩, ⟨"body:17", "2", "2", 1, 1, "body"⟩, ⟨"body:17", "2", "3", 1, 2, "body"⟩, ⟨"body:17", "2", "4", 1, 3, "body"⟩, ⟨"body:18", "2", "", 1, 4, "body"⟩]
def instr_825_externalRefs : List (String × String × Nat) :=
  [("body:15", "ACT-XLV-1860", 399), ("body:15", "ACT-XLV-1860", 399), ("body:16", "ACT-XLV-1860", 399), ("body:16", "ACT-XLV-1860", 399), ("body:21", "ACT-XLV-1860", 399), ("body:23", "ACT-XXI-1850", 493), ("body:24", "ACT-XXXIX-1925", 630)]
def instr_825_defRefs : List (String × String × Nat) :=
  []
def instr_825 : Instr :=
  { code := "ACT-III-1872",
    title := "Special Marriage Act, 1872",
    year := 1872,
    sections := instr_825_sections,
    defs := instr_825_defs,
    internalRefs := instr_825_internalRefs,
    externalRefs := instr_825_externalRefs,
    defRefs := instr_825_defRefs }
theorem instr_825_missing_sec : internalMissingSectionFaults instr_825 = [] := by decide +kernel
theorem instr_825_omitted_sec : internalOmittedSectionFaults instr_825 = [] := by decide +kernel
theorem instr_825_missing_sub : internalMissingSubFaults instr_825 = [] := by decide +kernel
theorem instr_825_omitted_sub : internalOmittedSubFaults instr_825 = [] := by decide +kernel
theorem instr_825_external : externalFaults statuteIndex statuteIndexTree instr_825 = [] := by decide +kernel
theorem instr_825_defrefs : defRefFaults instr_825 = [] := by decide +kernel
theorem instr_825_dup_secs : duplicateSectionKeys instr_825 = [] := by decide +kernel
theorem instr_825_dup_subs : duplicateSubPaths instr_825 = [] := by decide +kernel
theorem instr_825_body_gaps : bodySectionGaps instr_825 = [] := by decide +kernel

-- ACT-XVII-2021: Special Technology Zones Authority Act, 2021
def instr_826_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Administrator", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Capital Goods", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:co-zone developer", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Division Concerned", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Development Agreement", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Master Plan", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:One Window Facility", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Person", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Regulations", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Research and Development", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Special Technology Zones Appellate Tribunal", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:Technology Sector", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:zone developer", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:zone enterprise", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:zone", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/i", .inForce⟩, ⟨"8/prov", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/w", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"8/d", .inForce⟩, ⟨"8/e", .inForce⟩, ⟨"8/f", .inForce⟩, ⟨"8/g", .inForce⟩, ⟨"8/h", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩]
def instr_826_sections_1 : List Section :=
  [⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/expl", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩]
def instr_826_sections : List Section :=
  instr_826_sections_0 ++ (instr_826_sections_1)
def instr_826_defs : List String :=
  ["Administrator", "Authority", "Board", "Chairperson", "Capital Goods", "co-zone developer", "Division Concerned", "Development Agreement", "Master Plan", "Member", "One Window Facility", "Person", "Prescribed", "Regulations", "Research and Development", "Rules", "Special Technology Zones Appellate Tribunal", "Technology Sector", "zone developer", "zone enterprise", "zone"]
def instr_826_internalRefs : List InternalRef :=
  [⟨"body:2", "26", "", 24, 5, "body"⟩, ⟨"body:2", "3", "", 2, 16, "body"⟩, ⟨"body:2", "6", "", 5, 21, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:18", "20", "", 18, 7, "body"⟩, ⟨"body:18", "21", "", 19, 7, "body"⟩, ⟨"body:20", "20", "", 18, 7, "body"⟩, ⟨"body:23", "26", "", 24, 5, "body"⟩, ⟨"body:23", "15", "", 14, 1, "body"⟩, ⟨"body:27", "27", "1", 25, 0, "body"⟩]
def instr_826_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-LIII-1952", 129), ("body:16", "ACT-I-1894", 5), ("body:20", "ACT-VII-1990", 228), ("body:20", "ACT-IV-1969", 87), ("body:21", "ORD-XLIX-2001", 824), ("body:21", "ACT-VII-1990", 228), ("body:21", "ACT-IV-1969", 87), ("body:24", "ACT-V-1908", 165), ("body:24", "ACT-V-1908", 165), ("body:32", "ACT-XLV-1860", 399), ("body:41", "Special Technology Zones Authority Ordinance, 2020", 962)]
def instr_826_defRefs : List (String × String × Nat) :=
  []
def instr_826 : Instr :=
  { code := "ACT-XVII-2021",
    title := "Special Technology Zones Authority Act, 2021",
    year := 2021,
    sections := instr_826_sections,
    defs := instr_826_defs,
    internalRefs := instr_826_internalRefs,
    externalRefs := instr_826_externalRefs,
    defRefs := instr_826_defRefs }
theorem instr_826_missing_sec : internalMissingSectionFaults instr_826 = [] := by decide +kernel
theorem instr_826_omitted_sec : internalOmittedSectionFaults instr_826 = [] := by decide +kernel
theorem instr_826_missing_sub : internalMissingSubFaults instr_826 = [] := by decide +kernel
theorem instr_826_omitted_sub : internalOmittedSubFaults instr_826 = [] := by decide +kernel
theorem instr_826_external : externalFaults statuteIndex statuteIndexTree instr_826 = [("body:41", "Special Technology Zones Authority Ordinance, 2020")] := by decide +kernel
theorem instr_826_defrefs : defRefFaults instr_826 = [] := by decide +kernel
theorem instr_826_dup_secs : duplicateSectionKeys instr_826 = [] := by decide +kernel
def instr_826_dup_subs_expected_0 : List (String × String) := [("body:9", "1/c"), ("body:16", "1"), ("body:16", "2")]
theorem instr_826_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_826_sections_0, [], [], [], []⟩ = instr_826_dup_subs_expected_0 := by decide +kernel
def instr_826_dup_subs_expected_1 : List (String × String) := []
theorem instr_826_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_826_sections_1, [], [], [], []⟩ = instr_826_dup_subs_expected_1 := by decide +kernel
theorem instr_826_dup_subs : duplicateSubPaths instr_826 = instr_826_dup_subs_expected_0 ++ (instr_826_dup_subs_expected_1) := ((splitDupSub instr_826_sections_0 (instr_826_sections_1)).trans (appEq instr_826_dup_subs_0 instr_826_dup_subs_1))
theorem instr_826_body_gaps : bodySectionGaps instr_826 = [17] := by decide +kernel

-- ACT-I-1877: Specific Relief Act, 1877
def instr_827_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, [⟨"def:obligation", .inForce⟩, ⟨"def:trust", .inForce⟩, ⟨"def:trustee", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:settlement", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"a", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "27A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"c/i", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"j", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .omitted, []⟩,
   ⟨"body", "46", .omitted, []⟩,
   ⟨"body", "47", .omitted, []⟩,
   ⟨"body", "48", .omitted, []⟩,
   ⟨"body", "49", .omitted, []⟩,
   ⟨"body", "50", .omitted, []⟩,
   ⟨"body", "51", .omitted, []⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩, ⟨"u", .inForce⟩, ⟨"v", .inForce⟩, ⟨"w", .inForce⟩, ⟨"x", .inForce⟩, ⟨"y", .inForce⟩, ⟨"z", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩]
def instr_827_defs : List String :=
  ["obligation", "trust", "trustee", "settlement"]
def instr_827_internalRefs : List InternalRef :=
  [⟨"body:6", "5", "c", 4, 2, "body"⟩, ⟨"body:11", "11", "a", 10, 0, "body"⟩, ⟨"body:11", "11", "b", 10, 1, "body"⟩, ⟨"body:11", "11", "c", 10, 2, "body"⟩, ⟨"body:12", "12", "b", 11, 1, "body"⟩, ⟨"body:12", "12", "c", 11, 2, "body"⟩, ⟨"body:12", "12", "d", 11, 3, "body"⟩, ⟨"body:24", "24", "a", 23, 0, "body"⟩, ⟨"body:24", "24", "b", 23, 1, "body"⟩, ⟨"body:24", "24", "c", 23, 2, "body"⟩, ⟨"body:27", "27", "b", 26, 1, "body"⟩, ⟨"body:27", "27", "c", 26, 2, "body"⟩, ⟨"body:28", "28", "c", 28, 2, "body"⟩, ⟨"body:42", "42", "1", 42, 0, "body"⟩, ⟨"body:55", "54", "", 54, 32, "body"⟩, ⟨"body:55", "54", "", 54, 32, "body"⟩, ⟨"body:55", "54", "", 54, 32, "body"⟩, ⟨"body:57", "56", "f", 56, 5, "body"⟩]
def instr_827_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-IX-1872", 102), ("body:8", "ACT-V-1908", 165), ("body:10", "ACT-V-1908", 165), ("body:10", "ACT-IX-1872", 102), ("body:21", "ACT-X-1940", 265), ("body:44", "ACT-V-1908", 165), ("body:44", "ACT-V-1908", 165), ("body:53", "ACT-V-1908", 165), ("body:55", "ACT-IX-1908", 106), ("body:55", "ACT-XLV-1860", 399)]
def instr_827_defRefs : List (String × String × Nat) :=
  []
def instr_827 : Instr :=
  { code := "ACT-I-1877",
    title := "Specific Relief Act, 1877",
    year := 1877,
    sections := instr_827_sections,
    defs := instr_827_defs,
    internalRefs := instr_827_internalRefs,
    externalRefs := instr_827_externalRefs,
    defRefs := instr_827_defRefs }
theorem instr_827_missing_sec : internalMissingSectionFaults instr_827 = [] := by decide +kernel
theorem instr_827_omitted_sec : internalOmittedSectionFaults instr_827 = [] := by decide +kernel
theorem instr_827_missing_sub : internalMissingSubFaults instr_827 = [] := by decide +kernel
theorem instr_827_omitted_sub : internalOmittedSubFaults instr_827 = [] := by decide +kernel
theorem instr_827_external : externalFaults statuteIndex statuteIndexTree instr_827 = [] := by decide +kernel
theorem instr_827_defrefs : defRefFaults instr_827 = [] := by decide +kernel
theorem instr_827_dup_secs : duplicateSectionKeys instr_827 = [] := by decide +kernel
theorem instr_827_dup_subs : duplicateSubPaths instr_827 = [("body:11", "a"), ("body:21", "c"), ("body:22", "d"), ("body:23", "e"), ("body:25", "a"), ("body:25", "b"), ("body:25", "c"), ("body:26", "a"), ("body:26", "b"), ("body:26", "c"), ("body:26", "d"), ("body:26", "e"), ("body:54", "a"), ("body:54", "b"), ("body:54", "c"), ("body:54", "d"), ("body:54", "e"), ("body:56", "a"), ("body:56", "b"), ("body:56", "c")] := by decide +kernel
theorem instr_827_body_gaps : bodySectionGaps instr_827 = [] := by decide +kernel

-- ORD-XVI-1962: Sports (Development and Control) Ordinance, 1962
def instr_828_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Sports", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Board", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩]
def instr_828_defs : List String :=
  ["Sports", "Board"]
def instr_828_internalRefs : List InternalRef :=
  []
def instr_828_externalRefs : List (String × String × Nat) :=
  []
def instr_828_defRefs : List (String × String × Nat) :=
  []
def instr_828 : Instr :=
  { code := "ORD-XVI-1962",
    title := "Sports (Development and Control) Ordinance, 1962",
    year := 1962,
    sections := instr_828_sections,
    defs := instr_828_defs,
    internalRefs := instr_828_internalRefs,
    externalRefs := instr_828_externalRefs,
    defRefs := instr_828_defRefs }
theorem instr_828_missing_sec : internalMissingSectionFaults instr_828 = [] := by decide +kernel
theorem instr_828_omitted_sec : internalOmittedSectionFaults instr_828 = [] := by decide +kernel
theorem instr_828_missing_sub : internalMissingSubFaults instr_828 = [] := by decide +kernel
theorem instr_828_omitted_sub : internalOmittedSubFaults instr_828 = [] := by decide +kernel
theorem instr_828_external : externalFaults statuteIndex statuteIndexTree instr_828 = [] := by decide +kernel
theorem instr_828_defrefs : defRefFaults instr_828 = [] := by decide +kernel
theorem instr_828_dup_secs : duplicateSectionKeys instr_828 = [] := by decide +kernel
theorem instr_828_dup_subs : duplicateSubPaths instr_828 = [] := by decide +kernel
theorem instr_828_body_gaps : bodySectionGaps instr_828 = [] := by decide +kernel

-- ACT-XVI-1861: Stage-Carriages Act, 1861
def instr_829_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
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
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .omitted, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "20A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩]
def instr_829_defs : List String :=
  []
def instr_829_internalRefs : List InternalRef :=
  [⟨"body:6", "3", "", 2, 0, "body"⟩, ⟨"body:11", "5", "", 4, 0, "body"⟩, ⟨"body:13", "8", "", 7, 0, "body"⟩, ⟨"body:16", "11", "", 10, 0, "body"⟩]
def instr_829_externalRefs : List (String × String × Nat) :=
  []
def instr_829_defRefs : List (String × String × Nat) :=
  []
def instr_829 : Instr :=
  { code := "ACT-XVI-1861",
    title := "Stage-Carriages Act, 1861",
    year := 1861,
    sections := instr_829_sections,
    defs := instr_829_defs,
    internalRefs := instr_829_internalRefs,
    externalRefs := instr_829_externalRefs,
    defRefs := instr_829_defRefs }
theorem instr_829_missing_sec : internalMissingSectionFaults instr_829 = [] := by decide +kernel
theorem instr_829_omitted_sec : internalOmittedSectionFaults instr_829 = [] := by decide +kernel
theorem instr_829_missing_sub : internalMissingSubFaults instr_829 = [] := by decide +kernel
theorem instr_829_omitted_sub : internalOmittedSubFaults instr_829 = [] := by decide +kernel
theorem instr_829_external : externalFaults statuteIndex statuteIndexTree instr_829 = [] := by decide +kernel
theorem instr_829_defrefs : defRefFaults instr_829 = [] := by decide +kernel
theorem instr_829_dup_secs : duplicateSectionKeys instr_829 = [] := by decide +kernel
theorem instr_829_dup_subs : duplicateSubPaths instr_829 = [] := by decide +kernel
theorem instr_829_body_gaps : bodySectionGaps instr_829 = [] := by decide +kernel

-- ACT-II-1899: Stamp Act, 1899
def instr_830_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:banker", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:bill of exchange", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:bill of exchange payable on demand", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:bill of lading", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:chargeable", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:cheque", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:conveyance", .inForce⟩, ⟨"11", .inForce⟩, ⟨"def:Duly stamped", .inForce⟩, ⟨"11A", .inForce⟩, ⟨"def:e-stamp", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"def:impressed stamp", .inForce⟩, ⟨"13/a", .inForce⟩, ⟨"13/b", .inForce⟩, ⟨"13/c", .inForce⟩, ⟨"14", .inForce⟩, ⟨"def:instrument", .inForce⟩, ⟨"15", .inForce⟩, ⟨"def:instrument of partition", .inForce⟩, ⟨"16", .inForce⟩, ⟨"def:lease", .inForce⟩, ⟨"16/a", .inForce⟩, ⟨"16/b", .inForce⟩, ⟨"16/c", .inForce⟩, ⟨"16/d", .inForce⟩, ⟨"16A", .inForce⟩, ⟨"def:marketable security", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"def:paper", .inForce⟩, ⟨"19", .inForce⟩, ⟨"19/a", .inForce⟩, ⟨"19/b", .inForce⟩, ⟨"20", .inForce⟩, ⟨"20/a", .inForce⟩, ⟨"20/b", .inForce⟩, ⟨"21", .inForce⟩, ⟨"def:power-of-attorney", .inForce⟩, ⟨"22", .inForce⟩, ⟨"def:promissory note", .inForce⟩, ⟨"23", .inForce⟩, ⟨"def:receipt", .inForce⟩, ⟨"23/a", .inForce⟩, ⟨"23/b", .inForce⟩, ⟨"23/c", .inForce⟩, ⟨"23/d", .inForce⟩, ⟨"24", .inForce⟩, ⟨"def:settlement", .inForce⟩, ⟨"24/a", .inForce⟩, ⟨"24/b", .inForce⟩, ⟨"24/c", .inForce⟩, ⟨"25", .inForce⟩, ⟨"def:soldier", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "23A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "27A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/revenue", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"a", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"bb", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "32A", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_830_sections_1 : List Section :=
  [⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩, ⟨"8/expl", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "64", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, []⟩,
   ⟨"body", "72", .inForce, []⟩,
   ⟨"body", "73", .inForce, []⟩,
   ⟨"body", "74", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, []⟩,
   ⟨"body", "76", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "76A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, []⟩,
   ⟨"body", "78", .inForce, []⟩,
   ⟨"body", "79", .repealed, []⟩,
   ⟨"sch1", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "9", .inForce, []⟩,
   ⟨"sch1", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch1", "11", .inForce, []⟩,
   ⟨"sch1", "11A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"sch1", "12", .inForce, []⟩,
   ⟨"sch1", "13", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩]⟩,
   ⟨"sch1", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "16", .inForce, []⟩,
   ⟨"sch1", "17", .inForce, []⟩,
   ⟨"sch1", "18", .inForce, []⟩,
   ⟨"sch1", "19", .inForce, []⟩,
   ⟨"sch1", "20", .inForce, []⟩,
   ⟨"sch1", "21", .inForce, []⟩,
   ⟨"sch1", "22", .inForce, []⟩,
   ⟨"sch1", "23", .inForce, []⟩,
   ⟨"sch1", "24", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "25", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "26", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "27", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"sch1", "55", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"sch1", "28", .inForce, []⟩,
   ⟨"sch1", "29", .inForce, []⟩,
   ⟨"sch1", "30", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "31", .inForce, []⟩,
   ⟨"sch1", "32", .inForce, [⟨"a", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩]⟩,
   ⟨"sch1", "33", .inForce, []⟩,
   ⟨"sch1", "34", .inForce, []⟩,
   ⟨"sch1", "35", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"a/v", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"c/ii", .inForce⟩]⟩,
   ⟨"sch1", "36", .inForce, []⟩,
   ⟨"sch1", "37", .inForce, []⟩,
   ⟨"sch1", "38", .inForce, []⟩,
   ⟨"sch1", "39", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩]
def instr_830_sections_2 : List Section :=
  [⟨"sch1", "40", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "41", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "42", .inForce, []⟩,
   ⟨"sch1", "43", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "44", .inForce, []⟩,
   ⟨"sch1", "45", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "46", .inForce, [⟨"a", .inForce⟩]⟩,
   ⟨"sch1", "500", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "47", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"sch1", "48", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"sch1", "49", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "50", .inForce, []⟩,
   ⟨"sch1", "51", .inForce, []⟩,
   ⟨"sch1", "52", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "53", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "54", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "55", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "56", .inForce, []⟩,
   ⟨"sch1", "57", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch1", "58", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "59", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "60", .inForce, []⟩,
   ⟨"sch1", "61", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "62", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩]⟩,
   ⟨"sch1", "63", .inForce, []⟩,
   ⟨"sch1", "64", .inForce, []⟩,
   ⟨"sch1", "65", .inForce, []⟩]
def instr_830_sections : List Section :=
  instr_830_sections_0 ++ (instr_830_sections_1 ++ (instr_830_sections_2))
def instr_830_defs : List String :=
  ["banker", "bill of exchange", "bill of exchange payable on demand", "bill of lading", "chargeable", "cheque", "conveyance", "Duly stamped", "e-stamp", "impressed stamp", "instrument", "instrument of partition", "lease", "marketable security", "paper", "power-of-attorney", "promissory note", "receipt", "settlement", "soldier"]
def instr_830_internalRefs : List InternalRef :=
  [⟨"body:2", "2", "20/a", 1, 53, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:15", "13", "", 12, 0, "body"⟩, ⟨"body:15", "14", "", 13, 1, "body"⟩, ⟨"body:19", "12", "", 11, 5, "body"⟩, ⟨"body:26", "31", "", 32, 5, "body"⟩, ⟨"body:26", "41", "", 43, 0, "body"⟩, ⟨"body:27A", "31", "", 32, 5, "body"⟩, ⟨"body:27A", "32", "", 33, 9, "body"⟩, ⟨"body:27A", "27A", "1", 28, 0, "body"⟩, ⟨"body:27A", "27A", "1", 28, 0, "body"⟩, ⟨"body:27A", "27A", "1", 28, 0, "body"⟩, ⟨"body:29", "8", "", 7, 3, "body"⟩, ⟨"body:32", "31", "", 32, 5, "body"⟩, ⟨"body:32", "31", "", 32, 5, "body"⟩, ⟨"body:35", "32", "", 33, 9, "body"⟩, ⟨"body:36", "61", "", 63, 7, "body"⟩, ⟨"body:38", "33", "", 35, 8, "body"⟩, ⟨"body:38", "35", "", 37, 6, "body"⟩, ⟨"body:38", "37", "", 39, 0, "body"⟩, ⟨"body:39", "38", "1", 40, 0, "body"⟩, ⟨"body:39", "13", "", 12, 0, "body"⟩, ⟨"body:39", "14", "", 13, 1, "body"⟩, ⟨"body:40", "33", "", 35, 8, "body"⟩, ⟨"body:40", "38", "2", 40, 1, "body"⟩, ⟨"body:40", "13", "", 12, 0, "body"⟩, ⟨"body:40", "14", "", 13, 1, "body"⟩, ⟨"body:40", "38", "2", 40, 1, "body"⟩, ⟨"body:40", "40", "1/a", 42, 1, "body"⟩, ⟨"body:41", "33", "", 35, 8, "body"⟩, ⟨"body:41", "40", "", 42, 6, "body"⟩, ⟨"body:42", "35", "", 37, 6, "body"⟩, ⟨"body:42", "40", "", 42, 6, "body"⟩, ⟨"body:42", "41", "", 43, 0, "body"⟩, ⟨"body:42", "35", "", 37, 6, "body"⟩, ⟨"body:44", "35", "", 37, 6, "body"⟩, ⟨"body:44", "37", "", 39, 0, "body"⟩, ⟨"body:44", "40", "", 42, 6, "body"⟩, ⟨"body:44", "41", "", 43, 0, "body"⟩, ⟨"body:44", "29", "", 30, 9, "body"⟩, ⟨"body:45", "35", "", 37, 6, "body"⟩, ⟨"body:45", "40", "", 42, 6, "body"⟩, ⟨"body:45", "35", "", 37, 6, "body"⟩, ⟨"body:45", "40", "", 42, 6, "body"⟩, ⟨"body:46", "38", "2", 40, 1, "body"⟩, ⟨"body:49", "50", "", 52, 6, "body"⟩, ⟨"body:49", "32", "", 33, 9, "body"⟩, ⟨"body:50", "49", "", 51, 19, "body"⟩, ⟨"body:50", "50", "1/d", 52, 6, "body"⟩, ⟨"body:52", "15", "", 14, 0, "body"⟩, ⟨"body:52", "13", "", 12, 0, "body"⟩, ⟨"body:56", "26", "", 26, 3, "body"⟩, ⟨"body:56", "31", "", 32, 5, "body"⟩, ⟨"body:56", "40", "", 42, 6, "body"⟩, ⟨"body:56", "41", "", 43, 0, "body"⟩, ⟨"body:57", "56", "2", 58, 1, "body"⟩, ⟨"body:60", "57", "", 59, 2, "body"⟩, ⟨"body:60", "35", "", 37, 6, "body"⟩, ⟨"body:60", "57", "", 59, 2, "body"⟩, ⟨"body:60", "57", "", 59, 2, "body"⟩, ⟨"body:60", "60", "1", 62, 0, "body"⟩, ⟨"body:61", "35", "", 37, 6, "body"⟩, ⟨"body:61", "42", "", 44, 5, "body"⟩, ⟨"body:61", "43", "", 45, 1, "body"⟩, ⟨"body:61", "35", "", 37, 6, "body"⟩, ⟨"body:61", "42", "", 44, 5, "body"⟩, ⟨"body:61", "61", "2", 63, 1, "body"⟩, ⟨"body:62", "35", "", 37, 6, "body"⟩, ⟨"body:62", "40", "", 42, 6, "body"⟩, ⟨"body:62", "61", "", 63, 7, "body"⟩, ⟨"body:63", "12", "", 11, 5, "body"⟩, ⟨"body:64", "27", "", 27, 0, "body"⟩, ⟨"body:65", "30", "", 31, 0, "body"⟩, ⟨"body:69", "74", "", 76, 4, "body"⟩, ⟨"body:70", "48", "", 50, 0, "body"⟩, ⟨"body:76A", "2", "9", 1, 19, "body"⟩, ⟨"body:76A", "33", "3/b", 35, 7, "body"⟩, ⟨"body:76A", "70", "1", 72, 0, "body"⟩, ⟨"body:76A", "74", "", 76, 4, "body"⟩, ⟨"body:76A", "78", "", 81, 0, "body"⟩, ⟨"body:76A", "45", "1/2", 47, 2, "body"⟩, ⟨"body:76A", "56", "i", 58, 3, "body"⟩, ⟨"body:76A", "70", "2", 72, 1, "body"⟩, ⟨"sch1:13", "2", "2", 1, 2, "body"⟩, ⟨"sch1:15", "2", "5", 1, 11, "body"⟩, ⟨"sch1:23", "2", "10", 1, 22, "body"⟩, ⟨"sch1:27", "8", "", 7, 3, "body"⟩, ⟨"sch1:45", "2", "15", 1, 36, "body"⟩, ⟨"sch1:47", "7", "", 6, 4, "body"⟩, ⟨"sch1:53", "3", "", 2, 6, "body"⟩, ⟨"sch1:62", "8", "", 7, 3, "body"⟩]
def instr_830_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXVI-1881", 561), ("body:2", "ACT-XXVI-1881", 561), ("body:2", "Indian Army Act 1911", 962), ("body:2", "ACT-XXXIX-1952", 632), ("body:3", "Merchant Shipping Act, 1894", 962), ("body:3", "Registration of Ships Act, 1841", 962), ("body:7", "Merchant Shipping Act, 1894", 962), ("body:8", "ACT-IX-1914", 108), ("body:33", "ACT-V-1898", 164), ("body:35", "ACT-V-1898", 164), ("body:42", "ACT-V-1908", 165), ("body:61", "ACT-V-1898", 164), ("body:72", "ACT-V-1898", 164), ("sch1:2", "ACT-XXXIX-1925", 630), ("sch1:2", "ACT-XXXIX-1925", 630), ("sch1:2", "ACT-XXXIX-1925", 630), ("sch1:2", "ACT-V-1873", 162), ("sch1:4", "ACT-XXXIX-1952", 632), ("sch1:4", "ACT-VI-1953", 199), ("sch1:4", "ORD-XXXV-1961", 933), ("sch1:9", "Apprenticeship Ordinance, 1962", 962), ("sch1:10", "ACT-XIX-2017", 374), ("sch1:14", "ACT-XV-1908", 414), ("sch1:15", "ACT-VII-1870", 214), ("sch1:30", "ACT-XXXV-1973", 638), ("sch1:39", "ACT-XIX-2017", 374), ("sch1:39", "ACT-XIX-2017", 374), ("sch1:40", "ACT-XIX-1883", 357), ("sch1:40", "ACT-XII-1884", 302), ("sch1:47", "ACT-VIII-1923", 244), ("sch1:48", "ACT-XVI-1908", 433), ("sch1:57", "Sind Irrigation Act, 1879", 962), ("sch1:57", "ACT-XIX-1883", 357), ("sch1:57", "ACT-XII-1884", 302), ("sch1:59", "ACT-XIX-2017", 374), ("sch1:59", "ACT-XIX-2017", 374), ("sch1:62", "ACT-III-1913", 53)]
def instr_830_defRefs : List (String × String × Nat) :=
  []
def instr_830 : Instr :=
  { code := "ACT-II-1899",
    title := "Stamp Act, 1899",
    year := 1899,
    sections := instr_830_sections,
    defs := instr_830_defs,
    internalRefs := instr_830_internalRefs,
    externalRefs := instr_830_externalRefs,
    defRefs := instr_830_defRefs }
theorem instr_830_missing_sec : internalMissingSectionFaults instr_830 = [] := by decide +kernel
theorem instr_830_omitted_sec : internalOmittedSectionFaults instr_830 = [] := by decide +kernel
theorem instr_830_missing_sub : internalMissingSubFaults instr_830 = [("body:50", "50", "1/d"), ("body:76A", "45", "1/2"), ("body:76A", "56", "i")] := by decide +kernel
theorem instr_830_omitted_sub : internalOmittedSubFaults instr_830 = [] := by decide +kernel
theorem instr_830_external : externalFaults statuteIndex statuteIndexTree instr_830 = [("body:2", "Indian Army Act 1911"), ("body:3", "Merchant Shipping Act, 1894"), ("body:3", "Registration of Ships Act, 1841"), ("body:7", "Merchant Shipping Act, 1894"), ("sch1:9", "Apprenticeship Ordinance, 1962"), ("sch1:57", "Sind Irrigation Act, 1879")] := by decide +kernel
theorem instr_830_defrefs : defRefFaults instr_830 = [] := by decide +kernel
theorem instr_830_dup_secs : duplicateSectionKeys instr_830 = ["sch1:55"] := by decide +kernel
def instr_830_dup_subs_expected_0 : List (String × String) := [("body:29", "a")]
theorem instr_830_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_830_sections_0, [], [], [], []⟩ = instr_830_dup_subs_expected_0 := by decide +kernel
def instr_830_dup_subs_expected_1 : List (String × String) := [("body:49", "1"), ("body:49", "2"), ("body:49", "3"), ("body:76A", "b"), ("sch1:5", "a"), ("sch1:5", "b"), ("sch1:8", "a"), ("sch1:8", "b"), ("sch1:24", "a"), ("sch1:24", "b"), ("sch1:32", "a")]
theorem instr_830_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_830_sections_1, [], [], [], []⟩ = instr_830_dup_subs_expected_1 := by decide +kernel
def instr_830_dup_subs_expected_2 : List (String × String) := [("sch1:47", "1"), ("sch1:47", "1/i"), ("sch1:47", "1/ii"), ("sch1:47", "2"), ("sch1:53", "1/a"), ("sch1:53", "1/b"), ("sch1:53", "1/c"), ("sch1:57", "a"), ("sch1:57", "b"), ("sch1:62", "1/c")]
theorem instr_830_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_830_sections_2, [], [], [], []⟩ = instr_830_dup_subs_expected_2 := by decide +kernel
theorem instr_830_dup_subs : duplicateSubPaths instr_830 = instr_830_dup_subs_expected_0 ++ (instr_830_dup_subs_expected_1 ++ (instr_830_dup_subs_expected_2)) := ((splitDupSub instr_830_sections_0 (instr_830_sections_1 ++ (instr_830_sections_2))).trans (appEq instr_830_dup_subs_0 ((splitDupSub instr_830_sections_1 (instr_830_sections_2)).trans (appEq instr_830_dup_subs_1 instr_830_dup_subs_2))))
theorem instr_830_body_gaps : bodySectionGaps instr_830 = [] := by decide +kernel

-- ORD-VI-1943: Standard Time (Interpretation of References) Ordinance, 1943
def instr_831_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩]
def instr_831_defs : List String :=
  []
def instr_831_internalRefs : List InternalRef :=
  []
def instr_831_externalRefs : List (String × String × Nat) :=
  []
def instr_831_defRefs : List (String × String × Nat) :=
  []
def instr_831 : Instr :=
  { code := "ORD-VI-1943",
    title := "Standard Time (Interpretation of References) Ordinance, 1943",
    year := 1943,
    sections := instr_831_sections,
    defs := instr_831_defs,
    internalRefs := instr_831_internalRefs,
    externalRefs := instr_831_externalRefs,
    defRefs := instr_831_defRefs }
theorem instr_831_missing_sec : internalMissingSectionFaults instr_831 = [] := by decide +kernel
theorem instr_831_omitted_sec : internalOmittedSectionFaults instr_831 = [] := by decide +kernel
theorem instr_831_missing_sub : internalMissingSubFaults instr_831 = [] := by decide +kernel
theorem instr_831_omitted_sub : internalOmittedSubFaults instr_831 = [] := by decide +kernel
theorem instr_831_external : externalFaults statuteIndex statuteIndexTree instr_831 = [] := by decide +kernel
theorem instr_831_defrefs : defRefFaults instr_831 = [] := by decide +kernel
theorem instr_831_dup_secs : duplicateSectionKeys instr_831 = [] := by decide +kernel
theorem instr_831_dup_subs : duplicateSubPaths instr_831 = [] := by decide +kernel
theorem instr_831_body_gaps : bodySectionGaps instr_831 = [] := by decide +kernel

-- ACT-IX-1939: Standards of Weight Act, 1939
def instr_832_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩]
def instr_832_defs : List String :=
  []
def instr_832_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "3", "1", 2, 0, "body"⟩, ⟨"body:5", "4", "", 3, 3, "body"⟩]
def instr_832_externalRefs : List (String × String × Nat) :=
  []
def instr_832_defRefs : List (String × String × Nat) :=
  []
def instr_832 : Instr :=
  { code := "ACT-IX-1939",
    title := "Standards of Weight Act, 1939",
    year := 1939,
    sections := instr_832_sections,
    defs := instr_832_defs,
    internalRefs := instr_832_internalRefs,
    externalRefs := instr_832_externalRefs,
    defRefs := instr_832_defRefs }
theorem instr_832_missing_sec : internalMissingSectionFaults instr_832 = [] := by decide +kernel
theorem instr_832_omitted_sec : internalOmittedSectionFaults instr_832 = [] := by decide +kernel
theorem instr_832_missing_sub : internalMissingSubFaults instr_832 = [] := by decide +kernel
theorem instr_832_omitted_sub : internalOmittedSubFaults instr_832 = [] := by decide +kernel
theorem instr_832_external : externalFaults statuteIndex statuteIndexTree instr_832 = [] := by decide +kernel
theorem instr_832_defrefs : defRefFaults instr_832 = [] := by decide +kernel
theorem instr_832_dup_secs : duplicateSectionKeys instr_832 = [] := by decide +kernel
theorem instr_832_dup_subs : duplicateSubPaths instr_832 = [] := by decide +kernel
theorem instr_832_body_gaps : bodySectionGaps instr_832 = [] := by decide +kernel

-- ORD-XXX-1978: Staple Cotton (Excise Duty) Ordinance, 1978
def instr_833_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Corporation", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:factory", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:sale price", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:staple cotton", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩]
def instr_833_defs : List String :=
  ["Board", "Corporation", "factory", "sale price", "staple cotton"]
def instr_833_internalRefs : List InternalRef :=
  []
def instr_833_externalRefs : List (String × String × Nat) :=
  [("body:2", "Central Board of Revenue Act, 1924", 962), ("body:7", "ACT-I-1944", 9)]
def instr_833_defRefs : List (String × String × Nat) :=
  []
def instr_833 : Instr :=
  { code := "ORD-XXX-1978",
    title := "Staple Cotton (Excise Duty) Ordinance, 1978",
    year := 1978,
    sections := instr_833_sections,
    defs := instr_833_defs,
    internalRefs := instr_833_internalRefs,
    externalRefs := instr_833_externalRefs,
    defRefs := instr_833_defRefs }
theorem instr_833_missing_sec : internalMissingSectionFaults instr_833 = [] := by decide +kernel
theorem instr_833_omitted_sec : internalOmittedSectionFaults instr_833 = [] := by decide +kernel
theorem instr_833_missing_sub : internalMissingSubFaults instr_833 = [] := by decide +kernel
theorem instr_833_omitted_sub : internalOmittedSubFaults instr_833 = [] := by decide +kernel
theorem instr_833_external : externalFaults statuteIndex statuteIndexTree instr_833 = [("body:2", "Central Board of Revenue Act, 1924")] := by decide +kernel
theorem instr_833_defrefs : defRefFaults instr_833 = [] := by decide +kernel
theorem instr_833_dup_secs : duplicateSectionKeys instr_833 = [] := by decide +kernel
theorem instr_833_dup_subs : duplicateSubPaths instr_833 = [] := by decide +kernel
theorem instr_833_body_gaps : bodySectionGaps instr_833 = [] := by decide +kernel

end PkLaw.Gen
