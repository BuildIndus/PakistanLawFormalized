-- shard-weight: 24654 heavy=false
-- Generated shard pk-acts-23 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ORD-LI-1959, ACT-XXVIII-1957, ACT-VI-2017, ACT-LIX-1973, ORD-XXII-1970, ORD-XX-1979, ORD-XX-1965-2, ACT-XXIV-1950, ORD-XXXV-1961, ORD-III-2001, ACT-XXXVII-2026, ORD-IX-2025, ORD-XVII-1961, ORD-XVII-1961-2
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

-- ORD-LI-1959: Pakistan Military Academy (Degrees and Certificates) Ordinance, 1959
def instr_639_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academy", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:certificate", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:degree", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"sch1", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partI/1", .inForce, []⟩,
   ⟨"sch1", "partI/2", .inForce, []⟩,
   ⟨"sch1", "partII", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partII/1", .inForce, []⟩,
   ⟨"sch1", "partII/2", .inForce, []⟩]
def instr_639_defs : List String :=
  ["Academy", "certificate", "degree"]
def instr_639_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩]
def instr_639_externalRefs : List (String × String × Nat) :=
  [("body:3", "Pakistan Military Academy (Degrees and Certificates) (Amendment) Ordinance, 1962", 962)]
def instr_639_defRefs : List (String × String × Nat) :=
  []
def instr_639 : Instr :=
  { code := "ORD-LI-1959",
    title := "Pakistan Military Academy (Degrees and Certificates) Ordinance, 1959",
    year := 1959,
    sections := instr_639_sections,
    defs := instr_639_defs,
    internalRefs := instr_639_internalRefs,
    externalRefs := instr_639_externalRefs,
    defRefs := instr_639_defRefs }
theorem instr_639_missing_sec : internalMissingSectionFaults instr_639 = [] := by decide +kernel
theorem instr_639_omitted_sec : internalOmittedSectionFaults instr_639 = [] := by decide +kernel
theorem instr_639_missing_sub : internalMissingSubFaults instr_639 = [] := by decide +kernel
theorem instr_639_omitted_sub : internalOmittedSubFaults instr_639 = [] := by decide +kernel
theorem instr_639_external : externalFaults statuteIndex statuteIndexTree instr_639 = [("body:3", "Pakistan Military Academy (Degrees and Certificates) (Amendment) Ordinance, 1962")] := by decide +kernel
theorem instr_639_defrefs : defRefFaults instr_639 = [] := by decide +kernel
theorem instr_639_dup_secs : duplicateSectionKeys instr_639 = [] := by decide +kernel
theorem instr_639_dup_subs : duplicateSubPaths instr_639 = [] := by decide +kernel
theorem instr_639_body_gaps : bodySectionGaps instr_639 = [] := by decide +kernel

-- ACT-XXVIII-1957: Pakistan Names and Emblems (Prevention of Unauthorized Use) Act, 1957
def instr_640_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:competent authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:design", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:emblem", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:name", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:patent", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:trade-mark", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩]
def instr_640_defs : List String :=
  ["competent authority", "design", "emblem", "name", "patent", "trade-mark"]
def instr_640_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩]
def instr_640_externalRefs : List (String × String × Nat) :=
  [("body:2", "Patents and Designs Act, 1911", 962), ("body:2", "Patents and Designs Act, 1911", 962), ("body:2", "Trade Marks Act, 1940", 962)]
def instr_640_defRefs : List (String × String × Nat) :=
  []
def instr_640 : Instr :=
  { code := "ACT-XXVIII-1957",
    title := "Pakistan Names and Emblems (Prevention of Unauthorized Use) Act, 1957",
    year := 1957,
    sections := instr_640_sections,
    defs := instr_640_defs,
    internalRefs := instr_640_internalRefs,
    externalRefs := instr_640_externalRefs,
    defRefs := instr_640_defRefs }
theorem instr_640_missing_sec : internalMissingSectionFaults instr_640 = [] := by decide +kernel
theorem instr_640_omitted_sec : internalOmittedSectionFaults instr_640 = [] := by decide +kernel
theorem instr_640_missing_sub : internalMissingSubFaults instr_640 = [] := by decide +kernel
theorem instr_640_omitted_sub : internalOmittedSubFaults instr_640 = [] := by decide +kernel
theorem instr_640_external : externalFaults statuteIndex statuteIndexTree instr_640 = [("body:2", "Patents and Designs Act, 1911"), ("body:2", "Patents and Designs Act, 1911"), ("body:2", "Trade Marks Act, 1940")] := by decide +kernel
theorem instr_640_defrefs : defRefFaults instr_640 = [] := by decide +kernel
theorem instr_640_dup_secs : duplicateSectionKeys instr_640 = [] := by decide +kernel
theorem instr_640_dup_subs : duplicateSubPaths instr_640 = [] := by decide +kernel
theorem instr_640_body_gaps : bodySectionGaps instr_640 = [] := by decide +kernel

-- ACT-VI-2017: Pakistan National Accreditation Council (PNAC) Act, 2017
def instr_641_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Conformity Assessment Body", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Director-General", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Executive Committee", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:MLA", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:MRA", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_641_defs : List String :=
  ["Board", "Chairman", "Conformity Assessment Body", "Council", "Director-General", "Executive Committee", "MLA", "MRA", "prescribed", "rules"]
def instr_641_internalRefs : List InternalRef :=
  [⟨"body:2", "7", "", 6, 11, "body"⟩, ⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:2", "11", "", 10, 6, "body"⟩, ⟨"body:2", "26", "", 25, 0, "body"⟩, ⟨"body:13", "8", "c", 7, 2, "body"⟩, ⟨"body:14", "24", "a", 23, 0, "body"⟩, ⟨"body:17", "18", "", 17, 2, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:18", "17", "", 16, 2, "body"⟩, ⟨"body:18", "17", "2", 16, 1, "body"⟩, ⟨"body:20", "17", "", 16, 2, "body"⟩, ⟨"body:20", "18", "", 17, 2, "body"⟩]
def instr_641_externalRefs : List (String × String × Nat) :=
  [("body:20", "ACT-V-1898", 164), ("body:23", "ACT-XLV-1860", 399)]
def instr_641_defRefs : List (String × String × Nat) :=
  []
def instr_641 : Instr :=
  { code := "ACT-VI-2017",
    title := "Pakistan National Accreditation Council (PNAC) Act, 2017",
    year := 2017,
    sections := instr_641_sections,
    defs := instr_641_defs,
    internalRefs := instr_641_internalRefs,
    externalRefs := instr_641_externalRefs,
    defRefs := instr_641_defRefs }
theorem instr_641_missing_sec : internalMissingSectionFaults instr_641 = [] := by decide +kernel
theorem instr_641_omitted_sec : internalOmittedSectionFaults instr_641 = [] := by decide +kernel
theorem instr_641_missing_sub : internalMissingSubFaults instr_641 = [] := by decide +kernel
theorem instr_641_omitted_sub : internalOmittedSubFaults instr_641 = [] := by decide +kernel
theorem instr_641_external : externalFaults statuteIndex statuteIndexTree instr_641 = [] := by decide +kernel
theorem instr_641_defrefs : defRefFaults instr_641 = [] := by decide +kernel
theorem instr_641_dup_secs : duplicateSectionKeys instr_641 = [] := by decide +kernel
theorem instr_641_dup_subs : duplicateSubPaths instr_641 = [] := by decide +kernel
theorem instr_641_body_gaps : bodySectionGaps instr_641 = [] := by decide +kernel

-- ACT-LIX-1973: Pakistan National Council of the Arts Act, 1973
def instr_642_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:artistic activity", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Director-General", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩]
def instr_642_defs : List String :=
  ["artistic activity", "Board", "Chairman", "Council", "Director-General"]
def instr_642_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 18, "body"⟩, ⟨"body:2", "3", "", 2, 2, "body"⟩]
def instr_642_externalRefs : List (String × String × Nat) :=
  [("body:9", "ORD-X-1961", 775)]
def instr_642_defRefs : List (String × String × Nat) :=
  []
def instr_642 : Instr :=
  { code := "ACT-LIX-1973",
    title := "Pakistan National Council of the Arts Act, 1973",
    year := 1973,
    sections := instr_642_sections,
    defs := instr_642_defs,
    internalRefs := instr_642_internalRefs,
    externalRefs := instr_642_externalRefs,
    defRefs := instr_642_defRefs }
theorem instr_642_missing_sec : internalMissingSectionFaults instr_642 = [] := by decide +kernel
theorem instr_642_omitted_sec : internalOmittedSectionFaults instr_642 = [] := by decide +kernel
theorem instr_642_missing_sub : internalMissingSubFaults instr_642 = [] := by decide +kernel
theorem instr_642_omitted_sub : internalOmittedSubFaults instr_642 = [] := by decide +kernel
theorem instr_642_external : externalFaults statuteIndex statuteIndexTree instr_642 = [] := by decide +kernel
theorem instr_642_defrefs : defRefFaults instr_642 = [] := by decide +kernel
theorem instr_642_dup_secs : duplicateSectionKeys instr_642 = [] := by decide +kernel
theorem instr_642_dup_subs : duplicateSubPaths instr_642 = [] := by decide +kernel
theorem instr_642_body_gaps : bodySectionGaps instr_642 = [] := by decide +kernel

-- ORD-XXII-1970: Pakistan National Service Ordinance, 1970
def instr_643_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:employer", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:essential service", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:establishment", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:matriculate", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:national service", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "8A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩]
def instr_643_defs : List String :=
  ["employer", "essential service", "establishment", "matriculate", "national service", "prescribed"]
def instr_643_internalRefs : List InternalRef :=
  [⟨"body:2", "5", "4", 4, 6, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "2", 2, 1, "body"⟩, ⟨"body:3", "3", "3", 2, 2, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "4", "", 3, 2, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩, ⟨"body:5", "5", "3", 4, 5, "body"⟩, ⟨"body:7", "6", "a", 5, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:8", "6", "b", 5, 1, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "2", 7, 1, "body"⟩, ⟨"body:8A", "5", "1", 4, 0, "body"⟩, ⟨"body:8A", "7", "1", 6, 0, "body"⟩, ⟨"body:8A", "8", "1", 7, 0, "body"⟩, ⟨"body:8A", "8A", "1", 8, 0, "body"⟩, ⟨"body:9", "3", "2", 2, 1, "body"⟩, ⟨"body:9", "3", "3", 2, 2, "body"⟩, ⟨"body:9", "4", "", 3, 2, "body"⟩, ⟨"body:9", "5", "2/b", 4, 3, "body"⟩, ⟨"body:9", "5", "2/c", 4, 4, "body"⟩, ⟨"body:10", "9", "", 9, 4, "body"⟩, ⟨"body:12", "9", "", 9, 4, "body"⟩, ⟨"body:13", "7", "", 6, 4, "body"⟩, ⟨"body:14", "3", "2", 2, 1, "body"⟩, ⟨"body:14", "3", "3", 2, 2, "body"⟩, ⟨"body:14", "5", "1", 4, 0, "body"⟩, ⟨"body:14", "7", "1", 6, 0, "body"⟩, ⟨"body:14", "8", "1", 7, 0, "body"⟩, ⟨"body:14", "10", "", 10, 0, "body"⟩, ⟨"body:14", "12", "", 12, 0, "body"⟩, ⟨"body:14", "13", "", 13, 2, "body"⟩, ⟨"body:14", "14", "1", 14, 0, "body"⟩, ⟨"body:14", "14", "1", 14, 0, "body"⟩, ⟨"body:14", "14", "1", 14, 0, "body"⟩, ⟨"body:14", "14", "3", 14, 10, "body"⟩, ⟨"body:15", "5", "1", 4, 0, "body"⟩, ⟨"body:15", "7", "1", 6, 0, "body"⟩, ⟨"body:15", "8", "1", 7, 0, "body"⟩, ⟨"body:15", "9", "", 9, 4, "body"⟩, ⟨"body:15", "7", "1", 6, 0, "body"⟩]
def instr_643_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-XXXIX-1952", 632), ("body:7", "ORD-XXXV-1961", 933), ("body:7", "ACT-VI-1953", 199), ("body:15", "ACT-VI-1953", 199)]
def instr_643_defRefs : List (String × String × Nat) :=
  []
def instr_643 : Instr :=
  { code := "ORD-XXII-1970",
    title := "Pakistan National Service Ordinance, 1970",
    year := 1970,
    sections := instr_643_sections,
    defs := instr_643_defs,
    internalRefs := instr_643_internalRefs,
    externalRefs := instr_643_externalRefs,
    defRefs := instr_643_defRefs }
theorem instr_643_missing_sec : internalMissingSectionFaults instr_643 = [] := by decide +kernel
theorem instr_643_omitted_sec : internalOmittedSectionFaults instr_643 = [] := by decide +kernel
theorem instr_643_missing_sub : internalMissingSubFaults instr_643 = [] := by decide +kernel
theorem instr_643_omitted_sub : internalOmittedSubFaults instr_643 = [] := by decide +kernel
theorem instr_643_external : externalFaults statuteIndex statuteIndexTree instr_643 = [] := by decide +kernel
theorem instr_643_defrefs : defRefFaults instr_643 = [] := by decide +kernel
theorem instr_643_dup_secs : duplicateSectionKeys instr_643 = [] := by decide +kernel
theorem instr_643_dup_subs : duplicateSubPaths instr_643 = [] := by decide +kernel
theorem instr_643_body_gaps : bodySectionGaps instr_643 = [] := by decide +kernel

-- ORD-XX-1979: Pakistan National Shipping Corporation (PNSC) Ordinance, 1979
def instr_644_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:appointed Director", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Corporation", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"ea", .inForce⟩, ⟨"def:division concerned", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"i/ia", .inForce⟩, ⟨"def:SOE Act", .inForce⟩, ⟨"j", .omitted⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partA", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partA/2", .inForce, []⟩,
   ⟨"sch1", "partA/2", .inForce, []⟩,
   ⟨"sch1", "partB", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"31", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch1", "partB/1", .inForce, []⟩,
   ⟨"sch1", "partB/2", .inForce, []⟩,
   ⟨"sch1", "partB/3", .inForce, []⟩,
   ⟨"sch1", "partB/4", .inForce, []⟩,
   ⟨"sch1", "partB/1", .inForce, []⟩,
   ⟨"sch1", "partB/2", .inForce, []⟩,
   ⟨"sch1", "partB/31", .inForce, []⟩,
   ⟨"sch1", "partB/3", .inForce, []⟩,
   ⟨"sch1", "partB/4", .inForce, []⟩,
   ⟨"sch1", "partB/5", .inForce, []⟩,
   ⟨"sch1", "partB/6", .inForce, []⟩,
   ⟨"sch1", "partB/1", .inForce, []⟩,
   ⟨"sch1", "partB/2", .inForce, []⟩,
   ⟨"sch1", "partB/3", .inForce, []⟩,
   ⟨"sch1", "partB/4", .inForce, []⟩,
   ⟨"sch2", "1", .inForce, []⟩,
   ⟨"sch2", "2", .inForce, []⟩]
def instr_644_defs : List String :=
  ["appointed Director", "Board", "Corporation", "Director", "division concerned", "prescribed", "regulations", "rules", "SOE Act"]
def instr_644_internalRefs : List InternalRef :=
  [⟨"body:2", "14", "1/a", 13, 2, "body"⟩, ⟨"body:2", "14", "", 13, 12, "body"⟩, ⟨"body:2", "5", "", 4, 2, "body"⟩, ⟨"body:2", "39", "", 38, 0, "body"⟩, ⟨"body:2", "38", "", 37, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "6", "2/a", 5, 2, "body"⟩, ⟨"body:6", "6", "2/b", 5, 3, "body"⟩, ⟨"body:6", "6", "2/c", 5, 4, "body"⟩, ⟨"body:6", "6", "2/d", 5, 5, "body"⟩, ⟨"body:6", "6", "2/e", 5, 6, "body"⟩, ⟨"body:6", "6", "2/f", 5, 7, "body"⟩, ⟨"body:6", "6", "2/g", 5, 8, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:9", "9", "3", 8, 2, "body"⟩, ⟨"body:10", "9", "", 8, 5, "body"⟩, ⟨"body:11", "9", "4", 8, 3, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩, ⟨"body:12", "9", "", 8, 5, "body"⟩, ⟨"body:14", "14", "1/e", 13, 6, "body"⟩, ⟨"body:14", "14", "1/e", 13, 6, "body"⟩, ⟨"body:16", "16", "1/b", 15, 2, "body"⟩, ⟨"body:17", "14", "3", 13, 9, "body"⟩, ⟨"body:22", "24", "", 23, 0, "body"⟩, ⟨"body:30", "30", "1", 29, 0, "body"⟩, ⟨"body:30", "30", "1", 29, 0, "body"⟩, ⟨"body:36", "36", "1", 35, 0, "body"⟩, ⟨"sch1:partB/4", "30", "", 29, 5, "body"⟩, ⟨"sch1:partB/6", "31", "", 30, 0, "body"⟩, ⟨"sch1:partB/4", "33", "", 32, 3, "body"⟩]
def instr_644_externalRefs : List (String × String × Nat) :=
  [("body:2", "Operations Act, 2023", 962), ("body:3", "ORD-VI-1968", 755), ("body:4", "National Shipping Corporation Ordinance, 1963", 962), ("body:4", "Pakistan Shipping Corporation Act, 1976", 962), ("body:6", "Merchant Shipping Act, 1923", 962), ("body:8", "Pakistan Shipping Corporation Act, 1976", 962), ("body:12", "Insurance Act, 1938", 962), ("body:12", "ACT-II-1882", 23), ("body:27", "ACT-VII-1947", 222), ("body:27", "ACT-XXXIII-1956", 617), ("body:30", "ORD-X-1961", 775), ("body:30", "Companies Act, 1913", 962), ("body:30", "Securities and Exchange Ordinance, 1969", 962), ("body:31", "Companies Act, 1913", 962), ("body:31", "Securities and Exchange Ordinance, 1969", 962), ("body:36", "ACT-XIX-1925", 359), ("body:41", "National Shipping Corporation Ordinance, 1963", 962), ("body:41", "Pakistan Shipping Corporation Act, 1976", 962), ("sch1:partB", "Pakistan Shipping Corporation Act, 1976", 962), ("sch1:partB", "Pakistan Shipping Corporation Act, 1976", 962), ("sch1:partB", "Pakistan Shipping Corporation Act, 1976", 962), ("sch1:partB", "Pakistan Shipping Corporation Act, 1976", 962), ("sch1:partB/1", "ORD-X-1961", 775), ("sch1:partB/4", "Companies Act, 1913", 962)]
def instr_644_defRefs : List (String × String × Nat) :=
  []
def instr_644 : Instr :=
  { code := "ORD-XX-1979",
    title := "Pakistan National Shipping Corporation (PNSC) Ordinance, 1979",
    year := 1979,
    sections := instr_644_sections,
    defs := instr_644_defs,
    internalRefs := instr_644_internalRefs,
    externalRefs := instr_644_externalRefs,
    defRefs := instr_644_defRefs }
theorem instr_644_missing_sec : internalMissingSectionFaults instr_644 = [] := by decide +kernel
theorem instr_644_omitted_sec : internalOmittedSectionFaults instr_644 = [] := by decide +kernel
theorem instr_644_missing_sub : internalMissingSubFaults instr_644 = [] := by decide +kernel
theorem instr_644_omitted_sub : internalOmittedSubFaults instr_644 = [] := by decide +kernel
theorem instr_644_external : externalFaults statuteIndex statuteIndexTree instr_644 = [("body:2", "Operations Act, 2023"), ("body:4", "National Shipping Corporation Ordinance, 1963"), ("body:4", "Pakistan Shipping Corporation Act, 1976"), ("body:6", "Merchant Shipping Act, 1923"), ("body:8", "Pakistan Shipping Corporation Act, 1976"), ("body:12", "Insurance Act, 1938"), ("body:30", "Companies Act, 1913"), ("body:30", "Securities and Exchange Ordinance, 1969"), ("body:31", "Companies Act, 1913"), ("body:31", "Securities and Exchange Ordinance, 1969"), ("body:41", "National Shipping Corporation Ordinance, 1963"), ("body:41", "Pakistan Shipping Corporation Act, 1976"), ("sch1:partB", "Pakistan Shipping Corporation Act, 1976"), ("sch1:partB", "Pakistan Shipping Corporation Act, 1976"), ("sch1:partB", "Pakistan Shipping Corporation Act, 1976"), ("sch1:partB", "Pakistan Shipping Corporation Act, 1976"), ("sch1:partB/4", "Companies Act, 1913")] := by decide +kernel
theorem instr_644_defrefs : defRefFaults instr_644 = [] := by decide +kernel
theorem instr_644_dup_secs : duplicateSectionKeys instr_644 = ["sch1:partA/2", "sch1:partB/1", "sch1:partB/2", "sch1:partB/3", "sch1:partB/4", "sch1:partB/1", "sch1:partB/2", "sch1:partB/3", "sch1:partB/4"] := by decide +kernel
theorem instr_644_dup_subs : duplicateSubPaths instr_644 = [("body:14", "1")] := by decide +kernel
theorem instr_644_body_gaps : bodySectionGaps instr_644 = [] := by decide +kernel

-- ORD-XX-1965-2: Pakistan Naval Academy (Award of Degrees) Ordinance, 1965
def instr_645_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Cadet-entry Officer", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:prescribed course", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "3A", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩]
def instr_645_defs : List String :=
  ["Cadet-entry Officer", "prescribed course"]
def instr_645_internalRefs : List InternalRef :=
  [⟨"body:3A", "3", "", 2, 0, "body"⟩]
def instr_645_externalRefs : List (String × String × Nat) :=
  []
def instr_645_defRefs : List (String × String × Nat) :=
  []
def instr_645 : Instr :=
  { code := "ORD-XX-1965-2",
    title := "Pakistan Naval Academy (Award of Degrees) Ordinance, 1965",
    year := 1965,
    sections := instr_645_sections,
    defs := instr_645_defs,
    internalRefs := instr_645_internalRefs,
    externalRefs := instr_645_externalRefs,
    defRefs := instr_645_defRefs }
theorem instr_645_missing_sec : internalMissingSectionFaults instr_645 = [] := by decide +kernel
theorem instr_645_omitted_sec : internalOmittedSectionFaults instr_645 = [] := by decide +kernel
theorem instr_645_missing_sub : internalMissingSubFaults instr_645 = [] := by decide +kernel
theorem instr_645_omitted_sub : internalOmittedSubFaults instr_645 = [] := by decide +kernel
theorem instr_645_external : externalFaults statuteIndex statuteIndexTree instr_645 = [] := by decide +kernel
theorem instr_645_defrefs : defRefFaults instr_645 = [] := by decide +kernel
theorem instr_645_dup_secs : duplicateSectionKeys instr_645 = [] := by decide +kernel
theorem instr_645_dup_subs : duplicateSubPaths instr_645 = [] := by decide +kernel
theorem instr_645_body_gaps : bodySectionGaps instr_645 = [] := by decide +kernel

-- ACT-XXIV-1950: Pakistan Navy (Extension of Service) Act, 1950
def instr_646_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_646_defs : List String :=
  []
def instr_646_internalRefs : List InternalRef :=
  []
def instr_646_externalRefs : List (String × String × Nat) :=
  []
def instr_646_defRefs : List (String × String × Nat) :=
  []
def instr_646 : Instr :=
  { code := "ACT-XXIV-1950",
    title := "Pakistan Navy (Extension of Service) Act, 1950",
    year := 1950,
    sections := instr_646_sections,
    defs := instr_646_defs,
    internalRefs := instr_646_internalRefs,
    externalRefs := instr_646_externalRefs,
    defRefs := instr_646_defRefs }
theorem instr_646_missing_sec : internalMissingSectionFaults instr_646 = [] := by decide +kernel
theorem instr_646_omitted_sec : internalOmittedSectionFaults instr_646 = [] := by decide +kernel
theorem instr_646_missing_sub : internalMissingSubFaults instr_646 = [] := by decide +kernel
theorem instr_646_omitted_sub : internalOmittedSubFaults instr_646 = [] := by decide +kernel
theorem instr_646_external : externalFaults statuteIndex statuteIndexTree instr_646 = [] := by decide +kernel
theorem instr_646_defrefs : defRefFaults instr_646 = [] := by decide +kernel
theorem instr_646_dup_secs : duplicateSectionKeys instr_646 = [] := by decide +kernel
theorem instr_646_dup_subs : duplicateSubPaths instr_646 = [] := by decide +kernel
theorem instr_646_body_gaps : bodySectionGaps instr_646 = [] := by decide +kernel

-- ORD-XXXV-1961: Pakistan Navy Ordinance, 1961
def instr_647_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"i/a", .inForce⟩, ⟨"i/b", .inForce⟩, ⟨"i/c", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:armed forces", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:civil offence", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:civil prison", .inForce⟩, ⟨"iva", .inForce⟩, ⟨"v", .inForce⟩, ⟨"va", .inForce⟩, ⟨"def:chief petty officer", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:commanding officer", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:court-martial", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:criminal court", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:enemy", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:flag officer", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiiia", .inForce⟩, ⟨"def:Islamic law", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:Judge Advocate General", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:long imprisonment", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:naval custody", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:naval establishment", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:naval law", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:naval reserve forces", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:naval reward", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:naval ship", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:naval vessel", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:navy", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:notification", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:offence", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:officer", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"def:provost-marshal", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"xxxiia", .inForce⟩, ⟨"def:sailor", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"def:service law", .inForce⟩, ⟨"xxxv", .inForce⟩, ⟨"def:short imprisonment", .inForce⟩, ⟨"xxxvi", .inForce⟩, ⟨"def:subordinate officer", .inForce⟩, ⟨"xxxviii", .inForce⟩]⟩,
   ⟨"body", "4A", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "14A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14C", .inForce, []⟩,
   ⟨"body", "14D", .omitted, []⟩,
   ⟨"body", "14E", .omitted, []⟩,
   ⟨"body", "14F", .omitted, []⟩,
   ⟨"body", "15", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"i", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/ii", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"iii", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"iv", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"expl", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/vi", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"vii", .inForce⟩]⟩]
def instr_647_sections_1 : List Section :=
  [⟨"body", "53", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/viii", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/ix", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/xi", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"c/xii", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, []⟩,
   ⟨"body", "67", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, []⟩,
   ⟨"body", "72", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, []⟩,
   ⟨"body", "75", .inForce, [⟨"xiii", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, [⟨"xiv", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "79", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "81", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8A", .inForce⟩, ⟨"8A/prov", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "82", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, []⟩,
   ⟨"body", "84", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "85", .inForce, []⟩,
   ⟨"body", "86", .inForce, []⟩,
   ⟨"body", "87", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "88", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "89", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "90", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "92", .inForce, []⟩,
   ⟨"body", "93", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "94", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "95", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "96", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "97", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "98", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "99", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "99A", .inForce, []⟩,
   ⟨"body", "100", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "101", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "102", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "103", .inForce, []⟩,
   ⟨"body", "104", .inForce, []⟩,
   ⟨"body", "105", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "106", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "107", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "108", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩]
def instr_647_sections_2 : List Section :=
  [⟨"body", "109", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "110", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "111", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "112", .inForce, []⟩,
   ⟨"body", "113", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "114", .inForce, []⟩,
   ⟨"body", "115", .inForce, []⟩,
   ⟨"body", "116", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "117", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "118", .inForce, []⟩,
   ⟨"body", "119", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "120", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "121", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "122", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "123", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "124", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "125", .inForce, []⟩,
   ⟨"body", "126", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"body", "127", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "128", .inForce, []⟩,
   ⟨"body", "129", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "130", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "131", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "131A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "132", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "133", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "134", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "135", .inForce, []⟩,
   ⟨"body", "136", .inForce, []⟩,
   ⟨"body", "137", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "138", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "138A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"3/vi", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "139", .inForce, []⟩,
   ⟨"body", "140", .inForce, []⟩,
   ⟨"body", "141", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "142", .inForce, []⟩,
   ⟨"body", "143", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "143A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "144", .inForce, []⟩,
   ⟨"body", "144A", .inForce, []⟩,
   ⟨"body", "145", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "146", .inForce, []⟩,
   ⟨"body", "147", .inForce, []⟩,
   ⟨"body", "148", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "149", .inForce, []⟩,
   ⟨"body", "150", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "151", .inForce, []⟩,
   ⟨"body", "152", .inForce, []⟩,
   ⟨"body", "153", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "154", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "155", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "156", .inForce, []⟩,
   ⟨"body", "157", .inForce, []⟩,
   ⟨"body", "158", .inForce, []⟩,
   ⟨"body", "159", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "160", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "161", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "162", .inForce, []⟩,
   ⟨"body", "163", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "164", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "165", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "166", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "167", .inForce, []⟩,
   ⟨"body", "168", .inForce, [⟨"1", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "169", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "170", .inForce, []⟩,
   ⟨"body", "171", .inForce, []⟩,
   ⟨"body", "172", .inForce, []⟩,
   ⟨"body", "173", .inForce, []⟩,
   ⟨"body", "174", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "175", .inForce, []⟩,
   ⟨"body", "176", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:service and other debts in ship or naval establishment", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:representation", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:representative", .inForce⟩]⟩]
def instr_647_sections_3 : List Section :=
  [⟨"body", "177", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "178", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "179", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"body", "182", .inForce, []⟩,
   ⟨"body", "183", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "184", .inForce, []⟩,
   ⟨"body", "185", .inForce, []⟩,
   ⟨"body", "186", .inForce, []⟩]
def instr_647_sections : List Section :=
  instr_647_sections_0 ++ (instr_647_sections_1 ++ (instr_647_sections_2 ++ (instr_647_sections_3)))
def instr_647_defs : List String :=
  ["armed forces", "civil offence", "civil prison", "chief petty officer", "commanding officer", "court-martial", "criminal court", "enemy", "flag officer", "Government", "Islamic law", "Judge Advocate General", "long imprisonment", "naval custody", "naval establishment", "naval law", "naval reserve forces", "naval reward", "naval ship", "naval vessel", "navy", "notification", "offence", "officer", "prescribed", "provost-marshal", "regulations", "rules", "sailor", "service law", "short imprisonment", "subordinate officer", "service and other debts in ship or naval establishment", "representation", "representative"]
def instr_647_internalRefs : List InternalRef :=
  [⟨"body:4", "45", "", 51, 0, "body"⟩, ⟨"body:4", "58", "", 64, 0, "body"⟩, ⟨"body:4", "36", "", 42, 5, "body"⟩, ⟨"body:6", "2", "2/c", 1, 10, "body"⟩, ⟨"body:6", "6", "1", 6, 0, "body"⟩, ⟨"body:9", "4", "i", 3, 0, "body"⟩, ⟨"body:15", "14A", "", 15, 2, "body"⟩, ⟨"body:15", "14B", "", 16, 2, "body"⟩, ⟨"body:15", "14C", "", 17, 0, "body"⟩, ⟨"body:15", "14D", "", 18, 0, "body"⟩, ⟨"body:15", "14E", "", 19, 0, "body"⟩, ⟨"body:15", "14F", "", 20, 0, "body"⟩, ⟨"body:19", "19", "2", 25, 1, "body"⟩, ⟨"body:63", "63", "a", 69, 0, "body"⟩, ⟨"body:63", "63", "b", 69, 1, "body"⟩, ⟨"body:63", "63", "c", 69, 2, "body"⟩, ⟨"body:72", "23", "", 29, 0, "body"⟩, ⟨"body:73", "73", "1", 79, 0, "body"⟩, ⟨"body:76", "80", "", 86, 22, "body"⟩, ⟨"body:78", "79", "", 85, 3, "body"⟩, ⟨"body:78", "2", "3", 1, 11, "body"⟩, ⟨"body:80", "80", "1", 86, 0, "body"⟩, ⟨"body:81", "80", "1", 86, 0, "body"⟩, ⟨"body:81", "81", "1", 87, 0, "body"⟩, ⟨"body:81", "81", "4", 87, 8, "body"⟩, ⟨"body:88", "86", "", 92, 0, "body"⟩, ⟨"body:89", "89", "2/c", 95, 4, "body"⟩, ⟨"body:94", "94", "2", 100, 1, "body"⟩, ⟨"body:94", "94", "3", 100, 2, "body"⟩, ⟨"body:102", "102", "1", 109, 0, "body"⟩, ⟨"body:102", "102", "1", 109, 0, "body"⟩, ⟨"body:102", "102", "4", 109, 3, "body"⟩, ⟨"body:105", "63", "", 69, 6, "body"⟩, ⟨"body:105", "105", "2", 112, 1, "body"⟩, ⟨"body:105", "105", "1", 112, 0, "body"⟩, ⟨"body:105", "105", "2", 112, 1, "body"⟩, ⟨"body:106", "63", "", 69, 6, "body"⟩, ⟨"body:106", "106", "3", 113, 2, "body"⟩, ⟨"body:106", "106", "2", 113, 1, "body"⟩, ⟨"body:106", "106", "2", 113, 1, "body"⟩, ⟨"body:107", "107", "1", 114, 0, "body"⟩, ⟨"body:107", "107", "2", 114, 1, "body"⟩, ⟨"body:109", "99", "2", 105, 4, "body"⟩, ⟨"body:111", "109", "", 116, 5, "body"⟩, ⟨"body:113", "78", "", 84, 6, "body"⟩, ⟨"body:113", "79", "", 85, 3, "body"⟩, ⟨"body:113", "78", "", 84, 6, "body"⟩, ⟨"body:113", "79", "", 85, 3, "body"⟩, ⟨"body:116", "116", "1", 123, 0, "body"⟩, ⟨"body:122", "102", "", 109, 9, "body"⟩, ⟨"body:122", "103", "", 110, 0, "body"⟩, ⟨"body:123", "123", "2", 130, 1, "body"⟩, ⟨"body:123", "123", "2", 130, 1, "body"⟩, ⟨"body:123", "123", "4", 130, 3, "body"⟩, ⟨"body:124", "123", "", 130, 5, "body"⟩, ⟨"body:124", "123", "4", 130, 3, "body"⟩, ⟨"body:124", "123", "5", 130, 4, "body"⟩, ⟨"body:125", "124", "", 131, 2, "body"⟩, ⟨"body:126", "123", "4", 130, 3, "body"⟩, ⟨"body:126", "124", "b", 131, 1, "body"⟩, ⟨"body:127", "123", "4", 130, 3, "body"⟩, ⟨"body:129", "129", "1", 136, 0, "body"⟩, ⟨"body:133", "99", "", 105, 7, "body"⟩, ⟨"body:137", "137", "1", 145, 0, "body"⟩, ⟨"body:137", "137", "1", 145, 0, "body"⟩, ⟨"body:137", "137", "2", 145, 3, "body"⟩, ⟨"body:137", "137", "3", 145, 6, "body"⟩, ⟨"body:138", "138", "1", 146, 0, "body"⟩, ⟨"body:138", "138", "1", 146, 0, "body"⟩, ⟨"body:138A", "138A", "3/iii", 147, 5, "body"⟩, ⟨"body:138A", "138A", "3/iv", 147, 6, "body"⟩, ⟨"body:138A", "138A", "3/vi", 147, 8, "body"⟩, ⟨"body:146", "143", "", 152, 1, "body"⟩, ⟨"body:146", "144", "", 154, 0, "body"⟩, ⟨"body:151", "150", "", 161, 6, "body"⟩, ⟨"body:155", "155", "1", 166, 0, "body"⟩, ⟨"body:155", "155", "1", 166, 0, "body"⟩, ⟨"body:155", "155", "2", 166, 2, "body"⟩, ⟨"body:156", "155", "", 166, 4, "body"⟩, ⟨"body:157", "155", "", 166, 4, "body"⟩, ⟨"body:159", "155", "", 166, 4, "body"⟩, ⟨"body:160", "155", "", 166, 4, "body"⟩, ⟨"body:160", "155", "", 166, 4, "body"⟩, ⟨"body:160", "155", "", 166, 4, "body"⟩, ⟨"body:161", "159", "", 170, 2, "body"⟩, ⟨"body:161", "160", "", 171, 2, "body"⟩, ⟨"body:162", "155", "", 166, 4, "body"⟩, ⟨"body:162", "159", "", 170, 2, "body"⟩, ⟨"body:163", "155", "", 166, 4, "body"⟩, ⟨"body:163", "159", "", 170, 2, "body"⟩, ⟨"body:164", "164", "1", 175, 0, "body"⟩, ⟨"body:164", "164", "2", 175, 1, "body"⟩, ⟨"body:164", "164", "3", 175, 2, "body"⟩, ⟨"body:164", "164", "1", 175, 0, "body"⟩, ⟨"body:164", "164", "2", 175, 1, "body"⟩, ⟨"body:165", "164", "", 175, 8, "body"⟩, ⟨"body:166", "164", "", 175, 8, "body"⟩, ⟨"body:166", "165", "", 176, 1, "body"⟩, ⟨"body:166", "164", "2", 175, 1, "body"⟩, ⟨"body:166", "164", "3", 175, 2, "body"⟩, ⟨"body:166", "164", "4", 175, 3, "body"⟩, ⟨"body:166", "164", "5", 175, 4, "body"⟩, ⟨"body:167", "168", "", 179, 11, "body"⟩, ⟨"body:167", "173", "", 184, 0, "body"⟩, ⟨"body:168", "168", "1", 179, 0, "body"⟩, ⟨"body:168", "168", "2", 179, 2, "body"⟩, ⟨"body:168", "168", "3", 179, 3, "body"⟩, ⟨"body:168", "168", "4", 179, 4, "body"⟩, ⟨"body:169", "168", "6", 179, 6, "body"⟩, ⟨"body:170", "168", "", 179, 11, "body"⟩, ⟨"body:170", "169", "", 180, 3, "body"⟩, ⟨"body:171", "168", "", 179, 11, "body"⟩, ⟨"body:171", "169", "", 180, 3, "body"⟩, ⟨"body:171", "170", "", 181, 0, "body"⟩, ⟨"body:172", "168", "", 179, 11, "body"⟩, ⟨"body:173", "168", "6", 179, 6, "body"⟩, ⟨"body:173", "168", "", 179, 11, "body"⟩, ⟨"body:174", "168", "", 179, 11, "body"⟩, ⟨"body:174", "173", "", 184, 0, "body"⟩, ⟨"body:174", "168", "2", 179, 2, "body"⟩, ⟨"body:174", "168", "3", 179, 3, "body"⟩, ⟨"body:174", "168", "4", 179, 4, "body"⟩, ⟨"body:174", "168", "5", 179, 5, "body"⟩, ⟨"body:177", "88", "", 94, 2, "body"⟩, ⟨"body:177", "177", "1", 188, 0, "body"⟩, ⟨"body:178", "177", "", 188, 16, "body"⟩, ⟨"body:178", "178", "1", 189, 0, "body"⟩]
def instr_647_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIX-1952", 632), ("body:2", "ACT-VI-1953", 199), ("body:2", "ACT-XIX-1923", 358), ("body:3", "ACT-XXXIX-1952", 632), ("body:3", "ACT-VI-1953", 199), ("body:4", "ACT-IX-1894", 105), ("body:4", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:4", "ACT-XLV-1860", 399), ("body:4", "ACT-XXXIX-1952", 632), ("body:4", "ACT-VI-1953", 199), ("body:4", "ACT-XLV-1860", 399), ("body:12", "Pakistan Navy (Amendment) Ordinance, 1965", 962), ("body:12", "Pakistan Navy (Amendment) Ordinance, 1965", 962), ("body:44", "ACT-XXXIX-1952", 632), ("body:44", "ACT-VI-1953", 199), ("body:94", "ACT-XXXIX-1952", 632), ("body:94", "ACT-VI-1953", 199), ("body:95", "ACT-XLV-1860", 399), ("body:95", "ACT-XLV-1860", 399), ("body:95", "ACT-V-1898", 164), ("body:95", "ACT-V-1898", 164), ("body:116", "ACT-V-1898", 164), ("body:117", "ACT-V-1898", 164), ("body:117", "ACT-V-1898", 164), ("body:129", "ACT-V-1898", 164), ("body:141", "ORD-VII-1979", 765), ("body:143A", "ORD-VI-1979", 757), ("body:143A", "Execution of the Punishment of Whipping Ordinance, 1979", 962), ("body:144A", "ACT-V-1898", 164), ("body:150", "ACT-IX-1894", 105), ("body:166", "Lunacy Act, 1912", 962), ("body:174", "Lunacy Act, 1912", 962), ("body:179", "Omitted by the Federal Laws (Revision and Declaration) Ordinance, 1981", 962), ("body:186", "Repealing and Amending Ordinance, 1965", 962)]
def instr_647_defRefs : List (String × String × Nat) :=
  []
def instr_647 : Instr :=
  { code := "ORD-XXXV-1961",
    title := "Pakistan Navy Ordinance, 1961",
    year := 1961,
    sections := instr_647_sections,
    defs := instr_647_defs,
    internalRefs := instr_647_internalRefs,
    externalRefs := instr_647_externalRefs,
    defRefs := instr_647_defRefs }
theorem instr_647_missing_sec : internalMissingSectionFaults instr_647 = [] := by decide +kernel
theorem instr_647_omitted_sec : internalOmittedSectionFaults instr_647 = [("body:15", "14D"), ("body:15", "14E"), ("body:15", "14F")] := by decide +kernel
theorem instr_647_missing_sub : internalMissingSubFaults instr_647 = [] := by decide +kernel
theorem instr_647_omitted_sub : internalOmittedSubFaults instr_647 = [] := by decide +kernel
theorem instr_647_external : externalFaults statuteIndex statuteIndexTree instr_647 = [("body:4", "the Constitution of the Islamic Republic of Pakistan"), ("body:12", "Pakistan Navy (Amendment) Ordinance, 1965"), ("body:12", "Pakistan Navy (Amendment) Ordinance, 1965"), ("body:143A", "Execution of the Punishment of Whipping Ordinance, 1979"), ("body:166", "Lunacy Act, 1912"), ("body:174", "Lunacy Act, 1912"), ("body:179", "Omitted by the Federal Laws (Revision and Declaration) Ordinance, 1981"), ("body:186", "Repealing and Amending Ordinance, 1965")] := by decide +kernel
theorem instr_647_defrefs : defRefFaults instr_647 = [] := by decide +kernel
theorem instr_647_dup_secs : duplicateSectionKeys instr_647 = [] := by decide +kernel
def instr_647_dup_subs_expected_0 : List (String × String) := []
theorem instr_647_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_647_sections_0, [], [], [], []⟩ = instr_647_dup_subs_expected_0 := by decide +kernel
def instr_647_dup_subs_expected_1 : List (String × String) := []
theorem instr_647_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_647_sections_1, [], [], [], []⟩ = instr_647_dup_subs_expected_1 := by decide +kernel
def instr_647_dup_subs_expected_2 : List (String × String) := []
theorem instr_647_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_647_sections_2, [], [], [], []⟩ = instr_647_dup_subs_expected_2 := by decide +kernel
def instr_647_dup_subs_expected_3 : List (String × String) := []
theorem instr_647_dup_subs_3 : duplicateSubPaths ⟨"", "", 0, instr_647_sections_3, [], [], [], []⟩ = instr_647_dup_subs_expected_3 := by decide +kernel
theorem instr_647_dup_subs : duplicateSubPaths instr_647 = instr_647_dup_subs_expected_0 ++ (instr_647_dup_subs_expected_1 ++ (instr_647_dup_subs_expected_2 ++ (instr_647_dup_subs_expected_3))) := ((splitDupSub instr_647_sections_0 (instr_647_sections_1 ++ (instr_647_sections_2 ++ (instr_647_sections_3)))).trans (appEq instr_647_dup_subs_0 ((splitDupSub instr_647_sections_1 (instr_647_sections_2 ++ (instr_647_sections_3))).trans (appEq instr_647_dup_subs_1 ((splitDupSub instr_647_sections_2 (instr_647_sections_3)).trans (appEq instr_647_dup_subs_2 instr_647_dup_subs_3))))))
theorem instr_647_body_gaps : bodySectionGaps instr_647 = [180, 181] := by decide +kernel

-- ORD-III-2001: Pakistan Nuclear Regulatory Authority Ordinance, 2001
def instr_648_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:authorization", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:ionizing radiation", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:license", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:nuclear damage", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:nuclear fuel", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:nuclear incident", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:nuclear installation", .inForce⟩, ⟨"k/i", .inForce⟩, ⟨"k/ii", .inForce⟩, ⟨"k/iii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:nuclear material", .inForce⟩, ⟨"l/i", .inForce⟩, ⟨"l/ii", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:nuclear substance", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:radiation generator", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:radioactive material", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/a/i", .inForce⟩, ⟨"5/a/ii", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"2/c/iii", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_648_defs : List String :=
  ["Authority", "authorization", "Chairman", "Commission", "ionizing radiation", "license", "member", "nuclear damage", "nuclear fuel", "nuclear incident", "nuclear installation", "nuclear material", "nuclear substance", "person", "radiation generator", "radioactive material", "regulations", "rules"]
def instr_648_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 5, "body"⟩, ⟨"body:2", "20", "", 19, 2, "body"⟩, ⟨"body:2", "21", "", 20, 1, "body"⟩, ⟨"body:2", "22", "", 21, 0, "body"⟩, ⟨"body:2", "23", "", 22, 0, "body"⟩, ⟨"body:2", "19", "", 18, 9, "body"⟩, ⟨"body:2", "19", "", 18, 9, "body"⟩, ⟨"body:9", "9", "2", 8, 1, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:24", "24", "2", 23, 1, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:25", "24", "", 23, 2, "body"⟩, ⟨"body:26", "26", "1", 25, 0, "body"⟩, ⟨"body:26", "26", "1", 25, 0, "body"⟩, ⟨"body:33", "32", "", 31, 0, "body"⟩, ⟨"body:36", "36", "1", 35, 0, "body"⟩, ⟨"body:37", "36", "", 35, 2, "body"⟩, ⟨"body:39", "39", "1", 38, 0, "body"⟩, ⟨"body:39", "39", "2", 38, 1, "body"⟩, ⟨"body:39", "39", "3", 38, 2, "body"⟩, ⟨"body:39", "39", "4", 38, 3, "body"⟩, ⟨"body:40", "55", "", 54, 0, "body"⟩, ⟨"body:40", "55", "", 54, 0, "body"⟩, ⟨"body:40", "40", "3", 39, 2, "body"⟩, ⟨"body:41", "54", "", 53, 3, "body"⟩, ⟨"body:44", "19", "", 18, 9, "body"⟩, ⟨"body:44", "20", "", 19, 2, "body"⟩, ⟨"body:44", "21", "", 20, 1, "body"⟩, ⟨"body:44", "22", "", 21, 0, "body"⟩, ⟨"body:44", "23", "", 22, 0, "body"⟩, ⟨"body:44", "19", "", 18, 9, "body"⟩, ⟨"body:45", "45", "1", 44, 0, "body"⟩, ⟨"body:46", "46", "1", 45, 0, "body"⟩]
def instr_648_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XVII-1965", 842), ("body:45", "ACT-V-1898", 164), ("body:46", "ACT-V-1908", 165), ("body:52", "ACT-XLV-1860", 399), ("body:54", "Pakistan Nuclear Safety and Radiation Protection (PNSRP) Ordinance 1984", 962), ("body:60", "Pakistan Nuclear Safety and Radiation Protection Ordinance, 1984", 962), ("body:60", "Pakistan Nuclear Safety and Radiation Protection Ordinance, 1984", 962)]
def instr_648_defRefs : List (String × String × Nat) :=
  []
def instr_648 : Instr :=
  { code := "ORD-III-2001",
    title := "Pakistan Nuclear Regulatory Authority Ordinance, 2001",
    year := 2001,
    sections := instr_648_sections,
    defs := instr_648_defs,
    internalRefs := instr_648_internalRefs,
    externalRefs := instr_648_externalRefs,
    defRefs := instr_648_defRefs }
theorem instr_648_missing_sec : internalMissingSectionFaults instr_648 = [] := by decide +kernel
theorem instr_648_omitted_sec : internalOmittedSectionFaults instr_648 = [] := by decide +kernel
theorem instr_648_missing_sub : internalMissingSubFaults instr_648 = [] := by decide +kernel
theorem instr_648_omitted_sub : internalOmittedSubFaults instr_648 = [] := by decide +kernel
theorem instr_648_external : externalFaults statuteIndex statuteIndexTree instr_648 = [("body:54", "Pakistan Nuclear Safety and Radiation Protection (PNSRP) Ordinance 1984"), ("body:60", "Pakistan Nuclear Safety and Radiation Protection Ordinance, 1984"), ("body:60", "Pakistan Nuclear Safety and Radiation Protection Ordinance, 1984")] := by decide +kernel
theorem instr_648_defrefs : defRefFaults instr_648 = [] := by decide +kernel
theorem instr_648_dup_secs : duplicateSectionKeys instr_648 = [] := by decide +kernel
theorem instr_648_dup_subs : duplicateSubPaths instr_648 = [("body:16", "2/a"), ("body:16", "2/b")] := by decide +kernel
theorem instr_648_body_gaps : bodySectionGaps instr_648 = [] := by decide +kernel

-- ACT-XXXVII-2026: Pakistan Nursing and Midwifery Council Act, 2026
def instr_649_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Affiliating university", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:BSN", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:CNIC", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:PN&MC", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:Current registration", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:CSO", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:Division concerned", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Endowment Fund", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:Healthcare facility", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:HEC", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:ICAP", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:ICN", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:Midwifery associate", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:Midwifery professional", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:NGO", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:NRE", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:NLE", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:Nurse", .inForce⟩, ⟨"xxiii/a", .inForce⟩, ⟨"xxiii/b", .inForce⟩, ⟨"xxiii/c", .inForce⟩, ⟨"xxiii/d", .inForce⟩, ⟨"xxiii/e", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:Nurses Auxiliary", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:Nursing Institution", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:Nurse Practitioner", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:Recognized Higher Qualifications", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"def:Recognized Qualifications", .inForce⟩, ⟨"xxix/a", .inForce⟩, ⟨"xxix/b", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"def:Register", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"def:Regulations", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"def:RM", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"def:Other Committees", .inForce⟩, ⟨"xxxv", .inForce⟩, ⟨"xxxvi", .inForce⟩, ⟨"def:Secretary", .inForce⟩, ⟨"xxxvii", .inForce⟩, ⟨"def:Commission of Inquiry", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/g/i", .inForce⟩, ⟨"1/g/ii", .inForce⟩, ⟨"1/g/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩, ⟨"6/f", .inForce⟩, ⟨"6/g", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xii/a", .inForce⟩, ⟨"xii/b", .inForce⟩, ⟨"xii/c", .inForce⟩, ⟨"xii/d", .inForce⟩, ⟨"xii/e", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"xxix", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"3/vi", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩]
def instr_649_sections_1 : List Section :=
  [⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/ii", .inForce⟩, ⟨"5/ii/a", .inForce⟩, ⟨"5/ii/b", .inForce⟩, ⟨"5/ii/c", .inForce⟩, ⟨"5/iii", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/i", .inForce⟩, ⟨"7/ii", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/xi", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"6/ii", .inForce⟩, ⟨"6/iii", .inForce⟩, ⟨"6/iv", .inForce⟩, ⟨"6/v", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/i", .inForce⟩, ⟨"9/ii", .inForce⟩, ⟨"9/iii", .inForce⟩, ⟨"9/iii/a", .inForce⟩, ⟨"9/iii/b", .inForce⟩, ⟨"9/iii/c", .inForce⟩, ⟨"9/iii/d", .inForce⟩, ⟨"9/iii/e", .inForce⟩, ⟨"9/iii/a", .inForce⟩, ⟨"9/iii/b", .inForce⟩, ⟨"9/iii/c", .inForce⟩, ⟨"9/iii/d", .inForce⟩]⟩]
def instr_649_sections : List Section :=
  instr_649_sections_0 ++ (instr_649_sections_1)
def instr_649_defs : List String :=
  ["Affiliating university", "Board", "BSN", "CNIC", "PN&MC", "Current registration", "CSO", "Division concerned", "Endowment Fund", "Fund", "Government", "Healthcare facility", "HEC", "ICAP", "ICN", "Member", "Midwifery associate", "Midwifery professional", "NGO", "NRE", "NLE", "Nurse", "Nurses Auxiliary", "Nursing Institution", "Nurse Practitioner", "Prescribed", "Recognized Higher Qualifications", "Recognized Qualifications", "Register", "Regulations", "RM", "Rules", "Other Committees", "Secretary", "Commission of Inquiry"]
def instr_649_internalRefs : List InternalRef :=
  [⟨"body:2", "18", "", 17, 6, "body"⟩, ⟨"body:2", "4", "", 3, 30, "body"⟩, ⟨"body:2", "49", "", 48, 17, "body"⟩, ⟨"body:2", "48", "", 47, 8, "body"⟩, ⟨"body:2", "33", "", 32, 0, "body"⟩, ⟨"body:2", "34", "", 33, 8, "body"⟩, ⟨"body:2", "31", "", 30, 0, "body"⟩, ⟨"body:2", "12", "2", 11, 1, "body"⟩, ⟨"body:2", "44", "", 43, 10, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:11", "4", "", 3, 30, "body"⟩, ⟨"body:11", "11", "5", 10, 5, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:20", "19", "", 18, 15, "body"⟩, ⟨"body:20", "28", "", 27, 7, "body"⟩, ⟨"body:20", "20", "2", 19, 2, "body"⟩, ⟨"body:20", "20", "3", 19, 3, "body"⟩, ⟨"body:25", "25", "1", 24, 0, "body"⟩, ⟨"body:28", "20", "", 19, 7, "body"⟩, ⟨"body:28", "28", "1/b", 27, 7, "body"⟩, ⟨"body:28", "28", "2", 27, 3, "body"⟩, ⟨"body:30", "30", "1", 29, 0, "body"⟩, ⟨"body:32", "32", "1", 31, 0, "body"⟩, ⟨"body:36", "36", "1", 35, 0, "body"⟩, ⟨"body:39", "39", "1", 38, 0, "body"⟩, ⟨"body:49", "49", "7", 48, 12, "body"⟩, ⟨"body:53", "4", "", 3, 30, "body"⟩, ⟨"body:53", "2", "", 1, 79, "body"⟩, ⟨"body:53", "18", "", 17, 6, "body"⟩, ⟨"body:53", "22", "", 21, 1, "body"⟩, ⟨"body:53", "41", "", 40, 3, "body"⟩, ⟨"body:53", "41", "", 40, 3, "body"⟩]
def instr_649_externalRefs : List (String × String × Nat) :=
  [("body:2", "Pakistan Nursing Council Act, 1952", 962), ("body:2", "Pakistan Nursing Council Act, 1973", 962), ("body:2", "ORD-IX-2025", 705), ("body:17", "ACT-XLV-1860", 399), ("body:41", "ACT-V-1898", 164), ("body:53", "Pakistan Nursing Council Act, 1973", 962), ("body:53", "ORD-IX-2025", 705), ("body:53", "ORD-IX-2025", 705)]
def instr_649_defRefs : List (String × String × Nat) :=
  []
def instr_649 : Instr :=
  { code := "ACT-XXXVII-2026",
    title := "Pakistan Nursing and Midwifery Council Act, 2026",
    year := 2026,
    sections := instr_649_sections,
    defs := instr_649_defs,
    internalRefs := instr_649_internalRefs,
    externalRefs := instr_649_externalRefs,
    defRefs := instr_649_defRefs }
theorem instr_649_missing_sec : internalMissingSectionFaults instr_649 = [] := by decide +kernel
theorem instr_649_omitted_sec : internalOmittedSectionFaults instr_649 = [] := by decide +kernel
theorem instr_649_missing_sub : internalMissingSubFaults instr_649 = [("body:11", "11", "5"), ("body:28", "28", "1/b")] := by decide +kernel
theorem instr_649_omitted_sub : internalOmittedSubFaults instr_649 = [] := by decide +kernel
theorem instr_649_external : externalFaults statuteIndex statuteIndexTree instr_649 = [("body:2", "Pakistan Nursing Council Act, 1952"), ("body:2", "Pakistan Nursing Council Act, 1973"), ("body:53", "Pakistan Nursing Council Act, 1973")] := by decide +kernel
theorem instr_649_defrefs : defRefFaults instr_649 = [] := by decide +kernel
theorem instr_649_dup_secs : duplicateSectionKeys instr_649 = [] := by decide +kernel
def instr_649_dup_subs_expected_0 : List (String × String) := [("body:4", "1")]
theorem instr_649_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_649_sections_0, [], [], [], []⟩ = instr_649_dup_subs_expected_0 := by decide +kernel
def instr_649_dup_subs_expected_1 : List (String × String) := [("body:53", "1"), ("body:53", "2"), ("body:53", "9/iii/a"), ("body:53", "9/iii/b"), ("body:53", "9/iii/c"), ("body:53", "9/iii/d")]
theorem instr_649_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_649_sections_1, [], [], [], []⟩ = instr_649_dup_subs_expected_1 := by decide +kernel
theorem instr_649_dup_subs : duplicateSubPaths instr_649 = instr_649_dup_subs_expected_0 ++ (instr_649_dup_subs_expected_1) := ((splitDupSub instr_649_sections_0 (instr_649_sections_1)).trans (appEq instr_649_dup_subs_0 instr_649_dup_subs_1))
theorem instr_649_body_gaps : bodySectionGaps instr_649 = [] := by decide +kernel

-- ORD-IX-2025: Pakistan Nursing and Midwifery Council Ordinance, 2025
def instr_650_sections : List Section :=
  []
def instr_650_defs : List String :=
  []
def instr_650_internalRefs : List InternalRef :=
  []
def instr_650_externalRefs : List (String × String × Nat) :=
  []
def instr_650_defRefs : List (String × String × Nat) :=
  []
def instr_650 : Instr :=
  { code := "ORD-IX-2025",
    title := "Pakistan Nursing and Midwifery Council Ordinance, 2025",
    year := 2025,
    sections := instr_650_sections,
    defs := instr_650_defs,
    internalRefs := instr_650_internalRefs,
    externalRefs := instr_650_externalRefs,
    defRefs := instr_650_defRefs }
theorem instr_650_missing_sec : internalMissingSectionFaults instr_650 = [] := by decide +kernel
theorem instr_650_omitted_sec : internalOmittedSectionFaults instr_650 = [] := by decide +kernel
theorem instr_650_missing_sub : internalMissingSubFaults instr_650 = [] := by decide +kernel
theorem instr_650_omitted_sub : internalOmittedSubFaults instr_650 = [] := by decide +kernel
theorem instr_650_external : externalFaults statuteIndex statuteIndexTree instr_650 = [] := by decide +kernel
theorem instr_650_defrefs : defRefFaults instr_650 = [] := by decide +kernel
theorem instr_650_dup_secs : duplicateSectionKeys instr_650 = [] := by decide +kernel
theorem instr_650_dup_subs : duplicateSubPaths instr_650 = [] := by decide +kernel
theorem instr_650_body_gaps : bodySectionGaps instr_650 = [] := by decide +kernel

-- ORD-XVII-1961: Pakistan Ordinance Factories Board Ordinance, 1961
def instr_651_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:factory", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:member", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩]
def instr_651_defs : List String :=
  ["Board", "Chairman", "factory", "member"]
def instr_651_internalRefs : List InternalRef :=
  []
def instr_651_externalRefs : List (String × String × Nat) :=
  []
def instr_651_defRefs : List (String × String × Nat) :=
  []
def instr_651 : Instr :=
  { code := "ORD-XVII-1961",
    title := "Pakistan Ordinance Factories Board Ordinance, 1961",
    year := 1961,
    sections := instr_651_sections,
    defs := instr_651_defs,
    internalRefs := instr_651_internalRefs,
    externalRefs := instr_651_externalRefs,
    defRefs := instr_651_defRefs }
theorem instr_651_missing_sec : internalMissingSectionFaults instr_651 = [] := by decide +kernel
theorem instr_651_omitted_sec : internalOmittedSectionFaults instr_651 = [] := by decide +kernel
theorem instr_651_missing_sub : internalMissingSubFaults instr_651 = [] := by decide +kernel
theorem instr_651_omitted_sub : internalOmittedSubFaults instr_651 = [] := by decide +kernel
theorem instr_651_external : externalFaults statuteIndex statuteIndexTree instr_651 = [] := by decide +kernel
theorem instr_651_defrefs : defRefFaults instr_651 = [] := by decide +kernel
theorem instr_651_dup_secs : duplicateSectionKeys instr_651 = [] := by decide +kernel
theorem instr_651_dup_subs : duplicateSubPaths instr_651 = [] := by decide +kernel
theorem instr_651_body_gaps : bodySectionGaps instr_651 = [] := by decide +kernel

-- ORD-XVII-1961-2: Pakistan Ordinance Factories Board Ordinance, 1961
def instr_652_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:factory", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:member", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩]
def instr_652_defs : List String :=
  ["Board", "Chairman", "factory", "member"]
def instr_652_internalRefs : List InternalRef :=
  []
def instr_652_externalRefs : List (String × String × Nat) :=
  []
def instr_652_defRefs : List (String × String × Nat) :=
  []
def instr_652 : Instr :=
  { code := "ORD-XVII-1961-2",
    title := "Pakistan Ordinance Factories Board Ordinance, 1961",
    year := 1961,
    sections := instr_652_sections,
    defs := instr_652_defs,
    internalRefs := instr_652_internalRefs,
    externalRefs := instr_652_externalRefs,
    defRefs := instr_652_defRefs }
theorem instr_652_missing_sec : internalMissingSectionFaults instr_652 = [] := by decide +kernel
theorem instr_652_omitted_sec : internalOmittedSectionFaults instr_652 = [] := by decide +kernel
theorem instr_652_missing_sub : internalMissingSubFaults instr_652 = [] := by decide +kernel
theorem instr_652_omitted_sub : internalOmittedSubFaults instr_652 = [] := by decide +kernel
theorem instr_652_external : externalFaults statuteIndex statuteIndexTree instr_652 = [] := by decide +kernel
theorem instr_652_defrefs : defRefFaults instr_652 = [] := by decide +kernel
theorem instr_652_dup_secs : duplicateSectionKeys instr_652 = [] := by decide +kernel
theorem instr_652_dup_subs : duplicateSubPaths instr_652 = [] := by decide +kernel
theorem instr_652_body_gaps : bodySectionGaps instr_652 = [] := by decide +kernel

end PkLaw.Gen
