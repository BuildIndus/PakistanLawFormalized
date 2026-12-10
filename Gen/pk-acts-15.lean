-- shard-weight: 78946 heavy=false
-- Generated shard pk-acts-15 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-XII-1963, ACT-XXII-1992, ORD-VI-1968, ACT-XII-2011, ACT-X-2012, ACT-XIX-1942, ACT-XII-2004, ACT-I-1917, ACT-III-1909, ORD-XXXVII-1981, ACT-XXXI-2018, ACT-XV-2026, ACT-XXIX-2018, ACT-XI-2010, ACT-XXII-2012, ACT-XIII-2023, ACT-XXX-2022, ACT-XXXII-1839, ACT-XXIV-2021, ORD-XX-1960, ACT-XXVIII-1956, ACT-XIV-2022, ORD-XXX-1985, ACT-XLIII-1950, ACT-I-2013, ORD-IV-1966, ORD-XXVI-1962, ORD-III-1966, ACT-XXXV-2026, ORD-CXVIII-2002, ACT-XXV-2021, ACT-XI-2025, ACT-XXI-2018, ACT-XXV-2022, ACT-L-2021, ORD-II-2026, ACT-X-2015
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

-- ACT-XII-1963: Indecent Advertisements prohibition Act, 1963
def instr_335_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:advertisement", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:indecent", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:taking any part in the publication of any advertisement", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:public place", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩]
def instr_335_defs : List String :=
  ["advertisement", "indecent", "taking any part in the publication of any advertisement", "public place"]
def instr_335_internalRefs : List InternalRef :=
  [⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:9", "5", "", 4, 0, "body"⟩, ⟨"body:12", "3", "", 2, 2, "body"⟩]
def instr_335_externalRefs : List (String × String × Nat) :=
  [("body:9", "ACT-XLV-1860", 399)]
def instr_335_defRefs : List (String × String × Nat) :=
  []
def instr_335 : Instr :=
  { code := "ACT-XII-1963",
    title := "Indecent Advertisements prohibition Act, 1963",
    year := 1963,
    sections := instr_335_sections,
    defs := instr_335_defs,
    internalRefs := instr_335_internalRefs,
    externalRefs := instr_335_externalRefs,
    defRefs := instr_335_defRefs }
theorem instr_335_missing_sec : internalMissingSectionFaults instr_335 = [] := by decide +kernel
theorem instr_335_omitted_sec : internalOmittedSectionFaults instr_335 = [] := by decide +kernel
theorem instr_335_missing_sub : internalMissingSubFaults instr_335 = [] := by decide +kernel
theorem instr_335_omitted_sub : internalOmittedSubFaults instr_335 = [] := by decide +kernel
theorem instr_335_external : externalFaults statuteIndex statuteIndexTree instr_335 = [] := by decide +kernel
theorem instr_335_defrefs : defRefFaults instr_335 = [] := by decide +kernel
theorem instr_335_dup_secs : duplicateSectionKeys instr_335 = [] := by decide +kernel
theorem instr_335_dup_subs : duplicateSubPaths instr_335 = [("body:1", "1")] := by decide +kernel
theorem instr_335_body_gaps : bodySectionGaps instr_335 = [] := by decide +kernel

-- ACT-XXII-1992: Indus River System Authority Act, 1992
def instr_336_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Water Accord", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩]
def instr_336_defs : List String :=
  ["Authority", "Chairman", "member", "prescribed", "rules", "Water Accord"]
def instr_336_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 2, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩]
def instr_336_externalRefs : List (String × String × Nat) :=
  [("body:13", "ACT-XLV-1860", 399)]
def instr_336_defRefs : List (String × String × Nat) :=
  []
def instr_336 : Instr :=
  { code := "ACT-XXII-1992",
    title := "Indus River System Authority Act, 1992",
    year := 1992,
    sections := instr_336_sections,
    defs := instr_336_defs,
    internalRefs := instr_336_internalRefs,
    externalRefs := instr_336_externalRefs,
    defRefs := instr_336_defRefs }
theorem instr_336_missing_sec : internalMissingSectionFaults instr_336 = [] := by decide +kernel
theorem instr_336_omitted_sec : internalOmittedSectionFaults instr_336 = [] := by decide +kernel
theorem instr_336_missing_sub : internalMissingSubFaults instr_336 = [] := by decide +kernel
theorem instr_336_omitted_sub : internalOmittedSubFaults instr_336 = [] := by decide +kernel
theorem instr_336_external : externalFaults statuteIndex statuteIndexTree instr_336 = [] := by decide +kernel
theorem instr_336_defrefs : defRefFaults instr_336 = [] := by decide +kernel
theorem instr_336_dup_secs : duplicateSectionKeys instr_336 = [] := by decide +kernel
theorem instr_336_dup_subs : duplicateSubPaths instr_336 = [] := by decide +kernel
theorem instr_336_body_gaps : bodySectionGaps instr_336 = [] := by decide +kernel

-- ORD-VI-1968: Industrial and Commercial Employment (Standing Orders) Ordinance, 1968
def instr_337_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:collective agreement", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:commercial establishment", .inForce⟩, ⟨"bb", .inForce⟩, ⟨"def:construction industry", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:employer", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:go-slow", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:industrial establishment", .inForce⟩, ⟨"f/i", .inForce⟩, ⟨"f/ii", .inForce⟩, ⟨"f/iii", .inForce⟩, ⟨"f/iv", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"def:Contractor", .inForce⟩, ⟨"f/v", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Standing Orders", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:trade union", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:workman", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"3", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "7A", .omitted, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, [⟨"a", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩, ⟨"6/f", .inForce⟩, ⟨"6/g", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "2A", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .omitted⟩]⟩,
   ⟨"sch1", "9", .omitted, []⟩,
   ⟨"sch1", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "10A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "10B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "10C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"sch1", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "11A", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"sch1", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/g", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/expl", .inForce⟩]⟩,
   ⟨"sch1", "13", .inForce, []⟩,
   ⟨"sch1", "14", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "14A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/ii/a", .inForce⟩, ⟨"1/ii/b", .inForce⟩, ⟨"1/ii/c", .inForce⟩, ⟨"1/ii/d", .inForce⟩, ⟨"1/ii/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/k", .inForce⟩, ⟨"3/l", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch1", "17", .omitted, []⟩,
   ⟨"sch1", "18", .omitted, []⟩,
   ⟨"sch1", "19", .inForce, []⟩,
   ⟨"sch1", "20", .inForce, []⟩]
def instr_337_defs : List String :=
  ["collective agreement", "commercial establishment", "construction industry", "employer", "go-slow", "Government", "industrial establishment", "Contractor", "Standing Orders", "trade union", "workman"]
def instr_337_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 1, "body"⟩, ⟨"body:7", "4", "", 3, 1, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "2", 6, 1, "body"⟩, ⟨"body:7", "7", "3", 6, 2, "body"⟩]
def instr_337_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXV-1934", 550), ("body:2", "ACT-IV-1936", 84), ("body:2", "ACT-XXV-1934", 550), ("body:2", "ACT-IX-1890", 104), ("body:2", "Industrial Relations Ordinance, 1969", 962), ("body:6", "ACT-IV-1923", 82), ("body:6", "ACT-XXV-1934", 550), ("body:6", "Industrial Relations Ordinance, 1969", 962), ("body:6", "ACT-XLV-1860", 399), ("body:7", "Industrial Relations Ordinance, 1969", 962), ("body:10", "Industrial and Commercial Employment (Standing Orders) Ordinance, 1960", 962), ("sch1:1", "Apprenticeship Ordinance, 1962", 962), ("sch1:7", "ACT-IV-1936", 84), ("sch1:8", "ACT-XXV-1934", 550), ("sch1:10B", "ACT-VIII-1923", 244), ("sch1:10B", "ACT-VIII-1923", 244), ("sch1:10B", "ACT-VIII-1923", 244), ("sch1:10C", "Industrial Relations Ordinance, 1969", 962), ("sch1:10C", "ORD-VII-1965", 763), ("sch1:10C", "Companies Act, 1913", 962), ("sch1:10C", "Wages Act, 1936", 962), ("sch1:11A", "Industrial Relations Ordinance, 1969", 962), ("sch1:12", "Industrial Relations Ordinance, 1969", 962), ("sch1:12", "Industrial Relations Ordinance, 1969", 962), ("sch1:12", "ORD-XLIX-2001", 824), ("sch1:12", "ACT-VIII-1923", 244), ("sch1:12", "ACT-VIII-1923", 244), ("sch1:14", "ACT-XXV-1934", 550), ("sch1:15", "ACT-IV-1936", 84), ("sch1:15", "ACT-IV-1936", 84), ("sch1:15", "ACT-IV-1936", 84), ("sch1:15", "Industrial Relations Ordinance, 1969", 962), ("sch1:16", "West Pakistan Urban Rent Restriction Ordinance, 1959", 962)]
def instr_337_defRefs : List (String × String × Nat) :=
  []
def instr_337 : Instr :=
  { code := "ORD-VI-1968",
    title := "Industrial and Commercial Employment (Standing Orders) Ordinance, 1968",
    year := 1968,
    sections := instr_337_sections,
    defs := instr_337_defs,
    internalRefs := instr_337_internalRefs,
    externalRefs := instr_337_externalRefs,
    defRefs := instr_337_defRefs }
theorem instr_337_missing_sec : internalMissingSectionFaults instr_337 = [] := by decide +kernel
theorem instr_337_omitted_sec : internalOmittedSectionFaults instr_337 = [] := by decide +kernel
theorem instr_337_missing_sub : internalMissingSubFaults instr_337 = [] := by decide +kernel
theorem instr_337_omitted_sub : internalOmittedSubFaults instr_337 = [] := by decide +kernel
theorem instr_337_external : externalFaults statuteIndex statuteIndexTree instr_337 = [("body:2", "Industrial Relations Ordinance, 1969"), ("body:6", "Industrial Relations Ordinance, 1969"), ("body:7", "Industrial Relations Ordinance, 1969"), ("body:10", "Industrial and Commercial Employment (Standing Orders) Ordinance, 1960"), ("sch1:1", "Apprenticeship Ordinance, 1962"), ("sch1:10C", "Industrial Relations Ordinance, 1969"), ("sch1:10C", "Companies Act, 1913"), ("sch1:10C", "Wages Act, 1936"), ("sch1:11A", "Industrial Relations Ordinance, 1969"), ("sch1:12", "Industrial Relations Ordinance, 1969"), ("sch1:12", "Industrial Relations Ordinance, 1969"), ("sch1:15", "Industrial Relations Ordinance, 1969"), ("sch1:16", "West Pakistan Urban Rent Restriction Ordinance, 1959")] := by decide +kernel
theorem instr_337_defrefs : defRefFaults instr_337 = [] := by decide +kernel
theorem instr_337_dup_secs : duplicateSectionKeys instr_337 = [] := by decide +kernel
theorem instr_337_dup_subs : duplicateSubPaths instr_337 = [("body:7", "3")] := by decide +kernel
theorem instr_337_body_gaps : bodySectionGaps instr_337 = [] := by decide +kernel

-- ACT-XII-2011: Industrial Development Bank of Pakistan (Reorganization and Conversion) Act, 2011
def instr_338_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:assets", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Company", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:contracts", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:IDBP", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:liabilities", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:order", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:proceedings", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:transfer", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:undertakings", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩]
def instr_338_defs : List String :=
  ["assets", "Company", "contracts", "IDBP", "liabilities", "order", "proceedings", "rules", "transfer", "undertakings"]
def instr_338_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 2, "body"⟩, ⟨"body:2", "5", "", 4, 9, "body"⟩, ⟨"body:2", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:14", "3", "1", 2, 0, "body"⟩, ⟨"body:14", "8", "", 7, 0, "body"⟩, ⟨"body:14", "6", "", 5, 2, "body"⟩, ⟨"body:14", "14", "3", 13, 2, "body"⟩]
def instr_338_externalRefs : List (String × String × Nat) :=
  [("body:2", "Industrial Development Bank of Pakistan Ordinance, 1961", 962), ("body:3", "Companies Ordinance, 1984", 962), ("body:4", "ACT-XXXIII-1956", 617), ("body:4", "ORD-LVII-1962", 726), ("body:4", "ORD-LVII-1962", 726), ("body:5", "Companies Ordinance, 1984", 962), ("body:7", "Industrial Development Bank of Pakistan Ordinance, 1961", 962), ("body:7", "Industrial Development Bank of Pakistan Ordinance, 1961", 962), ("body:7", "Industrial Development Bank of Pakistan Ordinance, 1961", 962), ("body:8", "Industrial Development Bank of Pakistan Ordinance, 1961", 962)]
def instr_338_defRefs : List (String × String × Nat) :=
  []
def instr_338 : Instr :=
  { code := "ACT-XII-2011",
    title := "Industrial Development Bank of Pakistan (Reorganization and Conversion) Act, 2011",
    year := 2011,
    sections := instr_338_sections,
    defs := instr_338_defs,
    internalRefs := instr_338_internalRefs,
    externalRefs := instr_338_externalRefs,
    defRefs := instr_338_defRefs }
theorem instr_338_missing_sec : internalMissingSectionFaults instr_338 = [] := by decide +kernel
theorem instr_338_omitted_sec : internalOmittedSectionFaults instr_338 = [] := by decide +kernel
theorem instr_338_missing_sub : internalMissingSubFaults instr_338 = [] := by decide +kernel
theorem instr_338_omitted_sub : internalOmittedSubFaults instr_338 = [] := by decide +kernel
theorem instr_338_external : externalFaults statuteIndex statuteIndexTree instr_338 = [("body:2", "Industrial Development Bank of Pakistan Ordinance, 1961"), ("body:3", "Companies Ordinance, 1984"), ("body:5", "Companies Ordinance, 1984"), ("body:7", "Industrial Development Bank of Pakistan Ordinance, 1961"), ("body:7", "Industrial Development Bank of Pakistan Ordinance, 1961"), ("body:7", "Industrial Development Bank of Pakistan Ordinance, 1961"), ("body:8", "Industrial Development Bank of Pakistan Ordinance, 1961")] := by decide +kernel
theorem instr_338_defrefs : defRefFaults instr_338 = [] := by decide +kernel
theorem instr_338_dup_secs : duplicateSectionKeys instr_338 = [] := by decide +kernel
theorem instr_338_dup_subs : duplicateSubPaths instr_338 = [] := by decide +kernel
theorem instr_338_body_gaps : bodySectionGaps instr_338 = [] := by decide +kernel

-- ACT-X-2012: Industrial Relations Act, 2012
def instr_339_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:arbitrator", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:award", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Full Bench", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:collective bargaining unit", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:conciliation proceedings", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Conciliator", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"ix/a", .inForce⟩, ⟨"ix/b", .inForce⟩, ⟨"ix/c", .inForce⟩, ⟨"ix/d", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"ix/e", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:establishment", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:executive", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:Group of establishments", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:illegal lock-out", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:illegal strike", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:industrial dispute", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:industry", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:industry-wise trade union", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:inspector", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:Labour Court", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:lock-out", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:organization", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:public utility service", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:registered trade union", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"def:settlement", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"def:strike", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"def:trade union", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"def:trans-provincial", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"def:workman", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"a/v", .inForce⟩, ⟨"a/vi", .inForce⟩, ⟨"a/vii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"9/c", .inForce⟩, ⟨"9/d", .inForce⟩, ⟨"9/e", .inForce⟩, ⟨"9/prov", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/prov", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"5/g", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩]
def instr_339_sections_1 : List Section :=
  [⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/prov", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/prov", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/expl", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_339_sections_2 : List Section :=
  [⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, []⟩,
   ⟨"body", "72", .inForce, []⟩,
   ⟨"body", "73", .inForce, []⟩,
   ⟨"body", "74", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, []⟩,
   ⟨"body", "76", .inForce, []⟩,
   ⟨"body", "77", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, []⟩,
   ⟨"body", "79", .inForce, []⟩,
   ⟨"body", "80", .inForce, []⟩,
   ⟨"body", "81", .inForce, []⟩,
   ⟨"body", "82", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, []⟩,
   ⟨"body", "85", .inForce, []⟩,
   ⟨"body", "86", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "87", .inForce, []⟩,
   ⟨"body", "88", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "89", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "90", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩]
def instr_339_sections : List Section :=
  instr_339_sections_0 ++ (instr_339_sections_1 ++ (instr_339_sections_2))
def instr_339_defs : List String :=
  ["arbitrator", "award", "Full Bench", "collective bargaining unit", "Commission", "conciliation proceedings", "Conciliator", "establishment", "executive", "Government", "Group of establishments", "illegal lock-out", "illegal strike", "industrial dispute", "industry", "industry-wise trade union", "inspector", "Labour Court", "lock-out", "organization", "prescribed", "public utility service", "registered trade union", "Registrar", "regulations", "settlement", "strike", "trade union", "trans-provincial", "workman"]
def instr_339_internalRefs : List InternalRef :=
  [⟨"body:1", "1", "3", 0, 2, "body"⟩, ⟨"body:2", "40", "", 39, 6, "body"⟩, ⟨"body:2", "19", "", 18, 26, "body"⟩, ⟨"body:2", "53", "", 52, 7, "body"⟩, ⟨"body:2", "36", "", 35, 0, "body"⟩, ⟨"body:2", "62", "", 61, 9, "body"⟩, ⟨"body:2", "4", "", 3, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:9", "7", "", 6, 11, "body"⟩, ⟨"body:9", "8", "", 7, 18, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "4", 8, 3, "body"⟩, ⟨"body:9", "9", "4", 8, 3, "body"⟩, ⟨"body:10", "9", "", 8, 6, "body"⟩, ⟨"body:11", "18", "", 17, 0, "body"⟩, ⟨"body:11", "11", "1/d", 10, 3, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "2", 13, 2, "body"⟩, ⟨"body:14", "14", "3", 13, 3, "body"⟩, ⟨"body:14", "14", "4", 13, 4, "body"⟩, ⟨"body:19", "19", "4/a", 18, 7, "body"⟩, ⟨"body:19", "19", "4", 18, 6, "body"⟩, ⟨"body:19", "19", "5", 18, 10, "body"⟩, ⟨"body:19", "19", "3/a", 18, 4, "body"⟩, ⟨"body:19", "19", "2", 18, 1, "body"⟩, ⟨"body:19", "19", "9/e", 18, 19, "body"⟩, ⟨"body:19", "19", "10", 18, 21, "body"⟩, ⟨"body:19", "19", "2", 18, 1, "body"⟩, ⟨"body:22", "22", "1", 21, 0, "body"⟩, ⟨"body:22", "22", "1", 21, 0, "body"⟩, ⟨"body:22", "22", "1", 21, 0, "body"⟩, ⟨"body:23", "23", "1", 22, 0, "body"⟩, ⟨"body:24", "33", "1", 32, 0, "body"⟩, ⟨"body:27", "35", "", 34, 3, "body"⟩, ⟨"body:27", "27", "5", 26, 7, "body"⟩, ⟨"body:27", "27", "5", 26, 7, "body"⟩, ⟨"body:27", "27", "6", 26, 15, "body"⟩, ⟨"body:30", "27", "", 26, 18, "body"⟩, ⟨"body:30", "28", "", 27, 16, "body"⟩, ⟨"body:31", "41", "", 40, 0, "body"⟩, ⟨"body:31", "31", "1", 30, 0, "body"⟩, ⟨"body:32", "19", "", 18, 26, "body"⟩, ⟨"body:32", "32", "1/e", 31, 5, "body"⟩, ⟨"body:33", "33", "2", 32, 1, "body"⟩, ⟨"body:33", "33", "3", 32, 2, "body"⟩, ⟨"body:33", "33", "2", 32, 1, "body"⟩, ⟨"body:33", "33", "3", 32, 2, "body"⟩, ⟨"body:33", "33", "4", 32, 3, "body"⟩, ⟨"body:33", "33", "4", 32, 3, "body"⟩, ⟨"body:33", "33", "5", 32, 5, "body"⟩, ⟨"body:33", "33", "6", 32, 6, "body"⟩, ⟨"body:35", "2", "xxx", 1, 61, "body"⟩, ⟨"body:35", "35", "1", 34, 0, "body"⟩, ⟨"body:35", "35", "1", 34, 0, "body"⟩, ⟨"body:35", "35", "2", 34, 1, "body"⟩, ⟨"body:37", "35", "3", 34, 2, "body"⟩, ⟨"body:39", "35", "3", 34, 2, "body"⟩, ⟨"body:39", "40", "", 39, 6, "body"⟩, ⟨"body:39", "42", "", 41, 8, "body"⟩, ⟨"body:39", "60", "", 59, 0, "body"⟩, ⟨"body:39", "42", "", 41, 8, "body"⟩, ⟨"body:39", "45", "", 44, 4, "body"⟩, ⟨"body:39", "42", "", 41, 8, "body"⟩, ⟨"body:39", "45", "", 44, 4, "body"⟩, ⟨"body:39", "34", "", 33, 3, "body"⟩, ⟨"body:39", "42", "5", 41, 5, "body"⟩, ⟨"body:39", "39", "2", 38, 1, "body"⟩, ⟨"body:40", "40", "1", 39, 0, "body"⟩, ⟨"body:40", "40", "1", 39, 0, "body"⟩, ⟨"body:41", "35", "3", 34, 2, "body"⟩, ⟨"body:42", "40", "", 39, 6, "body"⟩, ⟨"body:42", "41", "", 40, 0, "body"⟩, ⟨"body:43", "46", "", 45, 0, "body"⟩, ⟨"body:43", "34", "", 33, 3, "body"⟩, ⟨"body:43", "42", "", 41, 8, "body"⟩, ⟨"body:43", "45", "", 44, 4, "body"⟩, ⟨"body:43", "61", "", 60, 2, "body"⟩, ⟨"body:43", "44", "6", 43, 5, "body"⟩, ⟨"body:44", "44", "1", 43, 0, "body"⟩, ⟨"body:44", "44", "1", 43, 0, "body"⟩, ⟨"body:44", "44", "6", 43, 5, "body"⟩, ⟨"body:45", "42", "4", 41, 4, "body"⟩, ⟨"body:45", "42", "5", 41, 5, "body"⟩, ⟨"body:45", "42", "6", 41, 7, "body"⟩, ⟨"body:45", "45", "1", 44, 0, "body"⟩, ⟨"body:48", "48", "1", 47, 0, "body"⟩, ⟨"body:48", "48", "1", 47, 0, "body"⟩, ⟨"body:49", "40", "", 39, 6, "body"⟩, ⟨"body:49", "54", "", 53, 12, "body"⟩, ⟨"body:49", "57", "", 56, 15, "body"⟩, ⟨"body:49", "21", "", 20, 0, "body"⟩, ⟨"body:49", "31", "", 30, 14, "body"⟩, ⟨"body:50", "50", "3", 49, 4, "body"⟩, ⟨"body:51", "51", "1", 50, 0, "body"⟩, ⟨"body:52", "52", "1", 51, 0, "body"⟩, ⟨"body:53", "53", "6", 52, 5, "body"⟩, ⟨"body:54", "67", "", 66, 7, "body"⟩, ⟨"body:54", "31", "", 30, 14, "body"⟩, ⟨"body:54", "32", "", 31, 8, "body"⟩, ⟨"body:54", "33", "", 32, 14, "body"⟩, ⟨"body:54", "33", "", 32, 14, "body"⟩, ⟨"body:54", "66", "", 65, 11, "body"⟩, ⟨"body:54", "33", "", 32, 14, "body"⟩, ⟨"body:54", "54", "9", 53, 12, "body"⟩, ⟨"body:57", "57", "4", 56, 11, "body"⟩, ⟨"body:58", "58", "1", 57, 0, "body"⟩, ⟨"body:61", "33", "", 32, 14, "body"⟩, ⟨"body:61", "55", "", 54, 12, "body"⟩, ⟨"body:61", "61", "9", 60, 2, "body"⟩, ⟨"body:62", "19", "11", 18, 22, "body"⟩, ⟨"body:62", "19", "", 18, 26, "body"⟩, ⟨"body:62", "19", "", 18, 26, "body"⟩, ⟨"body:62", "19", "", 18, 26, "body"⟩, ⟨"body:64", "64", "1", 63, 0, "body"⟩, ⟨"body:64", "64", "1", 63, 0, "body"⟩, ⟨"body:65", "65", "2", 64, 1, "body"⟩, ⟨"body:65", "65", "3", 64, 2, "body"⟩, ⟨"body:67", "17", "", 16, 0, "body"⟩, ⟨"body:67", "31", "", 30, 14, "body"⟩, ⟨"body:67", "32", "", 31, 8, "body"⟩, ⟨"body:67", "32", "1/d", 31, 4, "body"⟩, ⟨"body:67", "47", "", 46, 1, "body"⟩, ⟨"body:67", "67", "4", 66, 3, "body"⟩, ⟨"body:71", "64", "", 63, 2, "body"⟩, ⟨"body:73", "29", "", 28, 0, "body"⟩, ⟨"body:74", "27", "", 26, 18, "body"⟩, ⟨"body:74", "28", "", 27, 16, "body"⟩, ⟨"body:74", "74", "1", 73, 0, "body"⟩]
def instr_339_externalRefs : List (String × String × Nat) :=
  [("body:13", "ACT-XXI-1860", 494), ("body:13", "Cooperative Societies Act, 1925", 962), ("body:13", "Companies Act, 1984", 962), ("body:18", "ACT-XLV-1860", 399), ("body:19", "ACT-XXV-1934", 550), ("body:19", "ACT-XXV-1934", 550), ("body:20", "ACT-XII-1968", 309), ("body:28", "Companies Act, 1984", 962), ("body:29", "ACT-XXV-1934", 550), ("body:30", "ACT-XLV-1860", 399), ("body:31", "A of the Industrial and Commercial Employment (Standing Orders) Act, 1968", 962), ("body:44", "ACT-V-1908", 165), ("body:63", "ACT-XLV-1860", 399), ("body:76", "ACT-V-1898", 164), ("body:81", "ACT-XLV-1860", 399), ("body:84", "ACT-XLV-1860", 399), ("body:85", "ACT-IX-1908", 106), ("body:88", "Industrial Relations Act, 2008", 962)]
def instr_339_defRefs : List (String × String × Nat) :=
  []
def instr_339 : Instr :=
  { code := "ACT-X-2012",
    title := "Industrial Relations Act, 2012",
    year := 2012,
    sections := instr_339_sections,
    defs := instr_339_defs,
    internalRefs := instr_339_internalRefs,
    externalRefs := instr_339_externalRefs,
    defRefs := instr_339_defRefs }
theorem instr_339_missing_sec : internalMissingSectionFaults instr_339 = [] := by decide +kernel
theorem instr_339_omitted_sec : internalOmittedSectionFaults instr_339 = [] := by decide +kernel
theorem instr_339_missing_sub : internalMissingSubFaults instr_339 = [("body:54", "54", "9"), ("body:61", "61", "9")] := by decide +kernel
theorem instr_339_omitted_sub : internalOmittedSubFaults instr_339 = [] := by decide +kernel
theorem instr_339_external : externalFaults statuteIndex statuteIndexTree instr_339 = [("body:13", "Cooperative Societies Act, 1925"), ("body:13", "Companies Act, 1984"), ("body:28", "Companies Act, 1984"), ("body:31", "A of the Industrial and Commercial Employment (Standing Orders) Act, 1968"), ("body:88", "Industrial Relations Act, 2008")] := by decide +kernel
theorem instr_339_defrefs : defRefFaults instr_339 = [] := by decide +kernel
theorem instr_339_dup_secs : duplicateSectionKeys instr_339 = [] := by decide +kernel
def instr_339_dup_subs_expected_0 : List (String × String) := []
theorem instr_339_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_339_sections_0, [], [], [], []⟩ = instr_339_dup_subs_expected_0 := by decide +kernel
def instr_339_dup_subs_expected_1 : List (String × String) := []
theorem instr_339_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_339_sections_1, [], [], [], []⟩ = instr_339_dup_subs_expected_1 := by decide +kernel
def instr_339_dup_subs_expected_2 : List (String × String) := []
theorem instr_339_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_339_sections_2, [], [], [], []⟩ = instr_339_dup_subs_expected_2 := by decide +kernel
theorem instr_339_dup_subs : duplicateSubPaths instr_339 = instr_339_dup_subs_expected_0 ++ (instr_339_dup_subs_expected_1 ++ (instr_339_dup_subs_expected_2)) := ((splitDupSub instr_339_sections_0 (instr_339_sections_1 ++ (instr_339_sections_2))).trans (appEq instr_339_dup_subs_0 ((splitDupSub instr_339_sections_1 (instr_339_sections_2)).trans (appEq instr_339_dup_subs_1 instr_339_dup_subs_2))))
theorem instr_339_body_gaps : bodySectionGaps instr_339 = [] := by decide +kernel

-- ACT-XIX-1942: Industrial Statistics Act, 1942
def instr_340_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:prescribed", .inForce⟩, ⟨"def:appropriate Government", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"1/b/viii", .inForce⟩, ⟨"1/b/ix", .inForce⟩, ⟨"1/b/x", .inForce⟩, ⟨"1/b/xi", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .omitted, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_340_defs : List String :=
  ["prescribed", "appropriate Government"]
def instr_340_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1/a", 2, 1, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:8", "6", "", 5, 0, "body"⟩, ⟨"body:10", "8", "", 7, 3, "body"⟩, ⟨"body:10", "9", "", 8, 0, "body"⟩, ⟨"body:12", "6", "", 5, 0, "body"⟩]
def instr_340_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XXV-1934", 550), ("body:7", "ACT-XLV-1860", 399), ("body:9", "ACT-XLV-1860", 399)]
def instr_340_defRefs : List (String × String × Nat) :=
  []
def instr_340 : Instr :=
  { code := "ACT-XIX-1942",
    title := "Industrial Statistics Act, 1942",
    year := 1942,
    sections := instr_340_sections,
    defs := instr_340_defs,
    internalRefs := instr_340_internalRefs,
    externalRefs := instr_340_externalRefs,
    defRefs := instr_340_defRefs }
theorem instr_340_missing_sec : internalMissingSectionFaults instr_340 = [] := by decide +kernel
theorem instr_340_omitted_sec : internalOmittedSectionFaults instr_340 = [] := by decide +kernel
theorem instr_340_missing_sub : internalMissingSubFaults instr_340 = [] := by decide +kernel
theorem instr_340_omitted_sub : internalOmittedSubFaults instr_340 = [] := by decide +kernel
theorem instr_340_external : externalFaults statuteIndex statuteIndexTree instr_340 = [] := by decide +kernel
theorem instr_340_defrefs : defRefFaults instr_340 = [] := by decide +kernel
theorem instr_340_dup_secs : duplicateSectionKeys instr_340 = [] := by decide +kernel
theorem instr_340_dup_subs : duplicateSubPaths instr_340 = [] := by decide +kernel
theorem instr_340_body_gaps : bodySectionGaps instr_340 = [] := by decide +kernel

-- ACT-XII-2004: Injured Persons (Medical Aid) Act, 2004
def instr_341_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:doctor", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:hospital", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:injured person", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩]
def instr_341_defs : List String :=
  ["doctor", "Government", "hospital", "injured person"]
def instr_341_internalRefs : List InternalRef :=
  [⟨"body:2", "7", "", 6, 1, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:13", "11", "", 10, 1, "body"⟩]
def instr_341_externalRefs : List (String × String × Nat) :=
  [("body:2", "Medical and Dental Council Ordinance 1962", 962), ("body:11", "Medical and Dental Council Ordinance, 1962", 962)]
def instr_341_defRefs : List (String × String × Nat) :=
  []
def instr_341 : Instr :=
  { code := "ACT-XII-2004",
    title := "Injured Persons (Medical Aid) Act, 2004",
    year := 2004,
    sections := instr_341_sections,
    defs := instr_341_defs,
    internalRefs := instr_341_internalRefs,
    externalRefs := instr_341_externalRefs,
    defRefs := instr_341_defRefs }
theorem instr_341_missing_sec : internalMissingSectionFaults instr_341 = [] := by decide +kernel
theorem instr_341_omitted_sec : internalOmittedSectionFaults instr_341 = [] := by decide +kernel
theorem instr_341_missing_sub : internalMissingSubFaults instr_341 = [] := by decide +kernel
theorem instr_341_omitted_sub : internalOmittedSubFaults instr_341 = [] := by decide +kernel
theorem instr_341_external : externalFaults statuteIndex statuteIndexTree instr_341 = [("body:2", "Medical and Dental Council Ordinance 1962"), ("body:11", "Medical and Dental Council Ordinance, 1962")] := by decide +kernel
theorem instr_341_defrefs : defRefFaults instr_341 = [] := by decide +kernel
theorem instr_341_dup_secs : duplicateSectionKeys instr_341 = [] := by decide +kernel
theorem instr_341_dup_subs : duplicateSubPaths instr_341 = [] := by decide +kernel
theorem instr_341_body_gaps : bodySectionGaps instr_341 = [] := by decide +kernel

-- ACT-I-1917: Inland Mechanically Propelled Vessels Act, 1917
def instr_342_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:mechanically propelled vessel", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:inland water", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:passenger", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:registrar", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:survey", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:surveyor", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:voyage", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "10A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "19A", .inForce, []⟩,
   ⟨"body", "19B", .inForce, []⟩,
   ⟨"body", "19C", .inForce, []⟩,
   ⟨"body", "19D", .inForce, []⟩,
   ⟨"body", "19E", .inForce, []⟩,
   ⟨"body", "19F", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19G", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19H", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩]⟩,
   ⟨"body", "19I", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19J", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19K", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "19L", .inForce, []⟩,
   ⟨"body", "19M", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "19N", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19O", .inForce, []⟩,
   ⟨"body", "19P", .inForce, []⟩,
   ⟨"body", "19Q", .inForce, []⟩,
   ⟨"body", "19R", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "30A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, []⟩]
def instr_342_sections_1 : List Section :=
  [⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "54A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩]⟩,
   ⟨"body", "54AA", .inForce, []⟩,
   ⟨"body", "54B", .inForce, []⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, []⟩,
   ⟨"body", "63", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, []⟩,
   ⟨"body", "66", .inForce, []⟩,
   ⟨"body", "67", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, []⟩,
   ⟨"body", "69", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, []⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "73", .omitted, []⟩,
   ⟨"body", "74", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "74A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "74B", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "74C", .inForce, []⟩,
   ⟨"body", "74D", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "74E", .inForce, []⟩,
   ⟨"body", "75", .repealed, []⟩]
def instr_342_sections : List Section :=
  instr_342_sections_0 ++ (instr_342_sections_1)
def instr_342_defs : List String :=
  ["mechanically propelled vessel", "inland water", "passenger", "prescribed", "registrar", "survey", "surveyor", "voyage"]
def instr_342_internalRefs : List InternalRef :=
  [⟨"body:7", "7", "a", 6, 0, "body"⟩, ⟨"body:7", "7", "b", 6, 1, "body"⟩, ⟨"body:8", "7", "", 6, 6, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:9", "8", "", 7, 2, "body"⟩, ⟨"body:9", "8", "2", 7, 1, "body"⟩, ⟨"body:9", "7", "i", 6, 6, "body"⟩, ⟨"body:9", "7", "ii", 6, 6, "body"⟩, ⟨"body:9", "7", "iii", 6, 6, "body"⟩, ⟨"body:9", "7", "", 6, 6, "body"⟩, ⟨"body:9", "9", "2", 8, 3, "body"⟩, ⟨"body:13", "10A", "", 10, 1, "body"⟩, ⟨"body:15", "10A", "", 10, 1, "body"⟩, ⟨"body:17", "7", "", 6, 6, "body"⟩, ⟨"body:17", "17", "2", 17, 1, "body"⟩, ⟨"body:18", "16", "", 16, 0, "body"⟩, ⟨"body:18", "17", "", 17, 3, "body"⟩, ⟨"body:19", "7", "", 6, 6, "body"⟩, ⟨"body:19", "9", "", 8, 9, "body"⟩, ⟨"body:19", "19A", "", 20, 0, "body"⟩, ⟨"body:19", "19B", "", 21, 0, "body"⟩, ⟨"body:19A", "3", "1/a", 2, 1, "body"⟩, ⟨"body:19A", "3", "1/b", 2, 2, "body"⟩, ⟨"body:19F", "3", "1/a", 2, 1, "body"⟩, ⟨"body:19F", "3", "1/b", 2, 2, "body"⟩, ⟨"body:19H", "3", "1/a", 2, 1, "body"⟩, ⟨"body:19H", "3", "1/b", 2, 2, "body"⟩, ⟨"body:19J", "3", "1/b", 2, 2, "body"⟩, ⟨"body:19K", "3", "1/b", 2, 2, "body"⟩, ⟨"body:19M", "19M", "1", 32, 0, "body"⟩, ⟨"body:19Q", "2", "1", 1, 0, "body"⟩, ⟨"body:22A", "21", "", 39, 2, "body"⟩, ⟨"body:22A", "22", "", 40, 2, "body"⟩, ⟨"body:22A", "21", "", 39, 2, "body"⟩, ⟨"body:22A", "22", "", 40, 2, "body"⟩, ⟨"body:22A", "26", "", 45, 3, "body"⟩, ⟨"body:22A", "22A", "1", 41, 0, "body"⟩, ⟨"body:24", "23", "", 42, 0, "body"⟩, ⟨"body:25", "22A", "", 41, 5, "body"⟩, ⟨"body:26", "25", "a", 44, 0, "body"⟩, ⟨"body:26", "25", "b", 44, 1, "body"⟩, ⟨"body:26", "26", "a", 45, 0, "body"⟩, ⟨"body:26", "26", "b", 45, 1, "body"⟩, ⟨"body:27", "26", "a", 45, 0, "body"⟩, ⟨"body:27", "26", "b", 45, 1, "body"⟩, ⟨"body:27", "27", "a", 46, 0, "body"⟩, ⟨"body:27", "27", "b", 46, 1, "body"⟩, ⟨"body:29", "23", "", 42, 0, "body"⟩, ⟨"body:30", "22", "", 40, 2, "body"⟩, ⟨"body:30", "23", "", 42, 0, "body"⟩, ⟨"body:30A", "22A", "", 41, 5, "body"⟩, ⟨"body:30A", "23", "", 42, 0, "body"⟩, ⟨"body:33", "32", "", 52, 3, "body"⟩, ⟨"body:33", "33", "1/a", 53, 1, "body"⟩, ⟨"body:34", "33", "", 53, 4, "body"⟩, ⟨"body:34", "32", "", 52, 3, "body"⟩, ⟨"body:35", "33", "", 53, 4, "body"⟩, ⟨"body:35", "35", "1", 55, 0, "body"⟩, ⟨"body:41", "40", "", 60, 4, "body"⟩, ⟨"body:45", "34", "", 54, 2, "body"⟩, ⟨"body:45", "35", "", 55, 2, "body"⟩, ⟨"body:45", "45", "a", 65, 0, "body"⟩, ⟨"body:51", "50", "", 70, 7, "body"⟩, ⟨"body:55", "3", "", 2, 4, "body"⟩, ⟨"body:55", "3", "", 2, 4, "body"⟩, ⟨"body:56", "10", "", 9, 0, "body"⟩, ⟨"body:57", "14", "", 14, 0, "body"⟩, ⟨"body:61", "46", "", 66, 0, "body"⟩, ⟨"body:62", "50", "", 70, 7, "body"⟩, ⟨"body:65", "53", "", 73, 8, "body"⟩, ⟨"body:69", "6", "", 5, 0, "body"⟩, ⟨"body:72", "31", "", 51, 1, "body"⟩, ⟨"body:74E", "54A", "", 75, 5, "body"⟩, ⟨"body:74E", "74B", "", 99, 2, "body"⟩, ⟨"body:74E", "74D", "", 101, 2, "body"⟩]
def instr_342_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-XLV-1860", 399), ("body:25", "Merchant Shipping Act, 1894", 962), ("body:25", "Merchant Shipping Act, 1923", 962), ("body:28", "Merchant Shipping Act, 1923", 962), ("body:28", "Merchant Shipping Act, 1923", 962), ("body:39", "ACT-XLV-1860", 399), ("body:44", "ACT-XLV-1860", 399), ("body:53", "ACT-V-1898", 164), ("body:72", "Posts Act, 1908", 962)]
def instr_342_defRefs : List (String × String × Nat) :=
  []
def instr_342 : Instr :=
  { code := "ACT-I-1917",
    title := "Inland Mechanically Propelled Vessels Act, 1917",
    year := 1917,
    sections := instr_342_sections,
    defs := instr_342_defs,
    internalRefs := instr_342_internalRefs,
    externalRefs := instr_342_externalRefs,
    defRefs := instr_342_defRefs }
theorem instr_342_missing_sec : internalMissingSectionFaults instr_342 = [] := by decide +kernel
theorem instr_342_omitted_sec : internalOmittedSectionFaults instr_342 = [] := by decide +kernel
theorem instr_342_missing_sub : internalMissingSubFaults instr_342 = [("body:9", "7", "i"), ("body:9", "7", "ii"), ("body:9", "7", "iii")] := by decide +kernel
theorem instr_342_omitted_sub : internalOmittedSubFaults instr_342 = [] := by decide +kernel
theorem instr_342_external : externalFaults statuteIndex statuteIndexTree instr_342 = [("body:25", "Merchant Shipping Act, 1894"), ("body:25", "Merchant Shipping Act, 1923"), ("body:28", "Merchant Shipping Act, 1923"), ("body:28", "Merchant Shipping Act, 1923"), ("body:72", "Posts Act, 1908")] := by decide +kernel
theorem instr_342_defrefs : defRefFaults instr_342 = [] := by decide +kernel
theorem instr_342_dup_secs : duplicateSectionKeys instr_342 = [] := by decide +kernel
def instr_342_dup_subs_expected_0 : List (String × String) := []
theorem instr_342_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_342_sections_0, [], [], [], []⟩ = instr_342_dup_subs_expected_0 := by decide +kernel
def instr_342_dup_subs_expected_1 : List (String × String) := []
theorem instr_342_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_342_sections_1, [], [], [], []⟩ = instr_342_dup_subs_expected_1 := by decide +kernel
theorem instr_342_dup_subs : duplicateSubPaths instr_342 = instr_342_dup_subs_expected_0 ++ (instr_342_dup_subs_expected_1) := ((splitDupSub instr_342_sections_0 (instr_342_sections_1)).trans (appEq instr_342_dup_subs_0 instr_342_dup_subs_1))
theorem instr_342_body_gaps : bodySectionGaps instr_342 = [] := by decide +kernel

-- ACT-III-1909: Insolvancy (Karachi Division) Act,1909
def instr_343_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:creditor", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:debt", .inForce⟩, ⟨"def:debtor", .inForce⟩, ⟨"bbb", .inForce⟩, ⟨"def:limits of the ordinary civil jurisdiction", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:official assignee", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:property", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:secured creditor", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:the Court", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:transfer of property", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"iiii", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4/expl", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩]
def instr_343_sections_1 : List Section :=
  [⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, []⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, []⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, []⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, []⟩,
   ⟨"body", "77", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, []⟩,
   ⟨"body", "79", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, []⟩,
   ⟨"body", "81", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "82", .inForce, []⟩,
   ⟨"body", "83", .inForce, []⟩,
   ⟨"body", "84", .inForce, []⟩,
   ⟨"body", "85", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "86", .inForce, []⟩,
   ⟨"body", "87", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "88", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "89", .inForce, []⟩,
   ⟨"body", "90", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, []⟩,
   ⟨"body", "92", .inForce, []⟩,
   ⟨"body", "93", .inForce, []⟩,
   ⟨"body", "94", .inForce, []⟩,
   ⟨"body", "95", .inForce, []⟩,
   ⟨"body", "96", .inForce, []⟩,
   ⟨"body", "97", .inForce, []⟩,
   ⟨"body", "98", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "99", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "100", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "101", .inForce, []⟩,
   ⟨"body", "102", .inForce, []⟩,
   ⟨"body", "103", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "104", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "105", .inForce, []⟩,
   ⟨"body", "106", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "107", .inForce, []⟩,
   ⟨"body", "108", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "109", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "110", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "111", .inForce, []⟩,
   ⟨"body", "112", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/kk", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩]⟩,
   ⟨"body", "113", .inForce, []⟩,
   ⟨"body", "114", .inForce, []⟩,
   ⟨"body", "115", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "116", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "117", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "118", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "119", .omitted, []⟩,
   ⟨"body", "120", .inForce, []⟩,
   ⟨"body", "121", .omitted, []⟩,
   ⟨"body", "122", .inForce, []⟩,
   ⟨"body", "123", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "124", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "125", .inForce, []⟩]
def instr_343_sections_2 : List Section :=
  [⟨"body", "126", .inForce, []⟩,
   ⟨"body", "127", .omitted, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, [⟨"prov", .inForce⟩]⟩,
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
   ⟨"sch2", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"sch2", "13", .inForce, []⟩,
   ⟨"sch2", "14", .inForce, []⟩,
   ⟨"sch2", "15", .inForce, []⟩,
   ⟨"sch2", "16", .inForce, []⟩,
   ⟨"sch2", "17", .inForce, []⟩,
   ⟨"sch2", "18", .inForce, []⟩,
   ⟨"sch2", "19", .inForce, []⟩,
   ⟨"sch2", "20", .inForce, []⟩,
   ⟨"sch2", "21", .inForce, []⟩,
   ⟨"sch2", "22", .inForce, []⟩,
   ⟨"sch2", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch2", "24", .inForce, []⟩,
   ⟨"sch2", "25", .inForce, []⟩,
   ⟨"sch2", "26", .inForce, []⟩,
   ⟨"sch2", "27", .inForce, []⟩]
def instr_343_sections : List Section :=
  instr_343_sections_0 ++ (instr_343_sections_1 ++ (instr_343_sections_2))
def instr_343_defs : List String :=
  ["creditor", "debt", "debtor", "limits of the ordinary civil jurisdiction", "official assignee", "prescribed", "property", "rules", "secured creditor", "the Court", "transfer of property"]
def instr_343_internalRefs : List InternalRef :=
  [⟨"body:6", "36", "", 36, 7, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "36", "", 36, 7, "body"⟩, ⟨"body:8", "6", "", 5, 8, "body"⟩, ⟨"body:8", "4", "", 3, 0, "body"⟩, ⟨"body:8", "8", "2/a", 7, 2, "body"⟩, ⟨"body:13", "13", "2", 12, 1, "body"⟩, ⟨"body:13", "13", "3", 12, 4, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:18A", "18A", "1", 18, 0, "body"⟩, ⟨"body:18A", "18A", "1", 18, 0, "body"⟩, ⟨"body:30", "23", "1", 23, 0, "body"⟩, ⟨"body:30", "23", "3", 23, 2, "body"⟩, ⟨"body:31", "31", "1", 31, 0, "body"⟩, ⟨"body:36", "36", "4", 36, 3, "body"⟩, ⟨"body:36", "36", "5", 36, 4, "body"⟩, ⟨"body:37", "36", "", 36, 7, "body"⟩, ⟨"body:38", "39", "", 39, 18, "body"⟩, ⟨"body:41", "23", "", 23, 3, "body"⟩, ⟨"body:45", "45", "1", 45, 0, "body"⟩, ⟨"body:46", "46", "1", 46, 0, "body"⟩, ⟨"body:46", "46", "2", 46, 1, "body"⟩, ⟨"body:49", "49", "1", 49, 0, "body"⟩, ⟨"body:49", "49", "1", 49, 0, "body"⟩, ⟨"body:52", "52", "2/c", 52, 6, "body"⟩, ⟨"body:52", "52", "2/c", 52, 6, "body"⟩, ⟨"body:64", "62", "", 62, 3, "body"⟩, ⟨"body:71", "71", "1", 71, 0, "body"⟩, ⟨"body:77", "112", "", 112, 21, "body"⟩, ⟨"body:81", "81", "1", 81, 0, "body"⟩, ⟨"body:98", "98", "1", 98, 0, "body"⟩, ⟨"body:101", "6", "", 5, 8, "body"⟩, ⟨"body:103", "21", "1", 21, 0, "body"⟩, ⟨"body:104", "103", "", 103, 15, "body"⟩, ⟨"body:105", "102", "", 102, 0, "body"⟩, ⟨"body:105", "103", "", 103, 15, "body"⟩, ⟨"body:109", "108", "", 108, 3, "body"⟩, ⟨"body:110", "108", "", 108, 3, "body"⟩, ⟨"body:110", "108", "", 108, 3, "body"⟩, ⟨"body:110", "109", "", 109, 4, "body"⟩, ⟨"body:111", "108", "", 108, 3, "body"⟩, ⟨"body:111", "109", "", 109, 4, "body"⟩, ⟨"body:111", "110", "", 110, 2, "body"⟩, ⟨"body:123", "122", "", 122, 0, "body"⟩]
def instr_343_externalRefs : List (String × String × Nat) :=
  [("body:14", "ACT-V-1920", 169), ("body:16", "ACT-V-1908", 165), ("body:36", "ACT-V-1908", 165), ("body:37", "ACT-V-1908", 165), ("body:39", "ACT-XLV-1860", 399), ("body:39", "ACT-XLV-1860", 399), ("body:58", "ACT-V-1908", 165), ("body:79", "ACT-XLV-1860", 399), ("body:79", "ACT-XLV-1860", 399), ("body:100", "ACT-V-1898", 164), ("body:104", "ACT-V-1898", 164), ("body:110", "ACT-III-1913", 53), ("body:117", "ACT-V-1908", 165), ("body:126", "ACT-V-1920", 169)]
def instr_343_defRefs : List (String × String × Nat) :=
  []
def instr_343 : Instr :=
  { code := "ACT-III-1909",
    title := "Insolvancy (Karachi Division) Act,1909",
    year := 1909,
    sections := instr_343_sections,
    defs := instr_343_defs,
    internalRefs := instr_343_internalRefs,
    externalRefs := instr_343_externalRefs,
    defRefs := instr_343_defRefs }
theorem instr_343_missing_sec : internalMissingSectionFaults instr_343 = [] := by decide +kernel
theorem instr_343_omitted_sec : internalOmittedSectionFaults instr_343 = [] := by decide +kernel
theorem instr_343_missing_sub : internalMissingSubFaults instr_343 = [] := by decide +kernel
theorem instr_343_omitted_sub : internalOmittedSubFaults instr_343 = [] := by decide +kernel
theorem instr_343_external : externalFaults statuteIndex statuteIndexTree instr_343 = [] := by decide +kernel
theorem instr_343_defrefs : defRefFaults instr_343 = [] := by decide +kernel
theorem instr_343_dup_secs : duplicateSectionKeys instr_343 = [] := by decide +kernel
def instr_343_dup_subs_expected_0 : List (String × String) := []
theorem instr_343_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_343_sections_0, [], [], [], []⟩ = instr_343_dup_subs_expected_0 := by decide +kernel
def instr_343_dup_subs_expected_1 : List (String × String) := []
theorem instr_343_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_343_sections_1, [], [], [], []⟩ = instr_343_dup_subs_expected_1 := by decide +kernel
def instr_343_dup_subs_expected_2 : List (String × String) := []
theorem instr_343_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_343_sections_2, [], [], [], []⟩ = instr_343_dup_subs_expected_2 := by decide +kernel
theorem instr_343_dup_subs : duplicateSubPaths instr_343 = instr_343_dup_subs_expected_0 ++ (instr_343_dup_subs_expected_1 ++ (instr_343_dup_subs_expected_2)) := ((splitDupSub instr_343_sections_0 (instr_343_sections_1 ++ (instr_343_sections_2))).trans (appEq instr_343_dup_subs_0 ((splitDupSub instr_343_sections_1 (instr_343_sections_2)).trans (appEq instr_343_dup_subs_1 instr_343_dup_subs_2))))
theorem instr_343_body_gaps : bodySectionGaps instr_343 = [] := by decide +kernel

-- ORD-XXXVII-1981: Inspection Agencies (Registration and Regulation) Ordinance, 1981
def instr_344_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:certificate of inspection", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"e", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Order", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:registration", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_344_defs : List String :=
  ["Authority", "certificate of inspection", "Council", "Order", "prescribed", "registration", "rules"]
def instr_344_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 0, "body"⟩, ⟨"body:2", "4", "", 3, 2, "body"⟩, ⟨"body:7", "5", "", 4, 0, "body"⟩]
def instr_344_externalRefs : List (String × String × Nat) :=
  [("body:2", "Registration (Importers and Exporters) Order, 1952", 962), ("body:2", "ACT-XXXIX-1950", 631)]
def instr_344_defRefs : List (String × String × Nat) :=
  []
def instr_344 : Instr :=
  { code := "ORD-XXXVII-1981",
    title := "Inspection Agencies (Registration and Regulation) Ordinance, 1981",
    year := 1981,
    sections := instr_344_sections,
    defs := instr_344_defs,
    internalRefs := instr_344_internalRefs,
    externalRefs := instr_344_externalRefs,
    defRefs := instr_344_defRefs }
theorem instr_344_missing_sec : internalMissingSectionFaults instr_344 = [] := by decide +kernel
theorem instr_344_omitted_sec : internalOmittedSectionFaults instr_344 = [] := by decide +kernel
theorem instr_344_missing_sub : internalMissingSubFaults instr_344 = [] := by decide +kernel
theorem instr_344_omitted_sub : internalOmittedSubFaults instr_344 = [] := by decide +kernel
theorem instr_344_external : externalFaults statuteIndex statuteIndexTree instr_344 = [("body:2", "Registration (Importers and Exporters) Order, 1952")] := by decide +kernel
theorem instr_344_defrefs : defRefFaults instr_344 = [] := by decide +kernel
theorem instr_344_dup_secs : duplicateSectionKeys instr_344 = [] := by decide +kernel
theorem instr_344_dup_subs : duplicateSubPaths instr_344 = [("body:2", "a"), ("body:2", "b"), ("body:2", "c")] := by decide +kernel
theorem instr_344_body_gaps : bodySectionGaps instr_344 = [] := by decide +kernel

-- ACT-XXXI-2018: Institute For Art and Culture Act, 2018
def instr_345_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Chancel or", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:constituent school", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:department", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:Institute Teacher", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:Patron", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:Representation Committees", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:School", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:Senate", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:teachers", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"xxx", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩]
def instr_345_sections_1 : List Section :=
  [⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/n/i", .inForce⟩, ⟨"2/n/ii", .inForce⟩, ⟨"2/n/ii", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_345_sections : List Section :=
  instr_345_sections_0 ++ (instr_345_sections_1)
def instr_345_defs : List String :=
  ["Academic Council", "Authority", "Chancel or", "Commission", "constituent school", "Dean", "department", "Faculty", "Institute", "Institute Teacher", "Patron", "prescribed", "Principal", "Representation Committees", "Review Panel", "Search Committee", "Schedule", "School", "Senate", "Syndicate", "teachers", "Vice-Chancellor"]
def instr_345_internalRefs : List InternalRef :=
  [⟨"body:2", "17", "", 16, 15, "body"⟩, ⟨"body:2", "25", "", 24, 14, "body"⟩, ⟨"body:3", "17", "", 16, 15, "body"⟩, ⟨"body:18", "25", "", 24, 14, "body"⟩, ⟨"body:18", "18", "1/t", 17, 21, "body"⟩, ⟨"body:18", "18", "1/i", 17, 9, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:18", "18", "1/h", 17, 8, "body"⟩, ⟨"body:19", "27", "", 26, 17, "body"⟩, ⟨"body:19", "28", "", 27, 12, "body"⟩, ⟨"body:21", "25", "", 24, 14, "body"⟩, ⟨"body:21", "21", "1/d", 20, 4, "body"⟩, ⟨"body:23", "25", "", 24, 14, "body"⟩, ⟨"body:25", "18", "", 17, 21, "body"⟩, ⟨"body:25", "21", "", 20, 13, "body"⟩, ⟨"body:25", "23", "", 22, 14, "body"⟩, ⟨"body:28", "6", "1", 5, 0, "body"⟩, ⟨"body:28", "28", "1/f", 27, 6, "body"⟩, ⟨"body:28", "28", "1/h", 27, 8, "body"⟩, ⟨"body:41", "27", "", 26, 17, "body"⟩, ⟨"body:41", "28", "", 27, 12, "body"⟩]
def instr_345_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:3", "ORD-LIII-2002", 717), ("body:22", "ACT-II-1882", 23), ("body:36", "ACT-XIX-1925", 359)]
def instr_345_defRefs : List (String × String × Nat) :=
  []
def instr_345 : Instr :=
  { code := "ACT-XXXI-2018",
    title := "Institute For Art and Culture Act, 2018",
    year := 2018,
    sections := instr_345_sections,
    defs := instr_345_defs,
    internalRefs := instr_345_internalRefs,
    externalRefs := instr_345_externalRefs,
    defRefs := instr_345_defRefs }
theorem instr_345_missing_sec : internalMissingSectionFaults instr_345 = [] := by decide +kernel
theorem instr_345_omitted_sec : internalOmittedSectionFaults instr_345 = [] := by decide +kernel
theorem instr_345_missing_sub : internalMissingSubFaults instr_345 = [("body:18", "18", "1/t")] := by decide +kernel
theorem instr_345_omitted_sub : internalOmittedSubFaults instr_345 = [] := by decide +kernel
theorem instr_345_external : externalFaults statuteIndex statuteIndexTree instr_345 = [] := by decide +kernel
theorem instr_345_defrefs : defRefFaults instr_345 = [] := by decide +kernel
theorem instr_345_dup_secs : duplicateSectionKeys instr_345 = [] := by decide +kernel
def instr_345_dup_subs_expected_0 : List (String × String) := [("body:2", "vii"), ("body:2", "xvii"), ("body:4", "xxvii"), ("body:12", "5/e"), ("body:17", "1/b/vii")]
theorem instr_345_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_345_sections_0, [], [], [], []⟩ = instr_345_dup_subs_expected_0 := by decide +kernel
def instr_345_dup_subs_expected_1 : List (String × String) := [("body:19", "2/n/ii")]
theorem instr_345_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_345_sections_1, [], [], [], []⟩ = instr_345_dup_subs_expected_1 := by decide +kernel
theorem instr_345_dup_subs : duplicateSubPaths instr_345 = instr_345_dup_subs_expected_0 ++ (instr_345_dup_subs_expected_1) := ((splitDupSub instr_345_sections_0 (instr_345_sections_1)).trans (appEq instr_345_dup_subs_0 instr_345_dup_subs_1))
theorem instr_345_body_gaps : bodySectionGaps instr_345 = [] := by decide +kernel

-- ACT-XV-2026: Institute of Management, Sciences and Technology Act, 2026
def instr_346_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:College", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:Constituent College", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Sponsoring body", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:Executive Committee", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:Officer", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:Patron", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:Professor Emeritus", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:Representation Committees", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:Teacher", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:Institute Teacher", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"1/u", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"1/b/viii", .inForce⟩, ⟨"1/b/ix", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩]
def instr_346_sections_1 : List Section :=
  [⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/n/i", .inForce⟩, ⟨"2/n/ii", .inForce⟩, ⟨"2/n/iii", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩]
def instr_346_sections : List Section :=
  instr_346_sections_0 ++ (instr_346_sections_1)
def instr_346_defs : List String :=
  ["Academic Council", "Authority", "Board", "Chancellor", "College", "Commission", "Constituent College", "Sponsoring body", "Dean", "Department", "Director", "Executive Committee", "Faculty", "Government", "Institute", "Officer", "Patron", "Prescribed", "Professor Emeritus", "Principal", "Registrar", "Review Panel", "Representation Committees", "Search Committee", "Rules", "Teacher", "Institute Teacher", "Vice-Chancellor"]
def instr_346_internalRefs : List InternalRef :=
  [⟨"body:10", "19", "", 18, 22, "body"⟩, ⟨"body:19", "25", "", 24, 14, "body"⟩, ⟨"body:19", "19", "1/e", 18, 6, "body"⟩, ⟨"body:19", "19", "1/f", 18, 7, "body"⟩, ⟨"body:19", "19", "1/g", 18, 8, "body"⟩, ⟨"body:19", "19", "1/h", 18, 9, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:19", "19", "1/e", 18, 6, "body"⟩, ⟨"body:19", "19", "1/f", 18, 7, "body"⟩, ⟨"body:19", "19", "1/g", 18, 8, "body"⟩, ⟨"body:19", "19", "1/e", 18, 6, "body"⟩, ⟨"body:19", "19", "1/f", 18, 7, "body"⟩, ⟨"body:20", "27", "", 26, 19, "body"⟩, ⟨"body:20", "28", "", 27, 13, "body"⟩, ⟨"body:21", "25", "", 24, 14, "body"⟩, ⟨"body:21", "21", "1/c", 20, 3, "body"⟩, ⟨"body:23", "25", "", 24, 14, "body"⟩, ⟨"body:25", "22", "", 21, 23, "body"⟩, ⟨"body:25", "24", "", 23, 14, "body"⟩, ⟨"body:27", "27", "1/a", 26, 1, "body"⟩, ⟨"body:27", "27", "1/l", 26, 12, "body"⟩, ⟨"body:28", "6", "1", 5, 0, "body"⟩, ⟨"body:28", "28", "1/g", 27, 7, "body"⟩, ⟨"body:28", "28", "1/i", 27, 9, "body"⟩, ⟨"body:33", "33", "a", 32, 0, "body"⟩, ⟨"body:41", "19", "4", 18, 13, "body"⟩]
def instr_346_externalRefs : List (String × String × Nat) :=
  [("body:3", "ORD-LIII-2002", 717), ("body:22", "ACT-II-1882", 23), ("body:36", "ACT-XIX-1925", 359)]
def instr_346_defRefs : List (String × String × Nat) :=
  []
def instr_346 : Instr :=
  { code := "ACT-XV-2026",
    title := "Institute of Management, Sciences and Technology Act, 2026",
    year := 2026,
    sections := instr_346_sections,
    defs := instr_346_defs,
    internalRefs := instr_346_internalRefs,
    externalRefs := instr_346_externalRefs,
    defRefs := instr_346_defRefs }
theorem instr_346_missing_sec : internalMissingSectionFaults instr_346 = [] := by decide +kernel
theorem instr_346_omitted_sec : internalOmittedSectionFaults instr_346 = [] := by decide +kernel
theorem instr_346_missing_sub : internalMissingSubFaults instr_346 = [] := by decide +kernel
theorem instr_346_omitted_sub : internalOmittedSubFaults instr_346 = [] := by decide +kernel
theorem instr_346_external : externalFaults statuteIndex statuteIndexTree instr_346 = [] := by decide +kernel
theorem instr_346_defrefs : defRefFaults instr_346 = [] := by decide +kernel
theorem instr_346_dup_secs : duplicateSectionKeys instr_346 = [] := by decide +kernel
def instr_346_dup_subs_expected_0 : List (String × String) := []
theorem instr_346_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_346_sections_0, [], [], [], []⟩ = instr_346_dup_subs_expected_0 := by decide +kernel
def instr_346_dup_subs_expected_1 : List (String × String) := []
theorem instr_346_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_346_sections_1, [], [], [], []⟩ = instr_346_dup_subs_expected_1 := by decide +kernel
theorem instr_346_dup_subs : duplicateSubPaths instr_346 = instr_346_dup_subs_expected_0 ++ (instr_346_dup_subs_expected_1) := ((splitDupSub instr_346_sections_0 (instr_346_sections_1)).trans (appEq instr_346_dup_subs_0 instr_346_dup_subs_1))
theorem instr_346_body_gaps : bodySectionGaps instr_346 = [] := by decide +kernel

-- ACT-XXIX-2018: Institute Of Science And Technology Bahawalpur Act, 2018
def instr_347_sections_0 : List Section :=
  [⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Chamber", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:employees", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:quality assurance", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:Rector", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:Teachers", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩]
def instr_347_sections_1 : List Section :=
  [⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/l/i", .inForce⟩, ⟨"2/l/ii", .inForce⟩, ⟨"2/l/iii", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"sch1", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩]⟩,
   ⟨"sch1", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩]
def instr_347_sections : List Section :=
  instr_347_sections_0 ++ (instr_347_sections_1)
def instr_347_defs : List String :=
  ["Academic Council", "Authority", "Board", "Chairperson", "Chamber", "Chancellor", "Commission", "Dean", "Department", "Director", "employees", "Faculty", "Government", "Institute", "prescribed", "quality assurance", "Rector", "Search Committee", "Rules", "Teachers"]
def instr_347_internalRefs : List InternalRef :=
  [⟨"body:2", "8", "", 6, 8, "body"⟩, ⟨"body:2", "13", "", 11, 7, "body"⟩, ⟨"body:8", "13", "2", 11, 1, "body"⟩, ⟨"body:8", "20", "", 18, 20, "body"⟩, ⟨"body:9", "8", "5", 6, 4, "body"⟩, ⟨"body:17", "2", "xvi", 0, 30, "body"⟩, ⟨"body:17", "7", "", 5, 10, "body"⟩, ⟨"body:17", "21", "", 19, 14, "body"⟩, ⟨"body:17", "17", "3", 15, 2, "body"⟩, ⟨"body:17", "17", "3", 15, 2, "body"⟩, ⟨"body:19", "19", "1/h", 17, 8, "body"⟩, ⟨"body:19", "19", "1/i", 17, 9, "body"⟩, ⟨"body:25", "6", "1", 4, 0, "body"⟩, ⟨"body:38", "24", "", 22, 16, "body"⟩, ⟨"body:38", "25", "", 23, 12, "body"⟩, ⟨"body:38", "19", "3", 17, 12, "body"⟩]
def instr_347_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:3", "ORD-LIII-2002", 717), ("body:32", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:33", "ACT-XIX-1925", 359)]
def instr_347_defRefs : List (String × String × Nat) :=
  []
def instr_347 : Instr :=
  { code := "ACT-XXIX-2018",
    title := "Institute Of Science And Technology Bahawalpur Act, 2018",
    year := 2018,
    sections := instr_347_sections,
    defs := instr_347_defs,
    internalRefs := instr_347_internalRefs,
    externalRefs := instr_347_externalRefs,
    defRefs := instr_347_defRefs }
theorem instr_347_missing_sec : internalMissingSectionFaults instr_347 = [] := by decide +kernel
theorem instr_347_omitted_sec : internalOmittedSectionFaults instr_347 = [] := by decide +kernel
theorem instr_347_missing_sub : internalMissingSubFaults instr_347 = [] := by decide +kernel
theorem instr_347_omitted_sub : internalOmittedSubFaults instr_347 = [] := by decide +kernel
theorem instr_347_external : externalFaults statuteIndex statuteIndexTree instr_347 = [("body:32", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_347_defrefs : defRefFaults instr_347 = [] := by decide +kernel
theorem instr_347_dup_secs : duplicateSectionKeys instr_347 = [] := by decide +kernel
def instr_347_dup_subs_expected_0 : List (String × String) := [("body:17", "3/a")]
theorem instr_347_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_347_sections_0, [], [], [], []⟩ = instr_347_dup_subs_expected_0 := by decide +kernel
def instr_347_dup_subs_expected_1 : List (String × String) := [("sch1:1", "1/e")]
theorem instr_347_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_347_sections_1, [], [], [], []⟩ = instr_347_dup_subs_expected_1 := by decide +kernel
theorem instr_347_dup_subs : duplicateSubPaths instr_347 = instr_347_dup_subs_expected_0 ++ (instr_347_dup_subs_expected_1) := ((splitDupSub instr_347_sections_0 (instr_347_sections_1)).trans (appEq instr_347_dup_subs_0 instr_347_dup_subs_1))
theorem instr_347_body_gaps : bodySectionGaps instr_347 = [] := by decide +kernel

-- ACT-XI-2010: Institute of Space Technology Act, 2010
def instr_348_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:affiliated college", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:college", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:constituent college", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:department", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Director-General", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:Head of Department", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:Institute teacher", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:Representation Committees", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"def:Senate", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/w", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"def:teachers", .inForce⟩, ⟨"1/y", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"xxxi", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩]
def instr_348_sections_1 : List Section :=
  [⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/n/i", .inForce⟩, ⟨"2/n/ii", .inForce⟩, ⟨"2/n/iii", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩]
def instr_348_sections : List Section :=
  instr_348_sections_0 ++ (instr_348_sections_1)
def instr_348_defs : List String :=
  ["Academic Council", "affiliated college", "Authority", "Chancellor", "college", "Commission", "constituent college", "Dean", "department", "Director-General", "Faculty", "Government", "Head of Department", "Institute", "Institute teacher", "prescribed", "Principal", "Representation Committees", "Review Panel", "Search Committee", "Senate", "rules", "Syndicate", "teachers", "Vice-Chancellor"]
def instr_348_internalRefs : List InternalRef :=
  [⟨"body:2", "15", "", 14, 14, "body"⟩, ⟨"body:2", "23", "", 22, 14, "body"⟩, ⟨"body:2", "8", "6/a", 7, 6, "body"⟩, ⟨"body:2", "11", "2", 10, 2, "body"⟩, ⟨"body:3", "15", "", 14, 14, "body"⟩, ⟨"body:8", "17", "", 16, 22, "body"⟩, ⟨"body:16", "23", "", 22, 14, "body"⟩, ⟨"body:16", "16", "1/f", 15, 7, "body"⟩, ⟨"body:16", "16", "1/g", 15, 8, "body"⟩, ⟨"body:16", "16", "1/h", 15, 9, "body"⟩, ⟨"body:16", "16", "1/i", 15, 10, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:16", "16", "1/f", 15, 7, "body"⟩, ⟨"body:16", "16", "1/g", 15, 8, "body"⟩, ⟨"body:16", "16", "1/h", 15, 9, "body"⟩, ⟨"body:16", "16", "1/f", 15, 7, "body"⟩, ⟨"body:16", "16", "1/g", 15, 8, "body"⟩, ⟨"body:19", "23", "", 22, 14, "body"⟩, ⟨"body:19", "19", "1/d", 18, 4, "body"⟩, ⟨"body:21", "23", "", 22, 14, "body"⟩, ⟨"body:23", "16", "", 15, 23, "body"⟩, ⟨"body:23", "19", "", 18, 13, "body"⟩, ⟨"body:23", "21", "", 20, 15, "body"⟩, ⟨"body:25", "25", "1/a", 24, 1, "body"⟩, ⟨"body:25", "25", "1/l", 24, 12, "body"⟩, ⟨"body:26", "6", "1", 5, 0, "body"⟩, ⟨"body:26", "26", "1/g", 25, 7, "body"⟩, ⟨"body:26", "26", "1/i", 25, 9, "body"⟩, ⟨"body:27", "27", "2", 26, 1, "body"⟩, ⟨"body:27", "27", "1", 26, 0, "body"⟩, ⟨"body:38", "25", "", 24, 19, "body"⟩, ⟨"body:38", "26", "", 25, 13, "body"⟩, ⟨"body:39", "16", "4", 15, 14, "body"⟩]
def instr_348_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:3", "Higher Education Commission Act, 2002", 962), ("body:20", "ACT-II-1882", 23), ("body:32", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:33", "Provident Fund Act, 1925", 962)]
def instr_348_defRefs : List (String × String × Nat) :=
  []
def instr_348 : Instr :=
  { code := "ACT-XI-2010",
    title := "Institute of Space Technology Act, 2010",
    year := 2010,
    sections := instr_348_sections,
    defs := instr_348_defs,
    internalRefs := instr_348_internalRefs,
    externalRefs := instr_348_externalRefs,
    defRefs := instr_348_defRefs }
theorem instr_348_missing_sec : internalMissingSectionFaults instr_348 = [] := by decide +kernel
theorem instr_348_omitted_sec : internalOmittedSectionFaults instr_348 = [] := by decide +kernel
theorem instr_348_missing_sub : internalMissingSubFaults instr_348 = [] := by decide +kernel
theorem instr_348_omitted_sub : internalOmittedSubFaults instr_348 = [] := by decide +kernel
theorem instr_348_external : externalFaults statuteIndex statuteIndexTree instr_348 = [("body:3", "Higher Education Commission Act, 2002"), ("body:32", "the Constitution of the Islamic Republic of Pakistan"), ("body:33", "Provident Fund Act, 1925")] := by decide +kernel
theorem instr_348_defrefs : defRefFaults instr_348 = [] := by decide +kernel
theorem instr_348_dup_secs : duplicateSectionKeys instr_348 = [] := by decide +kernel
def instr_348_dup_subs_expected_0 : List (String × String) := [("body:4", "xxi")]
theorem instr_348_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_348_sections_0, [], [], [], []⟩ = instr_348_dup_subs_expected_0 := by decide +kernel
def instr_348_dup_subs_expected_1 : List (String × String) := []
theorem instr_348_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_348_sections_1, [], [], [], []⟩ = instr_348_dup_subs_expected_1 := by decide +kernel
theorem instr_348_dup_subs : duplicateSubPaths instr_348 = instr_348_dup_subs_expected_0 ++ (instr_348_dup_subs_expected_1) := ((splitDupSub instr_348_sections_0 (instr_348_sections_1)).trans (appEq instr_348_dup_subs_0 instr_348_dup_subs_1))
theorem instr_348_body_gaps : bodySectionGaps instr_348 = [] := by decide +kernel

-- ACT-XXII-2012: Intellectual Property Organization of Pakistan Act, 2012
def instr_349_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Director General", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:employee", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Intellectual Property", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Intellectual Property Laws", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:offence", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Organization", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Secretary", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Tribunal", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/a/iv", .inForce⟩, ⟨"2/a/v", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"9/c", .inForce⟩, ⟨"9/d", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩]
def instr_349_defs : List String :=
  ["Board", "Chairman", "Code", "Director General", "employee", "Fund", "Intellectual Property", "Intellectual Property Laws", "Member", "offence", "Organization", "prescribed", "rules", "regulations", "Secretary", "Schedule", "Tribunal"]
def instr_349_internalRefs : List InternalRef :=
  [⟨"body:1", "15", "", 14, 0, "body"⟩, ⟨"body:1", "16", "", 15, 12, "body"⟩, ⟨"body:1", "17", "", 16, 9, "body"⟩, ⟨"body:1", "18", "", 17, 2, "body"⟩, ⟨"body:1", "19", "", 18, 0, "body"⟩, ⟨"body:2", "4", "", 3, 21, "body"⟩, ⟨"body:2", "9", "", 8, 5, "body"⟩, ⟨"body:2", "12", "", 11, 6, "body"⟩, ⟨"body:2", "26", "", 25, 7, "body"⟩, ⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:2", "16", "", 15, 12, "body"⟩, ⟨"body:4", "4", "2", 3, 1, "body"⟩, ⟨"body:4", "4", "2/a", 3, 2, "body"⟩, ⟨"body:4", "4", "7", 3, 14, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:9", "7", "", 6, 0, "body"⟩, ⟨"body:17", "17", "6", 16, 7, "body"⟩]
def instr_349_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:2", "ACT-V-1908", 165), ("body:17", "ACT-V-1908", 165), ("body:17", "ACT-V-1898", 164), ("body:17", "ACT-XLV-1860", 399), ("body:17", "ACT-XLV-1860", 399), ("body:24", "ACT-LXXI-1973", 151), ("body:25", "ACT-XLV-1860", 399), ("body:36", "ACT-LXXI-1973", 151)]
def instr_349_defRefs : List (String × String × Nat) :=
  []
def instr_349 : Instr :=
  { code := "ACT-XXII-2012",
    title := "Intellectual Property Organization of Pakistan Act, 2012",
    year := 2012,
    sections := instr_349_sections,
    defs := instr_349_defs,
    internalRefs := instr_349_internalRefs,
    externalRefs := instr_349_externalRefs,
    defRefs := instr_349_defRefs }
theorem instr_349_missing_sec : internalMissingSectionFaults instr_349 = [] := by decide +kernel
theorem instr_349_omitted_sec : internalOmittedSectionFaults instr_349 = [] := by decide +kernel
theorem instr_349_missing_sub : internalMissingSubFaults instr_349 = [] := by decide +kernel
theorem instr_349_omitted_sub : internalOmittedSubFaults instr_349 = [] := by decide +kernel
theorem instr_349_external : externalFaults statuteIndex statuteIndexTree instr_349 = [] := by decide +kernel
theorem instr_349_defrefs : defRefFaults instr_349 = [] := by decide +kernel
theorem instr_349_dup_secs : duplicateSectionKeys instr_349 = [] := by decide +kernel
theorem instr_349_dup_subs : duplicateSubPaths instr_349 = [] := by decide +kernel
theorem instr_349_body_gaps : bodySectionGaps instr_349 = [] := by decide +kernel

-- ACT-XIII-2023: Inter-Boards Coordination Commission Act, 2023
def instr_350_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:allied organizations", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:attestation", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:BISE", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:BoG", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:IBCC", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:director", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:director general", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:division concerned", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:equivalence", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:ED", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:forum", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:national coordinator", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:regulation", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:secretariat", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩]
def instr_350_defs : List String :=
  ["allied organizations", "attestation", "BISE", "BoG", "IBCC", "director", "director general", "division concerned", "equivalence", "ED", "forum", "member", "national coordinator", "prescribed", "regulation", "rules", "secretariat"]
def instr_350_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "5", 2, 14, "body"⟩]
def instr_350_externalRefs : List (String × String × Nat) :=
  [("body:10", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:16", "Provident Funds Act, 1925", 962)]
def instr_350_defRefs : List (String × String × Nat) :=
  []
def instr_350 : Instr :=
  { code := "ACT-XIII-2023",
    title := "Inter-Boards Coordination Commission Act, 2023",
    year := 2023,
    sections := instr_350_sections,
    defs := instr_350_defs,
    internalRefs := instr_350_internalRefs,
    externalRefs := instr_350_externalRefs,
    defRefs := instr_350_defRefs }
theorem instr_350_missing_sec : internalMissingSectionFaults instr_350 = [] := by decide +kernel
theorem instr_350_omitted_sec : internalOmittedSectionFaults instr_350 = [] := by decide +kernel
theorem instr_350_missing_sub : internalMissingSubFaults instr_350 = [] := by decide +kernel
theorem instr_350_omitted_sub : internalOmittedSubFaults instr_350 = [] := by decide +kernel
theorem instr_350_external : externalFaults statuteIndex statuteIndexTree instr_350 = [("body:10", "the Constitution of the Islamic Republic of Pakistan"), ("body:16", "Provident Funds Act, 1925")] := by decide +kernel
theorem instr_350_defrefs : defRefFaults instr_350 = [] := by decide +kernel
theorem instr_350_dup_secs : duplicateSectionKeys instr_350 = [] := by decide +kernel
theorem instr_350_dup_subs : duplicateSubPaths instr_350 = [] := by decide +kernel
theorem instr_350_body_gaps : bodySectionGaps instr_350 = [] := by decide +kernel

-- ACT-XXX-2022: Inter-Governmental Commercial Transactions Act, 2022
def instr_351_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:commercial agreement", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Cabinet Committee", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:commercial transaction", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Federal Government", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:inter-governmental framework agreement", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩]
def instr_351_defs : List String :=
  ["commercial agreement", "Cabinet Committee", "commercial transaction", "Federal Government", "inter-governmental framework agreement"]
def instr_351_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "2/c", 3, 11, "body"⟩, ⟨"body:4", "4", "2/d", 3, 11, "body"⟩]
def instr_351_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:9", "ACT-XIX-2017", 374), ("body:9", "ORD-LII-2000", 714), ("body:9", "ORD-XXII-2002", 873), ("body:9", "ACT-VIII-2017", 254), ("body:9", "ACT-XLII-1997", 389), ("body:9", "ACT-III-2015", 69)]
def instr_351_defRefs : List (String × String × Nat) :=
  []
def instr_351 : Instr :=
  { code := "ACT-XXX-2022",
    title := "Inter-Governmental Commercial Transactions Act, 2022",
    year := 2022,
    sections := instr_351_sections,
    defs := instr_351_defs,
    internalRefs := instr_351_internalRefs,
    externalRefs := instr_351_externalRefs,
    defRefs := instr_351_defRefs }
theorem instr_351_missing_sec : internalMissingSectionFaults instr_351 = [] := by decide +kernel
theorem instr_351_omitted_sec : internalOmittedSectionFaults instr_351 = [] := by decide +kernel
theorem instr_351_missing_sub : internalMissingSubFaults instr_351 = [("body:4", "4", "2/c"), ("body:4", "4", "2/d")] := by decide +kernel
theorem instr_351_omitted_sub : internalOmittedSubFaults instr_351 = [] := by decide +kernel
theorem instr_351_external : externalFaults statuteIndex statuteIndexTree instr_351 = [("body:2", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_351_defrefs : defRefFaults instr_351 = [] := by decide +kernel
theorem instr_351_dup_secs : duplicateSectionKeys instr_351 = [] := by decide +kernel
theorem instr_351_dup_subs : duplicateSubPaths instr_351 = [] := by decide +kernel
theorem instr_351_body_gaps : bodySectionGaps instr_351 = [] := by decide +kernel

-- ACT-XXXII-1839: Interest Act 1839
def instr_352_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_352_defs : List String :=
  []
def instr_352_internalRefs : List InternalRef :=
  []
def instr_352_externalRefs : List (String × String × Nat) :=
  []
def instr_352_defRefs : List (String × String × Nat) :=
  []
def instr_352 : Instr :=
  { code := "ACT-XXXII-1839",
    title := "Interest Act 1839",
    year := 1839,
    sections := instr_352_sections,
    defs := instr_352_defs,
    internalRefs := instr_352_internalRefs,
    externalRefs := instr_352_externalRefs,
    defRefs := instr_352_defRefs }
theorem instr_352_missing_sec : internalMissingSectionFaults instr_352 = [] := by decide +kernel
theorem instr_352_omitted_sec : internalOmittedSectionFaults instr_352 = [] := by decide +kernel
theorem instr_352_missing_sub : internalMissingSubFaults instr_352 = [] := by decide +kernel
theorem instr_352_omitted_sub : internalOmittedSubFaults instr_352 = [] := by decide +kernel
theorem instr_352_external : externalFaults statuteIndex statuteIndexTree instr_352 = [] := by decide +kernel
theorem instr_352_defrefs : defRefFaults instr_352 = [] := by decide +kernel
theorem instr_352_dup_secs : duplicateSectionKeys instr_352 = [] := by decide +kernel
theorem instr_352_dup_subs : duplicateSubPaths instr_352 = [] := by decide +kernel
theorem instr_352_body_gaps : bodySectionGaps instr_352 = [] := by decide +kernel

-- ACT-XXIV-2021: International Court of Justice (Review and Re-consideration) Act, 2021
def instr_353_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩]
def instr_353_defs : List String :=
  []
def instr_353_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 1, "body"⟩, ⟨"body:2", "2", "1", 1, 0, "body"⟩, ⟨"body:2", "2", "1", 1, 0, "body"⟩, ⟨"body:3", "2", "", 1, 8, "body"⟩]
def instr_353_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIX-1952", 632), ("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:5", "ACT-XXXIX-1952", 632)]
def instr_353_defRefs : List (String × String × Nat) :=
  []
def instr_353 : Instr :=
  { code := "ACT-XXIV-2021",
    title := "International Court of Justice (Review and Re-consideration) Act, 2021",
    year := 2021,
    sections := instr_353_sections,
    defs := instr_353_defs,
    internalRefs := instr_353_internalRefs,
    externalRefs := instr_353_externalRefs,
    defRefs := instr_353_defRefs }
theorem instr_353_missing_sec : internalMissingSectionFaults instr_353 = [] := by decide +kernel
theorem instr_353_omitted_sec : internalOmittedSectionFaults instr_353 = [] := by decide +kernel
theorem instr_353_missing_sub : internalMissingSubFaults instr_353 = [] := by decide +kernel
theorem instr_353_omitted_sub : internalOmittedSubFaults instr_353 = [] := by decide +kernel
theorem instr_353_external : externalFaults statuteIndex statuteIndexTree instr_353 = [("body:2", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_353_defrefs : defRefFaults instr_353 = [] := by decide +kernel
theorem instr_353_dup_secs : duplicateSectionKeys instr_353 = [] := by decide +kernel
theorem instr_353_dup_subs : duplicateSubPaths instr_353 = [] := by decide +kernel
theorem instr_353_body_gaps : bodySectionGaps instr_353 = [] := by decide +kernel

-- ORD-XX-1960: International Development Association Ordinance, 1960
def instr_354_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Agreement", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Association", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:member", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩]
def instr_354_defs : List String :=
  ["Agreement", "Association", "member"]
def instr_354_internalRefs : List InternalRef :=
  []
def instr_354_externalRefs : List (String × String × Nat) :=
  []
def instr_354_defRefs : List (String × String × Nat) :=
  []
def instr_354 : Instr :=
  { code := "ORD-XX-1960",
    title := "International Development Association Ordinance, 1960",
    year := 1960,
    sections := instr_354_sections,
    defs := instr_354_defs,
    internalRefs := instr_354_internalRefs,
    externalRefs := instr_354_externalRefs,
    defRefs := instr_354_defRefs }
theorem instr_354_missing_sec : internalMissingSectionFaults instr_354 = [] := by decide +kernel
theorem instr_354_omitted_sec : internalOmittedSectionFaults instr_354 = [] := by decide +kernel
theorem instr_354_missing_sub : internalMissingSubFaults instr_354 = [] := by decide +kernel
theorem instr_354_omitted_sub : internalOmittedSubFaults instr_354 = [] := by decide +kernel
theorem instr_354_external : externalFaults statuteIndex statuteIndexTree instr_354 = [] := by decide +kernel
theorem instr_354_defrefs : defRefFaults instr_354 = [] := by decide +kernel
theorem instr_354_dup_secs : duplicateSectionKeys instr_354 = [] := by decide +kernel
theorem instr_354_dup_subs : duplicateSubPaths instr_354 = [] := by decide +kernel
theorem instr_354_body_gaps : bodySectionGaps instr_354 = [] := by decide +kernel

-- ACT-XXVIII-1956: International Finance Corporation Act, 1956
def instr_355_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:agreement", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Corporation", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:member", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩]
def instr_355_defs : List String :=
  ["agreement", "Corporation", "member"]
def instr_355_internalRefs : List InternalRef :=
  []
def instr_355_externalRefs : List (String × String × Nat) :=
  []
def instr_355_defRefs : List (String × String × Nat) :=
  []
def instr_355 : Instr :=
  { code := "ACT-XXVIII-1956",
    title := "International Finance Corporation Act, 1956",
    year := 1956,
    sections := instr_355_sections,
    defs := instr_355_defs,
    internalRefs := instr_355_internalRefs,
    externalRefs := instr_355_externalRefs,
    defRefs := instr_355_defRefs }
theorem instr_355_missing_sec : internalMissingSectionFaults instr_355 = [] := by decide +kernel
theorem instr_355_omitted_sec : internalOmittedSectionFaults instr_355 = [] := by decide +kernel
theorem instr_355_missing_sub : internalMissingSubFaults instr_355 = [] := by decide +kernel
theorem instr_355_omitted_sub : internalOmittedSubFaults instr_355 = [] := by decide +kernel
theorem instr_355_external : externalFaults statuteIndex statuteIndexTree instr_355 = [] := by decide +kernel
theorem instr_355_defrefs : defRefFaults instr_355 = [] := by decide +kernel
theorem instr_355_dup_secs : duplicateSectionKeys instr_355 = [] := by decide +kernel
theorem instr_355_dup_subs : duplicateSubPaths instr_355 = [] := by decide +kernel
theorem instr_355_body_gaps : bodySectionGaps instr_355 = [] := by decide +kernel

-- ACT-XIV-2022: International Institute of Science, Arts and Technology Act, 2022
def instr_356_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Board of Governors", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Company", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:Constituent Collage", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:Institute Teacher", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:Patron", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:Representation Committees", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:Teachers", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩, ⟨"4/iv", .inForce⟩, ⟨"4/v", .inForce⟩, ⟨"4/vi", .inForce⟩, ⟨"4/vii", .inForce⟩, ⟨"4/viii", .inForce⟩, ⟨"4/ix", .inForce⟩, ⟨"4/x", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"3/vi", .inForce⟩, ⟨"3/vii", .inForce⟩, ⟨"3/viii", .inForce⟩, ⟨"3/viii/a", .inForce⟩, ⟨"3/viii/b", .inForce⟩, ⟨"3/viii/c", .inForce⟩, ⟨"3/viii/d", .inForce⟩, ⟨"3/viii/e", .inForce⟩, ⟨"3/viii/f", .inForce⟩, ⟨"3/viii/g", .inForce⟩, ⟨"3/viii/h", .inForce⟩, ⟨"3/viii/i", .inForce⟩, ⟨"3/ix", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_356_sections_1 : List Section :=
  [⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"3/vi", .inForce⟩, ⟨"3/vii", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"1/b/viii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/n/i", .inForce⟩, ⟨"2/n/ii", .inForce⟩, ⟨"2/n/iii", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, []⟩]
def instr_356_sections : List Section :=
  instr_356_sections_0 ++ (instr_356_sections_1)
def instr_356_defs : List String :=
  ["Academic Council", "Authority", "Board of Governors", "Chancellor", "Company", "Commission", "Constituent Collage", "Dean", "Department", "Director", "Faculty", "Government", "Institute", "Institute Teacher", "Patron", "Prescribed", "Principal", "Representation Committees", "Review Panel", "Search Committee", "Schedule", "Syndicate", "Teachers", "Vice-Chancellor"]
def instr_356_internalRefs : List InternalRef :=
  [⟨"body:2", "20", "", 19, 15, "body"⟩, ⟨"body:2", "25", "", 24, 23, "body"⟩, ⟨"body:3", "17", "", 16, 15, "body"⟩, ⟨"body:10", "24", "", 23, 16, "body"⟩, ⟨"body:21", "28", "", 27, 14, "body"⟩, ⟨"body:21", "21", "1/f", 20, 6, "body"⟩, ⟨"body:21", "21", "1/g", 20, 7, "body"⟩, ⟨"body:21", "21", "1/h", 20, 8, "body"⟩, ⟨"body:21", "21", "1/i", 20, 9, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:21", "21", "1/h", 20, 8, "body"⟩, ⟨"body:21", "21", "1/f", 20, 6, "body"⟩, ⟨"body:21", "21", "1/g", 20, 7, "body"⟩, ⟨"body:22", "31", "", 30, 13, "body"⟩, ⟨"body:22", "32", "", 31, 0, "body"⟩, ⟨"body:24", "28", "", 27, 14, "body"⟩, ⟨"body:24", "24", "1/d", 23, 4, "body"⟩, ⟨"body:26", "28", "", 27, 14, "body"⟩, ⟨"body:28", "21", "", 20, 22, "body"⟩, ⟨"body:28", "25", "", 24, 23, "body"⟩, ⟨"body:28", "27", "", 26, 14, "body"⟩, ⟨"body:30", "30", "1/a", 29, 1, "body"⟩, ⟨"body:30", "30", "1/i", 29, 9, "body"⟩, ⟨"body:31", "6", "1", 5, 0, "body"⟩, ⟨"body:31", "31", "1/f", 30, 6, "body"⟩, ⟨"body:31", "31", "1/h", 30, 8, "body"⟩, ⟨"body:44", "30", "", 29, 18, "body"⟩, ⟨"body:44", "31", "", 30, 13, "body"⟩]
def instr_356_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XIX-2017", 374), ("body:2", "ORD-LIII-2002", 717), ("body:3", "Higher Education Commission Act, 2002", 962), ("body:25", "ACT-II-1882", 23)]
def instr_356_defRefs : List (String × String × Nat) :=
  []
def instr_356 : Instr :=
  { code := "ACT-XIV-2022",
    title := "International Institute of Science, Arts and Technology Act, 2022",
    year := 2022,
    sections := instr_356_sections,
    defs := instr_356_defs,
    internalRefs := instr_356_internalRefs,
    externalRefs := instr_356_externalRefs,
    defRefs := instr_356_defRefs }
theorem instr_356_missing_sec : internalMissingSectionFaults instr_356 = [] := by decide +kernel
theorem instr_356_omitted_sec : internalOmittedSectionFaults instr_356 = [] := by decide +kernel
theorem instr_356_missing_sub : internalMissingSubFaults instr_356 = [] := by decide +kernel
theorem instr_356_omitted_sub : internalOmittedSubFaults instr_356 = [] := by decide +kernel
theorem instr_356_external : externalFaults statuteIndex statuteIndexTree instr_356 = [("body:3", "Higher Education Commission Act, 2002")] := by decide +kernel
theorem instr_356_defrefs : defRefFaults instr_356 = [] := by decide +kernel
theorem instr_356_dup_secs : duplicateSectionKeys instr_356 = [] := by decide +kernel
def instr_356_dup_subs_expected_0 : List (String × String) := []
theorem instr_356_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_356_sections_0, [], [], [], []⟩ = instr_356_dup_subs_expected_0 := by decide +kernel
def instr_356_dup_subs_expected_1 : List (String × String) := [("body:31", "1/h")]
theorem instr_356_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_356_sections_1, [], [], [], []⟩ = instr_356_dup_subs_expected_1 := by decide +kernel
theorem instr_356_dup_subs : duplicateSubPaths instr_356 = instr_356_dup_subs_expected_0 ++ (instr_356_dup_subs_expected_1) := ((splitDupSub instr_356_sections_0 (instr_356_sections_1)).trans (appEq instr_356_dup_subs_0 instr_356_dup_subs_1))
theorem instr_356_body_gaps : bodySectionGaps instr_356 = [] := by decide +kernel

-- ORD-XXX-1985: International Islamic University Ordinance, 1985
def instr_357_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Academy", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Board of Trustees", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Board of Governors", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Director General", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:President", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Pro-Chancellor", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Rector", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Trust", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Teachers", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Vice-President", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/j", .inForce⟩, ⟨"4/k", .inForce⟩, ⟨"4/l", .inForce⟩, ⟨"4/m", .inForce⟩, ⟨"4/n", .inForce⟩, ⟨"4/o", .inForce⟩, ⟨"4/p", .inForce⟩, ⟨"4/q", .inForce⟩, ⟨"4/r", .inForce⟩, ⟨"4/s", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/ii", .inForce⟩, ⟨"5/iii", .inForce⟩, ⟨"5/iv", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"1/xii", .inForce⟩, ⟨"1/xiii", .inForce⟩, ⟨"1/xiv", .inForce⟩, ⟨"1/xv", .inForce⟩, ⟨"1/xvi", .inForce⟩, ⟨"1/xvii", .inForce⟩, ⟨"1/xviii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/xiv", .inForce⟩, ⟨"2/xv", .inForce⟩, ⟨"2/xvi", .inForce⟩, ⟨"2/xvii", .inForce⟩, ⟨"2/xviii", .inForce⟩, ⟨"2/xix", .inForce⟩, ⟨"2/xx", .inForce⟩, ⟨"2/xxi", .inForce⟩, ⟨"2/xxii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"7/e", .inForce⟩, ⟨"7/f", .inForce⟩, ⟨"7/g", .inForce⟩, ⟨"7/h", .inForce⟩, ⟨"7/i", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩]⟩]
def instr_357_sections_1 : List Section :=
  [⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩, ⟨"4/iv", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"1/xii", .inForce⟩, ⟨"1/xiii", .inForce⟩, ⟨"1/xiv", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"sch1", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iii/a", .inForce⟩, ⟨"2/iii/b", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩]
def instr_357_sections_2 : List Section :=
  [⟨"sch1", "3", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iii/a", .inForce⟩, ⟨"2/iii/b", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, []⟩]
def instr_357_sections : List Section :=
  instr_357_sections_0 ++ (instr_357_sections_1 ++ (instr_357_sections_2))
def instr_357_defs : List String :=
  ["Academic Council", "Academy", "Authority", "Board of Trustees", "Board of Governors", "Chancellor", "Dean", "Director General", "Government", "Institute", "prescribed", "President", "Pro-Chancellor", "Rector", "Rules", "Trust", "Teachers", "University", "Vice-President"]
def instr_357_internalRefs : List InternalRef :=
  [⟨"body:10", "10", "1", 8, 0, "body"⟩, ⟨"body:10", "10", "1", 8, 0, "body"⟩, ⟨"body:10", "10", "3", 8, 6, "body"⟩, ⟨"body:17", "17", "6", 15, 45, "body"⟩, ⟨"body:21", "21", "1", 19, 0, "body"⟩, ⟨"body:36", "36", "1", 34, 3, "body"⟩, ⟨"body:45", "28", "", 26, 8, "body"⟩]
def instr_357_externalRefs : List (String × String × Nat) :=
  [("body:4", "Islamic University Ordinance, 1980", 962), ("body:49", "Islamic University Ordinance, 1980", 962), ("sch1:1", "Islamic University Ordinance, 1980", 962)]
def instr_357_defRefs : List (String × String × Nat) :=
  []
def instr_357 : Instr :=
  { code := "ORD-XXX-1985",
    title := "International Islamic University Ordinance, 1985",
    year := 1985,
    sections := instr_357_sections,
    defs := instr_357_defs,
    internalRefs := instr_357_internalRefs,
    externalRefs := instr_357_externalRefs,
    defRefs := instr_357_defRefs }
theorem instr_357_missing_sec : internalMissingSectionFaults instr_357 = [] := by decide +kernel
theorem instr_357_omitted_sec : internalOmittedSectionFaults instr_357 = [] := by decide +kernel
theorem instr_357_missing_sub : internalMissingSubFaults instr_357 = [("body:36", "36", "1")] := by decide +kernel
theorem instr_357_omitted_sub : internalOmittedSubFaults instr_357 = [] := by decide +kernel
theorem instr_357_external : externalFaults statuteIndex statuteIndexTree instr_357 = [("body:4", "Islamic University Ordinance, 1980"), ("body:49", "Islamic University Ordinance, 1980"), ("sch1:1", "Islamic University Ordinance, 1980")] := by decide +kernel
theorem instr_357_defrefs : defRefFaults instr_357 = [] := by decide +kernel
theorem instr_357_dup_secs : duplicateSectionKeys instr_357 = ["sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:5", "sch1:6", "sch1:7", "sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:5", "sch1:6", "sch1:7", "sch1:8", "sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:5", "sch1:6", "sch1:7", "sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:5", "sch1:6", "sch1:7"] := by decide +kernel
def instr_357_dup_subs_expected_0 : List (String × String) := []
theorem instr_357_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_357_sections_0, [], [], [], []⟩ = instr_357_dup_subs_expected_0 := by decide +kernel
def instr_357_dup_subs_expected_1 : List (String × String) := []
theorem instr_357_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_357_sections_1, [], [], [], []⟩ = instr_357_dup_subs_expected_1 := by decide +kernel
def instr_357_dup_subs_expected_2 : List (String × String) := []
theorem instr_357_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_357_sections_2, [], [], [], []⟩ = instr_357_dup_subs_expected_2 := by decide +kernel
theorem instr_357_dup_subs : duplicateSubPaths instr_357 = instr_357_dup_subs_expected_0 ++ (instr_357_dup_subs_expected_1 ++ (instr_357_dup_subs_expected_2)) := ((splitDupSub instr_357_sections_0 (instr_357_sections_1 ++ (instr_357_sections_2))).trans (appEq instr_357_dup_subs_0 ((splitDupSub instr_357_sections_1 (instr_357_sections_2)).trans (appEq instr_357_dup_subs_1 instr_357_dup_subs_2))))
theorem instr_357_body_gaps : bodySectionGaps instr_357 = [3] := by decide +kernel

-- ACT-XLIII-1950: International Monetary Fund (IMF) and Bank Act , 1950
def instr_358_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "5A", .inForce, []⟩,
   ⟨"body", "6", .omitted, []⟩,
   ⟨"body", "7", .omitted, []⟩,
   ⟨"sch1", "partI", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iii/a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "partI/i", .inForce, []⟩,
   ⟨"sch1", "partI/ii", .inForce, []⟩,
   ⟨"sch1", "partI/iii", .inForce, []⟩,
   ⟨"sch1", "partI/i", .inForce, []⟩,
   ⟨"sch1", "partI/ii", .inForce, []⟩,
   ⟨"sch1", "partI/iii", .inForce, [⟨"a", .inForce⟩]⟩,
   ⟨"sch1", "partI/b", .inForce, []⟩,
   ⟨"sch1", "partI/c", .inForce, []⟩,
   ⟨"sch1", "partI/i", .inForce, []⟩,
   ⟨"sch1", "partI/ii", .inForce, []⟩,
   ⟨"sch1", "partII", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iii/a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch1", "partII/i", .inForce, []⟩,
   ⟨"sch1", "partII/ii", .inForce, []⟩,
   ⟨"sch1", "partII/iii", .inForce, []⟩,
   ⟨"sch1", "partII/i", .inForce, []⟩,
   ⟨"sch1", "partII/ii", .inForce, []⟩,
   ⟨"sch1", "partII/iii", .inForce, [⟨"a", .inForce⟩]⟩,
   ⟨"sch1", "partII/b", .inForce, []⟩,
   ⟨"sch1", "partII/c", .inForce, []⟩,
   ⟨"sch1", "partII/i", .inForce, []⟩,
   ⟨"sch1", "partII/ii", .inForce, []⟩,
   ⟨"sch1", "partII/d", .inForce, []⟩,
   ⟨"sch1", "partII/i", .inForce, []⟩,
   ⟨"sch1", "partII/ii", .inForce, []⟩]
def instr_358_defs : List String :=
  []
def instr_358_internalRefs : List InternalRef :=
  []
def instr_358_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-XLV-1860", 399), ("body:4", "Income-Tax Ordinance, 1979", 962), ("body:4", "Income-Tax Ordinance, 1979", 962), ("body:4", "Income-Tax Ordinance, 1979", 962), ("body:4", "Income-Tax Ordinance, 1979", 962), ("body:4", "ACT-XLV-1860", 399), ("body:4", "ACT-XLV-1860", 399)]
def instr_358_defRefs : List (String × String × Nat) :=
  []
def instr_358 : Instr :=
  { code := "ACT-XLIII-1950",
    title := "International Monetary Fund (IMF) and Bank Act , 1950",
    year := 1950,
    sections := instr_358_sections,
    defs := instr_358_defs,
    internalRefs := instr_358_internalRefs,
    externalRefs := instr_358_externalRefs,
    defRefs := instr_358_defRefs }
theorem instr_358_missing_sec : internalMissingSectionFaults instr_358 = [] := by decide +kernel
theorem instr_358_omitted_sec : internalOmittedSectionFaults instr_358 = [] := by decide +kernel
theorem instr_358_missing_sub : internalMissingSubFaults instr_358 = [] := by decide +kernel
theorem instr_358_omitted_sub : internalOmittedSubFaults instr_358 = [] := by decide +kernel
theorem instr_358_external : externalFaults statuteIndex statuteIndexTree instr_358 = [("body:4", "Income-Tax Ordinance, 1979"), ("body:4", "Income-Tax Ordinance, 1979"), ("body:4", "Income-Tax Ordinance, 1979"), ("body:4", "Income-Tax Ordinance, 1979")] := by decide +kernel
theorem instr_358_defrefs : defRefFaults instr_358 = [] := by decide +kernel
theorem instr_358_dup_secs : duplicateSectionKeys instr_358 = ["sch1:partI/i", "sch1:partI/ii", "sch1:partI/iii", "sch1:partI/i", "sch1:partI/ii", "sch1:partII/i", "sch1:partII/ii", "sch1:partII/iii", "sch1:partII/i", "sch1:partII/ii", "sch1:partII/i", "sch1:partII/ii"] := by decide +kernel
theorem instr_358_dup_subs : duplicateSubPaths instr_358 = [("body:2", "3/c")] := by decide +kernel
theorem instr_358_body_gaps : bodySectionGaps instr_358 = [] := by decide +kernel

-- ACT-I-2013: Investigation for fair Trial Act, 2013
def instr_359_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"def:applicant", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:authorized officer", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:competent authority", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Designated Agency or Body", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:expert", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Intercepted material", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Judge", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Minister", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Register", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Suspect", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Scheduled offence", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Service provider", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Warrant", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch3", "1", .inForce, []⟩,
   ⟨"sch3", "2", .inForce, []⟩,
   ⟨"sch3", "3", .inForce, []⟩,
   ⟨"sch3", "4", .inForce, []⟩,
   ⟨"sch4", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch4", "partI/1", .inForce, []⟩,
   ⟨"sch4", "partI/2", .inForce, []⟩,
   ⟨"sch4", "partII", .inForce, []⟩]
def instr_359_defs : List String :=
  ["applicant", "authorized officer", "competent authority", "Court", "Designated Agency or Body", "expert", "Intercepted material", "Judge", "Minister", "Register", "Suspect", "Schedule", "Scheduled offence", "Service provider", "Warrant"]
def instr_359_internalRefs : List InternalRef :=
  [⟨"body:3", "4", "", 3, 0, "body"⟩, ⟨"body:3", "17", "", 16, 4, "body"⟩, ⟨"body:3", "9", "2", 8, 1, "body"⟩, ⟨"body:3", "11", "", 10, 5, "body"⟩, ⟨"body:3", "21", "", 20, 0, "body"⟩, ⟨"body:3", "11", "", 10, 5, "body"⟩, ⟨"body:6", "5", "", 4, 0, "body"⟩, ⟨"body:9", "11", "", 10, 5, "body"⟩, ⟨"body:9", "3", "j", 2, 22, "body"⟩, ⟨"body:11", "10", "", 9, 6, "body"⟩, ⟨"body:12", "8", "b", 7, 1, "body"⟩, ⟨"body:15", "14", "", 13, 1, "body"⟩, ⟨"body:23", "23", "1", 22, 0, "body"⟩, ⟨"body:25", "3", "f", 2, 10, "body"⟩, ⟨"body:29", "29", "1", 28, 0, "body"⟩, ⟨"body:29", "29", "2", 28, 1, "body"⟩, ⟨"body:34", "34", "1", 33, 0, "body"⟩]
def instr_359_externalRefs : List (String × String × Nat) :=
  [("body:22", "ACT-V-1898", 164), ("body:22", "ACT-V-1898", 164), ("body:23", "PO-X-1984", 961), ("body:25", "ACT-V-1898", 164), ("body:38", "ACT-V-1898", 164), ("body:38", "PO-X-1984", 961), ("sch1:1", "ACT-IV-1974", 88), ("sch1:2", "ACT-VII-1974", 224), ("sch1:3", "ACT-XXVII-1997", 571), ("sch1:4", "ORD-III-2001", 688), ("sch1:5", "ACT-V-2010", 179), ("sch1:5", "ACT-XXVII-1997", 571), ("sch4:partI/1", "Investigation for Fair Trial Act, 2012", 962), ("sch4:partII", "Investigation for Fair Trial Act, 2012", 962)]
def instr_359_defRefs : List (String × String × Nat) :=
  []
def instr_359 : Instr :=
  { code := "ACT-I-2013",
    title := "Investigation for fair Trial Act, 2013",
    year := 2013,
    sections := instr_359_sections,
    defs := instr_359_defs,
    internalRefs := instr_359_internalRefs,
    externalRefs := instr_359_externalRefs,
    defRefs := instr_359_defRefs }
theorem instr_359_missing_sec : internalMissingSectionFaults instr_359 = [] := by decide +kernel
theorem instr_359_omitted_sec : internalOmittedSectionFaults instr_359 = [] := by decide +kernel
theorem instr_359_missing_sub : internalMissingSubFaults instr_359 = [] := by decide +kernel
theorem instr_359_omitted_sub : internalOmittedSubFaults instr_359 = [] := by decide +kernel
theorem instr_359_external : externalFaults statuteIndex statuteIndexTree instr_359 = [("sch4:partI/1", "Investigation for Fair Trial Act, 2012"), ("sch4:partII", "Investigation for Fair Trial Act, 2012")] := by decide +kernel
theorem instr_359_defrefs : defRefFaults instr_359 = [] := by decide +kernel
theorem instr_359_dup_secs : duplicateSectionKeys instr_359 = [] := by decide +kernel
theorem instr_359_dup_subs : duplicateSubPaths instr_359 = [("body:3", "a"), ("body:3", "b")] := by decide +kernel
theorem instr_359_body_gaps : bodySectionGaps instr_359 = [] := by decide +kernel

-- ORD-IV-1966: Investment Corporation of Pakistan Ordinance, 1966
def instr_360_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:advance", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:bond", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:company", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:constituent institution", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Corporation", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:debenture", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Deposit Account", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"jj", .inForce⟩, ⟨"def:ICP Mutual Funds", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:institution", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:investment", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Managing Director", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:prospectus", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:rule", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:securities", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:share", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:State Bank", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:underwriting", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"14/a", .inForce⟩, ⟨"14/b", .inForce⟩, ⟨"14/c", .inForce⟩, ⟨"14/d", .inForce⟩, ⟨"14/e", .inForce⟩, ⟨"14/f", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"17", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/cc", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_360_defs : List String :=
  ["advance", "Board", "bond", "Chairman", "company", "constituent institution", "Corporation", "debenture", "Deposit Account", "Director", "ICP Mutual Funds", "institution", "investment", "Managing Director", "prescribed", "prospectus", "regulations", "rule", "securities", "share", "State Bank", "underwriting"]
def instr_360_internalRefs : List InternalRef :=
  [⟨"body:11", "12", "", 11, 11, "body"⟩, ⟨"body:11", "11", "3", 10, 2, "body"⟩, ⟨"body:12", "13", "2", 12, 1, "body"⟩, ⟨"body:12", "14", "2", 13, 1, "body"⟩, ⟨"body:12", "12", "1/c", 11, 3, "body"⟩, ⟨"body:12", "12", "1/c", 11, 3, "body"⟩, ⟨"body:16", "12", "1", 11, 0, "body"⟩, ⟨"body:16", "16", "1/b", 15, 2, "body"⟩, ⟨"body:27", "27", "1", 26, 0, "body"⟩, ⟨"body:28", "28", "1", 27, 0, "body"⟩]
def instr_360_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Act, 1913", 962), ("body:2", "Companies Act, 1913", 962), ("body:2", "ACT-XXXIII-1956", 617), ("body:3", "ORD-LVII-1962", 726), ("body:5", "ACT-II-1882", 23), ("body:5", "Insurance Act, 1938", 962), ("body:5", "ORD-LVII-1962", 726), ("body:28", "ORD-X-1961", 775)]
def instr_360_defRefs : List (String × String × Nat) :=
  []
def instr_360 : Instr :=
  { code := "ORD-IV-1966",
    title := "Investment Corporation of Pakistan Ordinance, 1966",
    year := 1966,
    sections := instr_360_sections,
    defs := instr_360_defs,
    internalRefs := instr_360_internalRefs,
    externalRefs := instr_360_externalRefs,
    defRefs := instr_360_defRefs }
theorem instr_360_missing_sec : internalMissingSectionFaults instr_360 = [] := by decide +kernel
theorem instr_360_omitted_sec : internalOmittedSectionFaults instr_360 = [] := by decide +kernel
theorem instr_360_missing_sub : internalMissingSubFaults instr_360 = [] := by decide +kernel
theorem instr_360_omitted_sub : internalOmittedSubFaults instr_360 = [] := by decide +kernel
theorem instr_360_external : externalFaults statuteIndex statuteIndexTree instr_360 = [("body:2", "Companies Act, 1913"), ("body:2", "Companies Act, 1913"), ("body:5", "Insurance Act, 1938")] := by decide +kernel
theorem instr_360_defrefs : defRefFaults instr_360 = [] := by decide +kernel
theorem instr_360_dup_secs : duplicateSectionKeys instr_360 = [] := by decide +kernel
theorem instr_360_dup_subs : duplicateSubPaths instr_360 = [("body:23", "17")] := by decide +kernel
theorem instr_360_body_gaps : bodySectionGaps instr_360 = [] := by decide +kernel

-- ORD-XXVI-1962: Iqbal Academy Ordinance, 1962
def instr_361_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academy", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Act", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Governing Body", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Executive Committee", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .omitted, []⟩]
def instr_361_defs : List String :=
  ["Academy", "Act", "Governing Body", "Executive Committee", "prescribed"]
def instr_361_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:23", "23", "1", 22, 0, "body"⟩]
def instr_361_externalRefs : List (String × String × Nat) :=
  [("body:2", "Iqbal Academy Act, 1951", 962)]
def instr_361_defRefs : List (String × String × Nat) :=
  []
def instr_361 : Instr :=
  { code := "ORD-XXVI-1962",
    title := "Iqbal Academy Ordinance, 1962",
    year := 1962,
    sections := instr_361_sections,
    defs := instr_361_defs,
    internalRefs := instr_361_internalRefs,
    externalRefs := instr_361_externalRefs,
    defRefs := instr_361_defRefs }
theorem instr_361_missing_sec : internalMissingSectionFaults instr_361 = [] := by decide +kernel
theorem instr_361_omitted_sec : internalOmittedSectionFaults instr_361 = [] := by decide +kernel
theorem instr_361_missing_sub : internalMissingSubFaults instr_361 = [] := by decide +kernel
theorem instr_361_omitted_sub : internalOmittedSubFaults instr_361 = [] := by decide +kernel
theorem instr_361_external : externalFaults statuteIndex statuteIndexTree instr_361 = [("body:2", "Iqbal Academy Act, 1951")] := by decide +kernel
theorem instr_361_defrefs : defRefFaults instr_361 = [] := by decide +kernel
theorem instr_361_dup_secs : duplicateSectionKeys instr_361 = [] := by decide +kernel
theorem instr_361_dup_subs : duplicateSubPaths instr_361 = [] := by decide +kernel
theorem instr_361_body_gaps : bodySectionGaps instr_361 = [] := by decide +kernel

-- ORD-III-1966: Islamabad (Preservation of Landscape) Ordinance, 1966
def instr_362_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:landscape", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩]
def instr_362_defs : List String :=
  ["landscape"]
def instr_362_internalRefs : List InternalRef :=
  [⟨"body:7", "7", "1", 6, 0, "body"⟩]
def instr_362_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XXIII-1960", 874), ("body:3", "ORD-XXIII-1960", 874), ("body:8", "ACT-V-1898", 164), ("body:11", "ACT-XLV-1860", 399)]
def instr_362_defRefs : List (String × String × Nat) :=
  []
def instr_362 : Instr :=
  { code := "ORD-III-1966",
    title := "Islamabad (Preservation of Landscape) Ordinance, 1966",
    year := 1966,
    sections := instr_362_sections,
    defs := instr_362_defs,
    internalRefs := instr_362_internalRefs,
    externalRefs := instr_362_externalRefs,
    defRefs := instr_362_defRefs }
theorem instr_362_missing_sec : internalMissingSectionFaults instr_362 = [] := by decide +kernel
theorem instr_362_omitted_sec : internalOmittedSectionFaults instr_362 = [] := by decide +kernel
theorem instr_362_missing_sub : internalMissingSubFaults instr_362 = [] := by decide +kernel
theorem instr_362_omitted_sub : internalOmittedSubFaults instr_362 = [] := by decide +kernel
theorem instr_362_external : externalFaults statuteIndex statuteIndexTree instr_362 = [] := by decide +kernel
theorem instr_362_defrefs : defRefFaults instr_362 = [] := by decide +kernel
theorem instr_362_dup_secs : duplicateSectionKeys instr_362 = [] := by decide +kernel
theorem instr_362_dup_subs : duplicateSubPaths instr_362 = [] := by decide +kernel
theorem instr_362_body_gaps : bodySectionGaps instr_362 = [] := by decide +kernel

-- ACT-XXXV-2026: Islamabad Capital Territory (Prohibition of Plastic Book Covers) Act, 2026
def instr_363_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Book", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Plastic cover", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Sale", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Seller", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Territory", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩]
def instr_363_defs : List String :=
  ["Book", "Plastic cover", "Prescribed", "Sale", "Seller", "Territory"]
def instr_363_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "3", "", 2, 8, "body"⟩, ⟨"body:5", "3", "2", 2, 1, "body"⟩]
def instr_363_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-V-1898", 164)]
def instr_363_defRefs : List (String × String × Nat) :=
  []
def instr_363 : Instr :=
  { code := "ACT-XXXV-2026",
    title := "Islamabad Capital Territory (Prohibition of Plastic Book Covers) Act, 2026",
    year := 2026,
    sections := instr_363_sections,
    defs := instr_363_defs,
    internalRefs := instr_363_internalRefs,
    externalRefs := instr_363_externalRefs,
    defRefs := instr_363_defRefs }
theorem instr_363_missing_sec : internalMissingSectionFaults instr_363 = [] := by decide +kernel
theorem instr_363_omitted_sec : internalOmittedSectionFaults instr_363 = [] := by decide +kernel
theorem instr_363_missing_sub : internalMissingSubFaults instr_363 = [] := by decide +kernel
theorem instr_363_omitted_sub : internalOmittedSubFaults instr_363 = [] := by decide +kernel
theorem instr_363_external : externalFaults statuteIndex statuteIndexTree instr_363 = [] := by decide +kernel
theorem instr_363_defrefs : defRefFaults instr_363 = [] := by decide +kernel
theorem instr_363_dup_secs : duplicateSectionKeys instr_363 = [] := by decide +kernel
theorem instr_363_dup_subs : duplicateSubPaths instr_363 = [] := by decide +kernel
theorem instr_363_body_gaps : bodySectionGaps instr_363 = [] := by decide +kernel

-- ORD-CXVIII-2002: Islamabad Capital Territory Agricultural Produce Markets Ordinance, 2002
def instr_364_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:agriculture Produce", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"a/v", .inForce⟩, ⟨"a/vi", .inForce⟩, ⟨"a/vii", .inForce⟩, ⟨"a/viii", .inForce⟩, ⟨"a/ix", .inForce⟩, ⟨"a/x", .inForce⟩, ⟨"a/xi", .inForce⟩, ⟨"dehi", .inForce⟩, ⟨"dehi/xii", .inForce⟩, ⟨"dehi/xiii", .inForce⟩, ⟨"dehi/xiv", .inForce⟩, ⟨"dehi/xv", .inForce⟩, ⟨"dehi/xvi", .inForce⟩, ⟨"dehi/xvii", .inForce⟩, ⟨"dehi/xviii", .inForce⟩, ⟨"dehi/xix", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:dealer", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Director of Agriculture", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Deputy Commissioner", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Extra Assistant Director Agriculture", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:grower", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:market", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:market committee", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Secretary market committee", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:trade allowance", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:warehouseman", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/a/i", .inForce⟩, ⟨"3/a/ii", .inForce⟩, ⟨"3/a/iii", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩, ⟨"3/b/iii", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/c/i", .inForce⟩, ⟨"3/c/ii", .inForce⟩, ⟨"3/c/iii", .inForce⟩, ⟨"3/c/iv", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/y", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_364_sections_1 : List Section :=
  [⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/k/i", .inForce⟩, ⟨"2/k/ii", .inForce⟩, ⟨"2/k/iii", .inForce⟩, ⟨"2/k/iv", .inForce⟩, ⟨"2/k/v", .inForce⟩, ⟨"2/k/vi", .inForce⟩, ⟨"2/k/vii", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/y", .inForce⟩, ⟨"2/z", .inForce⟩, ⟨"2/z/i", .inForce⟩, ⟨"2/z/ii", .inForce⟩, ⟨"2/z/iii", .inForce⟩, ⟨"2/z/iv", .inForce⟩, ⟨"2/z/v", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_364_sections : List Section :=
  instr_364_sections_0 ++ (instr_364_sections_1)
def instr_364_defs : List String :=
  ["agriculture Produce", "dealer", "Director of Agriculture", "Deputy Commissioner", "Extra Assistant Director Agriculture", "grower", "Government", "market", "market committee", "prescribed", "Secretary market committee", "trade allowance", "warehouseman"]
def instr_364_internalRefs : List InternalRef :=
  [⟨"body:2", "7", "", 6, 2, "body"⟩, ⟨"body:4", "3", "", 2, 1, "body"⟩, ⟨"body:4", "3", "", 2, 1, "body"⟩, ⟨"body:4", "3", "", 2, 1, "body"⟩, ⟨"body:4", "7", "", 6, 2, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:6", "4", "", 3, 5, "body"⟩, ⟨"body:6", "6", "4", 5, 12, "body"⟩, ⟨"body:8", "10", "3", 9, 2, "body"⟩, ⟨"body:8", "6", "", 5, 15, "body"⟩, ⟨"body:8", "10", "", 9, 3, "body"⟩, ⟨"body:8", "6", "", 5, 15, "body"⟩, ⟨"body:8", "10", "", 9, 3, "body"⟩, ⟨"body:8", "10", "3", 9, 2, "body"⟩, ⟨"body:11", "14", "", 13, 4, "body"⟩, ⟨"body:14", "14", "2", 13, 1, "body"⟩, ⟨"body:14", "14", "2", 13, 1, "body"⟩, ⟨"body:15", "12", "", 11, 0, "body"⟩, ⟨"body:15", "8", "", 7, 21, "body"⟩, ⟨"body:15", "11", "", 10, 0, "body"⟩, ⟨"body:16", "28", "", 27, 2, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:23", "22", "", 21, 4, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:29", "29", "1", 28, 0, "body"⟩, ⟨"body:30", "7", "", 6, 2, "body"⟩, ⟨"body:30", "4", "1", 3, 0, "body"⟩, ⟨"body:30", "30", "1", 29, 0, "body"⟩, ⟨"body:30", "30", "3", 29, 5, "body"⟩, ⟨"body:30", "30", "2/b", 29, 4, "body"⟩, ⟨"body:30", "30", "3", 29, 5, "body"⟩, ⟨"body:31", "8", "", 7, 21, "body"⟩, ⟨"body:31", "31", "1", 30, 0, "body"⟩, ⟨"body:34", "34", "1", 33, 0, "body"⟩, ⟨"body:37", "4", "", 3, 5, "body"⟩, ⟨"body:37", "19", "3", 18, 0, "body"⟩, ⟨"body:37", "21", "", 20, 4, "body"⟩, ⟨"body:37", "25", "", 24, 0, "body"⟩, ⟨"body:38", "6", "", 5, 15, "body"⟩, ⟨"body:38", "6", "", 5, 15, "body"⟩, ⟨"body:38", "10", "", 9, 3, "body"⟩, ⟨"body:38", "6", "", 5, 15, "body"⟩, ⟨"body:39", "38", "", 37, 41, "body"⟩, ⟨"body:39", "17", "", 16, 2, "body"⟩]
def instr_364_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-II-1912", 28), ("body:6", "ACT-VII-1925", 220), ("body:7", "Agricultural Produce Market Act, 1939", 962), ("body:7", "Islamabad Capital Territory Local Government Ordinance, 1979", 962), ("body:19", "ACT-XLV-1860", 399), ("body:32", "ACT-I-1894", 5)]
def instr_364_defRefs : List (String × String × Nat) :=
  []
def instr_364 : Instr :=
  { code := "ORD-CXVIII-2002",
    title := "Islamabad Capital Territory Agricultural Produce Markets Ordinance, 2002",
    year := 2002,
    sections := instr_364_sections,
    defs := instr_364_defs,
    internalRefs := instr_364_internalRefs,
    externalRefs := instr_364_externalRefs,
    defRefs := instr_364_defRefs }
theorem instr_364_missing_sec : internalMissingSectionFaults instr_364 = [] := by decide +kernel
theorem instr_364_omitted_sec : internalOmittedSectionFaults instr_364 = [] := by decide +kernel
theorem instr_364_missing_sub : internalMissingSubFaults instr_364 = [("body:37", "19", "3")] := by decide +kernel
theorem instr_364_omitted_sub : internalOmittedSubFaults instr_364 = [] := by decide +kernel
theorem instr_364_external : externalFaults statuteIndex statuteIndexTree instr_364 = [("body:7", "Agricultural Produce Market Act, 1939"), ("body:7", "Islamabad Capital Territory Local Government Ordinance, 1979")] := by decide +kernel
theorem instr_364_defrefs : defRefFaults instr_364 = [] := by decide +kernel
theorem instr_364_dup_secs : duplicateSectionKeys instr_364 = [] := by decide +kernel
def instr_364_dup_subs_expected_0 : List (String × String) := [("body:2", "k")]
theorem instr_364_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_364_sections_0, [], [], [], []⟩ = instr_364_dup_subs_expected_0 := by decide +kernel
def instr_364_dup_subs_expected_1 : List (String × String) := []
theorem instr_364_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_364_sections_1, [], [], [], []⟩ = instr_364_dup_subs_expected_1 := by decide +kernel
theorem instr_364_dup_subs : duplicateSubPaths instr_364 = instr_364_dup_subs_expected_0 ++ (instr_364_dup_subs_expected_1) := ((splitDupSub instr_364_sections_0 (instr_364_sections_1)).trans (appEq instr_364_dup_subs_0 instr_364_dup_subs_1))
theorem instr_364_body_gaps : bodySectionGaps instr_364 = [] := by decide +kernel

-- ACT-XXV-2021: Islamabad Capital Territory Charities Registration, regulation and Facilitation Act, 2021
def instr_365_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:appellate authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:charity", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:charter", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:donation", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:financial irregularity", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:fund", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:executive body", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:government funds", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:register", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:registered", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:registration authority", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Schedule", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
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
   ⟨"sch2", "1", .inForce, []⟩,
   ⟨"sch2", "2", .inForce, []⟩,
   ⟨"sch2", "3", .inForce, []⟩,
   ⟨"sch2", "4", .inForce, []⟩,
   ⟨"sch2", "5", .inForce, []⟩]
def instr_365_defs : List String :=
  ["appellate authority", "charity", "charter", "donation", "financial irregularity", "fund", "executive body", "government funds", "register", "registered", "registration authority", "regulations", "rules", "person", "prescribed", "Schedule"]
def instr_365_internalRefs : List InternalRef :=
  [⟨"body:5", "5", "3", 4, 2, "body"⟩, ⟨"body:5", "5", "5", 4, 4, "body"⟩, ⟨"body:5", "5", "6", 4, 5, "body"⟩, ⟨"body:5", "5", "5", 4, 4, "body"⟩, ⟨"body:5", "5", "6", 4, 5, "body"⟩, ⟨"body:5", "5", "7", 4, 9, "body"⟩, ⟨"body:5", "5", "10", 4, 14, "body"⟩, ⟨"body:6", "5", "", 4, 19, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "3/a", 8, 9, "body"⟩, ⟨"body:9", "9", "3/b", 8, 10, "body"⟩, ⟨"body:9", "9", "3/c", 8, 11, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "2", 9, 1, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:13", "10", "", 9, 4, "body"⟩, ⟨"body:13", "11", "", 10, 3, "body"⟩, ⟨"body:15", "6", "", 5, 3, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "5", 16, 5, "body"⟩, ⟨"body:20", "18", "4", 17, 6, "body"⟩]
def instr_365_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-XIX-2017", 374), ("body:20", "ACT-XLV-1860", 399), ("body:20", "ACT-XXVII-1997", 571), ("body:20", "ACT-VII-2010", 231), ("body:20", "ACT-II-1947", 32), ("body:20", "ACT-VII-1947", 222), ("body:20", "ORD-XXXIV-1962", 923), ("body:20", "ORD-XX-1965", 855), ("body:20", "ORD-XVIII-1979", 846), ("body:20", "ACT-XXV-1997", 554), ("body:20", "ACT-XXXIV-1997", 624), ("body:20", "ORD-XVIII-1999", 848), ("body:20", "ORD-XLV-2000", 827), ("body:20", "ORD-XIX-2001", 810), ("body:20", "Prevention and Control of Human Trafficking Ordinance, 2002", 962), ("body:20", "PK-2005-FEDERAL-EXCISE-ACT-2005-SAME-AS-ON-THE-OFFICIAL-WEBSITE-OF-FBR-DATED-30-06-2026", 950), ("body:27", "ORD-XLVI-1961", 830), ("sch2:1", "ACT-XLV-1860", 399), ("sch2:2", "ACT-XXVII-1997", 571), ("sch2:3", "ACT-VII-2010", 231), ("sch2:4", "ACT-II-1947", 32), ("sch2:5", "ACT-VII-1947", 222)]
def instr_365_defRefs : List (String × String × Nat) :=
  []
def instr_365 : Instr :=
  { code := "ACT-XXV-2021",
    title := "Islamabad Capital Territory Charities Registration, regulation and Facilitation Act, 2021",
    year := 2021,
    sections := instr_365_sections,
    defs := instr_365_defs,
    internalRefs := instr_365_internalRefs,
    externalRefs := instr_365_externalRefs,
    defRefs := instr_365_defRefs }
theorem instr_365_missing_sec : internalMissingSectionFaults instr_365 = [] := by decide +kernel
theorem instr_365_omitted_sec : internalOmittedSectionFaults instr_365 = [] := by decide +kernel
theorem instr_365_missing_sub : internalMissingSubFaults instr_365 = [] := by decide +kernel
theorem instr_365_omitted_sub : internalOmittedSubFaults instr_365 = [] := by decide +kernel
theorem instr_365_external : externalFaults statuteIndex statuteIndexTree instr_365 = [("body:20", "Prevention and Control of Human Trafficking Ordinance, 2002")] := by decide +kernel
theorem instr_365_defrefs : defRefFaults instr_365 = [] := by decide +kernel
theorem instr_365_dup_secs : duplicateSectionKeys instr_365 = [] := by decide +kernel
theorem instr_365_dup_subs : duplicateSubPaths instr_365 = [] := by decide +kernel
theorem instr_365_body_gaps : bodySectionGaps instr_365 = [] := by decide +kernel

-- ACT-XI-2025: Islamabad Capital Territory Child Marriage Restraint Act, 2025
def instr_366_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:child", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:child abuse", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:child bride", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:child groom", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:child marriage", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Guardian", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Child Trafficking", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_366_defs : List String :=
  ["child", "child abuse", "child bride", "child groom", "child marriage", "Code", "Court", "Guardian", "Child Trafficking"]
def instr_366_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "2", 2, 1, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "3", 8, 3, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩]
def instr_366_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXI-2018", 505), ("body:2", "ACT-V-1898", 164), ("body:2", "ACT-VIII-1890", 240), ("body:13", "ACT-XIX-1929", 360), ("body:13", "ACT-XIX-1929", 360)]
def instr_366_defRefs : List (String × String × Nat) :=
  []
def instr_366 : Instr :=
  { code := "ACT-XI-2025",
    title := "Islamabad Capital Territory Child Marriage Restraint Act, 2025",
    year := 2025,
    sections := instr_366_sections,
    defs := instr_366_defs,
    internalRefs := instr_366_internalRefs,
    externalRefs := instr_366_externalRefs,
    defRefs := instr_366_defRefs }
theorem instr_366_missing_sec : internalMissingSectionFaults instr_366 = [] := by decide +kernel
theorem instr_366_omitted_sec : internalOmittedSectionFaults instr_366 = [] := by decide +kernel
theorem instr_366_missing_sub : internalMissingSubFaults instr_366 = [] := by decide +kernel
theorem instr_366_omitted_sub : internalOmittedSubFaults instr_366 = [] := by decide +kernel
theorem instr_366_external : externalFaults statuteIndex statuteIndexTree instr_366 = [] := by decide +kernel
theorem instr_366_defrefs : defRefFaults instr_366 = [] := by decide +kernel
theorem instr_366_dup_secs : duplicateSectionKeys instr_366 = [] := by decide +kernel
theorem instr_366_dup_subs : duplicateSubPaths instr_366 = [] := by decide +kernel
theorem instr_366_body_gaps : bodySectionGaps instr_366 = [] := by decide +kernel

-- ACT-XXI-2018: Islamabad Capital Territory Child Protection Act, 2018
def instr_367_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:alternative care", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:caregiver", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:child", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:child abuse", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:child exploitation", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:Child protection Institution", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:Child Protection Officer", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:child care plan", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:comprehensive assessment", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:guardian", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:initial assessment", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:maltreatment", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:mental violence", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:neglect", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:physical violence", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"def:sexual abuse and exploitation", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"def:supervision order", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:unattended child", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩]
def instr_367_defs : List String :=
  ["alternative care", "Board", "caregiver", "child", "child abuse", "child exploitation", "Child protection Institution", "Child Protection Officer", "child care plan", "comprehensive assessment", "Court", "guardian", "initial assessment", "maltreatment", "mental violence", "neglect", "physical violence", "sexual abuse and exploitation", "supervision order", "unattended child"]
def instr_367_internalRefs : List InternalRef :=
  [⟨"body:2", "6", "", 5, 0, "body"⟩, ⟨"body:2", "10", "2", 9, 1, "body"⟩, ⟨"body:2", "14", "", 13, 3, "body"⟩, ⟨"body:2", "13", "", 12, 3, "body"⟩, ⟨"body:7", "9", "", 8, 4, "body"⟩, ⟨"body:7", "7", "1/xi", 6, 10, "body"⟩, ⟨"body:13", "12", "", 11, 2, "body"⟩, ⟨"body:13", "18", "", 17, 8, "body"⟩, ⟨"body:14", "18", "", 17, 8, "body"⟩, ⟨"body:15", "16", "", 15, 0, "body"⟩, ⟨"body:16", "15", "", 14, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:18", "5", "", 4, 2, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:18", "18", "2", 17, 2, "body"⟩, ⟨"body:18", "18", "3", 17, 3, "body"⟩, ⟨"body:18", "18", "4", 17, 6, "body"⟩, ⟨"body:25", "25", "1", 24, 0, "body"⟩, ⟨"body:25", "25", "2", 24, 1, "body"⟩, ⟨"body:25", "25", "3", 24, 2, "body"⟩, ⟨"body:28", "28", "1", 27, 0, "body"⟩]
def instr_367_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXV-1964", 637), ("body:2", "ACT-VIII-1890", 240), ("body:17", "ACT-VIII-1890", 240), ("body:25", "ORD-VIII-2000", 771), ("body:29", "ACT-XLV-1860", 399)]
def instr_367_defRefs : List (String × String × Nat) :=
  []
def instr_367 : Instr :=
  { code := "ACT-XXI-2018",
    title := "Islamabad Capital Territory Child Protection Act, 2018",
    year := 2018,
    sections := instr_367_sections,
    defs := instr_367_defs,
    internalRefs := instr_367_internalRefs,
    externalRefs := instr_367_externalRefs,
    defRefs := instr_367_defRefs }
theorem instr_367_missing_sec : internalMissingSectionFaults instr_367 = [] := by decide +kernel
theorem instr_367_omitted_sec : internalOmittedSectionFaults instr_367 = [] := by decide +kernel
theorem instr_367_missing_sub : internalMissingSubFaults instr_367 = [("body:7", "7", "1/xi")] := by decide +kernel
theorem instr_367_omitted_sub : internalOmittedSubFaults instr_367 = [] := by decide +kernel
theorem instr_367_external : externalFaults statuteIndex statuteIndexTree instr_367 = [] := by decide +kernel
theorem instr_367_defrefs : defRefFaults instr_367 = [] := by decide +kernel
theorem instr_367_dup_secs : duplicateSectionKeys instr_367 = [] := by decide +kernel
theorem instr_367_dup_subs : duplicateSubPaths instr_367 = [("body:2", "1/l")] := by decide +kernel
theorem instr_367_body_gaps : bodySectionGaps instr_367 = [] := by decide +kernel

-- ACT-XXV-2022: Islamabad Capital Territory Domestic Workers Act, 2022
def instr_368_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Act", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Administrator", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Appellate Authority", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:beneficiary", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:dispute", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:domestic work", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:employ", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:employer", .inForce⟩, ⟨"j/i", .inForce⟩, ⟨"j/ii", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:household", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:ICT", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Labour Court", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:Shift", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Wages", .inForce⟩, ⟨"s/i", .inForce⟩, ⟨"s/ii", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/a/i", .inForce⟩, ⟨"3/a/ii", .inForce⟩, ⟨"3/a/iii", .inForce⟩, ⟨"3/a/iv", .inForce⟩, ⟨"3/a/v", .inForce⟩, ⟨"3/a/vi", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩]
def instr_368_defs : List String :=
  ["Act", "Administrator", "Appellate Authority", "beneficiary", "Board", "dispute", "domestic work", "employ", "employer", "Government", "household", "ICT", "Labour Court", "Prescribed", "Shift", "Wages"]
def instr_368_internalRefs : List InternalRef :=
  [⟨"body:2", "26", "", 25, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:7", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "6", "2", 5, 1, "body"⟩, ⟨"body:7", "6", "3", 5, 2, "body"⟩, ⟨"body:7", "6", "2", 5, 1, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:17", "16", "", 15, 14, "body"⟩, ⟨"body:19", "19", "3", 18, 3, "body"⟩, ⟨"body:19", "19", "4", 18, 4, "body"⟩, ⟨"body:19", "19", "4", 18, 4, "body"⟩, ⟨"body:23", "23", "3", 22, 2, "body"⟩, ⟨"body:29", "3", "", 2, 0, "body"⟩, ⟨"body:29", "3", "", 2, 0, "body"⟩, ⟨"body:29", "36", "", 35, 0, "body"⟩]
def instr_368_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XXXIX-1961", 927), ("body:2", "ORD-X-1965", 776), ("body:17", "ORD-XXXIX-1961", 927), ("body:19", "ORD-XXXIX-1961", 927), ("body:21", "ORD-X-1965", 776), ("body:25", "ACT-V-1908", 165), ("body:28", "ORD-XLIX-2001", 824)]
def instr_368_defRefs : List (String × String × Nat) :=
  []
def instr_368 : Instr :=
  { code := "ACT-XXV-2022",
    title := "Islamabad Capital Territory Domestic Workers Act, 2022",
    year := 2022,
    sections := instr_368_sections,
    defs := instr_368_defs,
    internalRefs := instr_368_internalRefs,
    externalRefs := instr_368_externalRefs,
    defRefs := instr_368_defRefs }
theorem instr_368_missing_sec : internalMissingSectionFaults instr_368 = [] := by decide +kernel
theorem instr_368_omitted_sec : internalOmittedSectionFaults instr_368 = [] := by decide +kernel
theorem instr_368_missing_sub : internalMissingSubFaults instr_368 = [] := by decide +kernel
theorem instr_368_omitted_sub : internalOmittedSubFaults instr_368 = [] := by decide +kernel
theorem instr_368_external : externalFaults statuteIndex statuteIndexTree instr_368 = [] := by decide +kernel
theorem instr_368_defrefs : defRefFaults instr_368 = [] := by decide +kernel
theorem instr_368_dup_secs : duplicateSectionKeys instr_368 = [] := by decide +kernel
theorem instr_368_dup_subs : duplicateSubPaths instr_368 = [] := by decide +kernel
theorem instr_368_body_gaps : bodySectionGaps instr_368 = [] := by decide +kernel

-- ACT-L-2021: Islamabad Capital Territory Food Safety Act, 2021
def instr_369_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:Act", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"def:adulterated food", .inForce⟩, ⟨"1/ii/a", .inForce⟩, ⟨"1/ii/b", .inForce⟩, ⟨"1/ii/c", .inForce⟩, ⟨"1/ii/d", .inForce⟩, ⟨"1/ii/e", .inForce⟩, ⟨"1/ii/f", .inForce⟩, ⟨"1/ii/g", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"def:advertisement", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"def:competent authority", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:consumer", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"def:Director Food Authority", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"def:fee", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"def:food", .inForce⟩, ⟨"1/viii/a", .inForce⟩, ⟨"1/viii/b", .inForce⟩, ⟨"1/viii/c", .inForce⟩, ⟨"1/viii/d", .inForce⟩, ⟨"1/viii/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"def:food additive", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"def:Food Authority", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"def:food business", .inForce⟩, ⟨"1/xii", .inForce⟩, ⟨"def:food laboratory", .inForce⟩, ⟨"1/xiii", .inForce⟩, ⟨"def:food safety officer", .inForce⟩, ⟨"1/xiv", .inForce⟩, ⟨"def:godown", .inForce⟩, ⟨"1/xv", .inForce⟩, ⟨"def:Food Tribunal", .inForce⟩, ⟨"1/xvi", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/xvii", .inForce⟩, ⟨"def:injury", .inForce⟩, ⟨"1/xviii", .inForce⟩, ⟨"def:ingredient", .inForce⟩, ⟨"1/xix", .inForce⟩, ⟨"def:label", .inForce⟩, ⟨"1/xx", .inForce⟩, ⟨"def:licence", .inForce⟩, ⟨"1/xxi", .inForce⟩, ⟨"def:misbranded food", .inForce⟩, ⟨"1/xxi/a", .inForce⟩, ⟨"1/xxi/b", .inForce⟩, ⟨"1/xxi/c", .inForce⟩, ⟨"1/xxii", .inForce⟩, ⟨"def:package", .inForce⟩, ⟨"1/xxiii", .inForce⟩, ⟨"def:premises", .inForce⟩, ⟨"1/xxiv", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/xxv", .inForce⟩, ⟨"def:public analyst", .inForce⟩, ⟨"1/xxvi", .inForce⟩, ⟨"def:safe food", .inForce⟩, ⟨"1/xxvii", .inForce⟩, ⟨"1/xxviii", .inForce⟩, ⟨"1/xxix", .inForce⟩, ⟨"def:sub-standard", .inForce⟩, ⟨"1/xxx", .inForce⟩, ⟨"def:transit", .inForce⟩, ⟨"1/xxxi", .inForce⟩, ⟨"def:unsafe food", .inForce⟩, ⟨"1/xxxii", .inForce⟩, ⟨"def:food operator", .inForce⟩, ⟨"1/xxxiii", .inForce⟩, ⟨"def:scientific panel", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, []⟩]
def instr_369_sections_1 : List Section :=
  [⟨"body", "47", .inForce, []⟩]
def instr_369_sections : List Section :=
  instr_369_sections_0 ++ (instr_369_sections_1)
def instr_369_defs : List String :=
  ["Act", "adulterated food", "advertisement", "competent authority", "consumer", "Director Food Authority", "fee", "food", "food additive", "Food Authority", "food business", "food laboratory", "food safety officer", "godown", "Food Tribunal", "Government", "injury", "ingredient", "label", "licence", "misbranded food", "package", "premises", "prescribed", "public analyst", "safe food", "sub-standard", "transit", "unsafe food", "food operator", "scientific panel"]
def instr_369_internalRefs : List InternalRef :=
  [⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "3", 6, 9, "body"⟩, ⟨"body:25", "25", "1", 24, 0, "body"⟩, ⟨"body:42", "42", "1", 41, 0, "body"⟩, ⟨"body:42", "42", "2", 41, 1, "body"⟩]
def instr_369_externalRefs : List (String × String × Nat) :=
  [("body:29", "ACT-V-1898", 164), ("body:29", "ACT-V-1898", 164), ("body:31", "ACT-V-1898", 164), ("body:31", "ACT-V-1898", 164), ("body:33", "ACT-XVII-1967", 452), ("body:34", "ACT-V-1898", 164), ("body:39", "ACT-XLV-1860", 399), ("body:44", "ACT-V-1898", 164), ("body:45", "West Pakistan Pure Food Ordinance 1960", 962)]
def instr_369_defRefs : List (String × String × Nat) :=
  []
def instr_369 : Instr :=
  { code := "ACT-L-2021",
    title := "Islamabad Capital Territory Food Safety Act, 2021",
    year := 2021,
    sections := instr_369_sections,
    defs := instr_369_defs,
    internalRefs := instr_369_internalRefs,
    externalRefs := instr_369_externalRefs,
    defRefs := instr_369_defRefs }
theorem instr_369_missing_sec : internalMissingSectionFaults instr_369 = [] := by decide +kernel
theorem instr_369_omitted_sec : internalOmittedSectionFaults instr_369 = [] := by decide +kernel
theorem instr_369_missing_sub : internalMissingSubFaults instr_369 = [] := by decide +kernel
theorem instr_369_omitted_sub : internalOmittedSubFaults instr_369 = [] := by decide +kernel
theorem instr_369_external : externalFaults statuteIndex statuteIndexTree instr_369 = [("body:45", "West Pakistan Pure Food Ordinance 1960")] := by decide +kernel
theorem instr_369_defrefs : defRefFaults instr_369 = [] := by decide +kernel
theorem instr_369_dup_secs : duplicateSectionKeys instr_369 = [] := by decide +kernel
def instr_369_dup_subs_expected_0 : List (String × String) := []
theorem instr_369_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_369_sections_0, [], [], [], []⟩ = instr_369_dup_subs_expected_0 := by decide +kernel
def instr_369_dup_subs_expected_1 : List (String × String) := []
theorem instr_369_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_369_sections_1, [], [], [], []⟩ = instr_369_dup_subs_expected_1 := by decide +kernel
theorem instr_369_dup_subs : duplicateSubPaths instr_369 = instr_369_dup_subs_expected_0 ++ (instr_369_dup_subs_expected_1) := ((splitDupSub instr_369_sections_0 (instr_369_sections_1)).trans (appEq instr_369_dup_subs_0 instr_369_dup_subs_1))
theorem instr_369_body_gaps : bodySectionGaps instr_369 = [] := by decide +kernel

-- ORD-II-2026: Islamabad Capital Territory Local Government (Amendment) Ordinance, 2026
def instr_370_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"ta", .inForce⟩, ⟨"b", .inForce⟩, ⟨"m", .inForce⟩, ⟨"c", .inForce⟩, ⟨"x", .inForce⟩, ⟨"d", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"www", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"3A", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩]⟩]
def instr_370_defs : List String :=
  []
def instr_370_internalRefs : List InternalRef :=
  []
def instr_370_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-X-2015", 275), ("body:5", "ACT-XXXIII-2017", 620)]
def instr_370_defRefs : List (String × String × Nat) :=
  []
def instr_370 : Instr :=
  { code := "ORD-II-2026",
    title := "Islamabad Capital Territory Local Government (Amendment) Ordinance, 2026",
    year := 2026,
    sections := instr_370_sections,
    defs := instr_370_defs,
    internalRefs := instr_370_internalRefs,
    externalRefs := instr_370_externalRefs,
    defRefs := instr_370_defRefs }
theorem instr_370_missing_sec : internalMissingSectionFaults instr_370 = [] := by decide +kernel
theorem instr_370_omitted_sec : internalOmittedSectionFaults instr_370 = [] := by decide +kernel
theorem instr_370_missing_sub : internalMissingSubFaults instr_370 = [] := by decide +kernel
theorem instr_370_omitted_sub : internalOmittedSubFaults instr_370 = [] := by decide +kernel
theorem instr_370_external : externalFaults statuteIndex statuteIndexTree instr_370 = [] := by decide +kernel
theorem instr_370_defrefs : defRefFaults instr_370 = [] := by decide +kernel
theorem instr_370_dup_secs : duplicateSectionKeys instr_370 = [] := by decide +kernel
theorem instr_370_dup_subs : duplicateSubPaths instr_370 = [] := by decide +kernel
theorem instr_370_body_gaps : bodySectionGaps instr_370 = [] := by decide +kernel

-- ACT-X-2015: Islamabad Capital Territory Local Government Act, 2015
def instr_371_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Administration", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:budget", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:building", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:building line", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:bye-laws", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:cattle", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:Chief Officer", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:conservancy", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:dairy", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:Deputy Mayor", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:District", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:drain", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:dwelling house", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:Election Commission", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:factory", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:food", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"def:infectious disease", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:land", .inForce⟩, ⟨"1/w", .inForce⟩, ⟨"def:Local Fund", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"def:local government", .inForce⟩, ⟨"1/y", .inForce⟩, ⟨"def:market", .inForce⟩, ⟨"1/z", .inForce⟩, ⟨"def:Master Plan", .inForce⟩, ⟨"1/aa", .inForce⟩, ⟨"def:Mayor", .inForce⟩, ⟨"1/bb", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"1/cc", .inForce⟩, ⟨"def:Metropolitan Corporation", .inForce⟩, ⟨"1/dd", .inForce⟩, ⟨"def:misconduct", .inForce⟩, ⟨"1/dd/i", .inForce⟩, ⟨"1/dd/ii", .inForce⟩, ⟨"1/dd/iii", .inForce⟩, ⟨"1/dd/iv", .inForce⟩, ⟨"1/ee", .inForce⟩, ⟨"def:municipal offence", .inForce⟩, ⟨"1/ff", .inForce⟩, ⟨"def:notification", .inForce⟩, ⟨"1/gg", .inForce⟩, ⟨"def:nuisance", .inForce⟩, ⟨"1/hh", .inForce⟩, ⟨"def:occupier", .inForce⟩, ⟨"1/hh/ii", .inForce⟩, ⟨"def:owner", .inForce⟩, ⟨"1/jj", .inForce⟩, ⟨"def:peasant", .inForce⟩, ⟨"1/kk", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/ll", .inForce⟩, ⟨"def:prohibited zone", .inForce⟩, ⟨"1/mm", .inForce⟩, ⟨"def:public road", .inForce⟩, ⟨"1/nn", .inForce⟩, ⟨"def:public place", .inForce⟩, ⟨"1/oo", .inForce⟩, ⟨"def:rate", .inForce⟩, ⟨"1/pp", .inForce⟩, ⟨"def:refuse", .inForce⟩, ⟨"1/qq", .inForce⟩, ⟨"def:rent", .inForce⟩, ⟨"1/rr", .inForce⟩, ⟨"def:revenue estate", .inForce⟩, ⟨"1/ss", .inForce⟩, ⟨"def:road", .inForce⟩, ⟨"1/tt", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/uu", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"1/vv", .inForce⟩, ⟨"def:streets line", .inForce⟩, ⟨"1/ww", .inForce⟩, ⟨"def:tax", .inForce⟩, ⟨"1/xx", .inForce⟩, ⟨"def:technocrat", .inForce⟩, ⟨"1/yy", .inForce⟩, ⟨"def:Union Council", .inForce⟩, ⟨"1/zz", .inForce⟩, ⟨"def:vehicle", .inForce⟩, ⟨"1/aaa", .inForce⟩, ⟨"def:Vice Chairman", .inForce⟩, ⟨"1/bbb", .inForce⟩, ⟨"def:village", .inForce⟩, ⟨"1/ccc", .inForce⟩, ⟨"def:voter", .inForce⟩, ⟨"1/ddd", .inForce⟩, ⟨"def:worker", .inForce⟩, ⟨"1/eee", .inForce⟩, ⟨"def:youth", .inForce⟩, ⟨"1/fff", .inForce⟩, ⟨"def:Zoning Regulation", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_371_sections_1 : List Section :=
  [⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩, ⟨"b/v", .inForce⟩, ⟨"b/vi", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"g/ii", .inForce⟩, ⟨"g/iii", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/f/i", .inForce⟩, ⟨"3/f/ii", .inForce⟩, ⟨"3/f/iii", .inForce⟩, ⟨"3/f/iv", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, []⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"2/c/iii", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, []⟩]
def instr_371_sections_2 : List Section :=
  [⟨"body", "78", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "79", .inForce, []⟩,
   ⟨"body", "80", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "81", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "82", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, []⟩,
   ⟨"body", "85", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "86", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "87", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "88", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "89", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "90", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "92", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "93", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "94", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "95", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩]⟩,
   ⟨"body", "96", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/i/ii", .inForce⟩, ⟨"1/i/iii", .inForce⟩, ⟨"1/i/iv", .inForce⟩, ⟨"1/i/v", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩]⟩,
   ⟨"body", "97", .inForce, []⟩,
   ⟨"body", "98", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "99", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "100", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "101", .inForce, []⟩,
   ⟨"body", "102", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "103", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "104", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "105", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "106", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "107", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "108", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "109", .inForce, []⟩,
   ⟨"body", "110", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "111", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "112", .inForce, []⟩,
   ⟨"body", "113", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "114", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "115", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "116", .inForce, []⟩]
def instr_371_sections_3 : List Section :=
  [⟨"body", "117", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "118", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "119", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "120", .inForce, []⟩,
   ⟨"body", "121", .inForce, []⟩,
   ⟨"body", "122", .inForce, []⟩,
   ⟨"body", "123", .inForce, []⟩,
   ⟨"body", "124", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "125", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "126", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "127", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "128", .inForce, []⟩,
   ⟨"body", "129", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "130", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "131", .inForce, []⟩,
   ⟨"body", "132", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "133", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "134", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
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
   ⟨"sch4", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"sch4", "partI/1", .inForce, []⟩,
   ⟨"sch4", "partI/2", .inForce, []⟩,
   ⟨"sch4", "partI/3", .inForce, []⟩,
   ⟨"sch4", "partI/4", .inForce, []⟩,
   ⟨"sch4", "partI/5", .inForce, []⟩,
   ⟨"sch4", "partI/6", .inForce, []⟩,
   ⟨"sch4", "partI/7", .inForce, []⟩,
   ⟨"sch4", "partII", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩]⟩,
   ⟨"sch4", "partII/1", .inForce, []⟩,
   ⟨"sch4", "partII/2", .inForce, []⟩,
   ⟨"sch4", "partII/3", .inForce, []⟩,
   ⟨"sch4", "partII/4", .inForce, []⟩,
   ⟨"sch4", "partII/5", .inForce, []⟩,
   ⟨"sch4", "partII/6", .inForce, []⟩,
   ⟨"sch4", "partII/7", .inForce, []⟩,
   ⟨"sch4", "partII/8", .inForce, []⟩,
   ⟨"sch4", "partII/9", .inForce, []⟩,
   ⟨"sch4", "partII/10", .inForce, []⟩,
   ⟨"sch4", "partII/11", .inForce, []⟩,
   ⟨"sch4", "partII/12", .inForce, []⟩,
   ⟨"sch4", "partII/13", .inForce, []⟩,
   ⟨"sch4", "partII/14", .inForce, []⟩,
   ⟨"sch4", "partII/15", .inForce, []⟩,
   ⟨"sch4", "partII/16", .inForce, []⟩,
   ⟨"sch4", "partII/17", .inForce, []⟩,
   ⟨"sch4", "partII/18", .inForce, []⟩,
   ⟨"sch5", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch5", "partI/1", .inForce, []⟩,
   ⟨"sch5", "partI/2", .inForce, []⟩,
   ⟨"sch5", "partI/3", .inForce, []⟩,
   ⟨"sch5", "partI/4", .inForce, []⟩,
   ⟨"sch5", "partII", .inForce, [⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩]⟩,
   ⟨"sch5", "partII/5", .inForce, []⟩,
   ⟨"sch5", "partII/6", .inForce, []⟩,
   ⟨"sch5", "partII/7", .inForce, []⟩,
   ⟨"sch5", "partII/8", .inForce, []⟩,
   ⟨"sch5", "partII/9", .inForce, []⟩,
   ⟨"sch5", "partII/10", .inForce, []⟩,
   ⟨"sch5", "partII/11", .inForce, []⟩,
   ⟨"sch5", "partII/12", .inForce, []⟩,
   ⟨"sch5", "partII/13", .inForce, []⟩,
   ⟨"sch5", "partII/14", .inForce, []⟩,
   ⟨"sch5", "partII/15", .inForce, []⟩,
   ⟨"sch5", "partII/16", .inForce, []⟩,
   ⟨"sch5", "partII/17", .inForce, []⟩,
   ⟨"sch5", "partII/18", .inForce, []⟩,
   ⟨"sch5", "partII/19", .inForce, []⟩,
   ⟨"sch5", "partII/20", .inForce, []⟩,
   ⟨"sch5", "partIII", .inForce, [⟨"22", .inForce⟩, ⟨"23", .inForce⟩, ⟨"24", .inForce⟩, ⟨"25", .inForce⟩, ⟨"26", .inForce⟩, ⟨"27", .inForce⟩, ⟨"28", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩, ⟨"21", .inForce⟩, ⟨"29", .inForce⟩, ⟨"30", .inForce⟩, ⟨"31", .inForce⟩, ⟨"32", .inForce⟩, ⟨"33", .inForce⟩, ⟨"34", .inForce⟩, ⟨"35", .inForce⟩, ⟨"36", .inForce⟩, ⟨"37", .inForce⟩, ⟨"38", .inForce⟩, ⟨"39", .inForce⟩, ⟨"40", .inForce⟩, ⟨"41", .inForce⟩, ⟨"42", .inForce⟩, ⟨"43", .inForce⟩, ⟨"44", .inForce⟩, ⟨"45", .inForce⟩]⟩,
   ⟨"sch5", "partIII/22", .inForce, []⟩,
   ⟨"sch5", "partIII/23", .inForce, []⟩,
   ⟨"sch5", "partIII/24", .inForce, []⟩,
   ⟨"sch5", "partIII/25", .inForce, []⟩,
   ⟨"sch5", "partIII/26", .inForce, []⟩,
   ⟨"sch5", "partIII/27", .inForce, []⟩,
   ⟨"sch5", "partIII/28", .inForce, []⟩,
   ⟨"sch5", "partIII/1", .inForce, []⟩,
   ⟨"sch5", "partIII/2", .inForce, []⟩,
   ⟨"sch5", "partIII/3", .inForce, []⟩,
   ⟨"sch5", "partIII/4", .inForce, []⟩,
   ⟨"sch5", "partIII/5", .inForce, []⟩,
   ⟨"sch5", "partIII/6", .inForce, []⟩,
   ⟨"sch5", "partIII/7", .inForce, []⟩]
def instr_371_sections_4 : List Section :=
  [⟨"sch5", "partIII/8", .inForce, []⟩,
   ⟨"sch5", "partIII/9", .inForce, []⟩,
   ⟨"sch5", "partIII/10", .inForce, []⟩,
   ⟨"sch5", "partIII/11", .inForce, []⟩,
   ⟨"sch5", "partIII/12", .inForce, []⟩,
   ⟨"sch5", "partIII/13", .inForce, []⟩,
   ⟨"sch5", "partIII/14", .inForce, []⟩,
   ⟨"sch5", "partIII/15", .inForce, []⟩,
   ⟨"sch5", "partIII/16", .inForce, []⟩,
   ⟨"sch5", "partIII/17", .inForce, []⟩,
   ⟨"sch5", "partIII/18", .inForce, []⟩,
   ⟨"sch5", "partIII/19", .inForce, []⟩,
   ⟨"sch5", "partIII/20", .inForce, []⟩,
   ⟨"sch5", "partIII/21", .inForce, []⟩,
   ⟨"sch5", "partIII/22", .inForce, []⟩,
   ⟨"sch5", "partIII/23", .inForce, []⟩,
   ⟨"sch5", "partIII/24", .inForce, []⟩,
   ⟨"sch5", "partIII/25", .inForce, []⟩,
   ⟨"sch5", "partIII/26", .inForce, []⟩,
   ⟨"sch5", "partIII/27", .inForce, []⟩,
   ⟨"sch5", "partIII/28", .inForce, []⟩,
   ⟨"sch5", "partIII/29", .inForce, []⟩,
   ⟨"sch5", "partIII/30", .inForce, []⟩,
   ⟨"sch5", "partIII/31", .inForce, []⟩,
   ⟨"sch5", "partIII/32", .inForce, []⟩,
   ⟨"sch5", "partIII/33", .inForce, []⟩,
   ⟨"sch5", "partIII/34", .inForce, []⟩,
   ⟨"sch5", "partIII/35", .inForce, []⟩,
   ⟨"sch5", "partIII/36", .inForce, []⟩,
   ⟨"sch5", "partIII/37", .inForce, []⟩,
   ⟨"sch5", "partIII/38", .inForce, []⟩,
   ⟨"sch5", "partIII/39", .inForce, []⟩,
   ⟨"sch5", "partIII/40", .inForce, []⟩,
   ⟨"sch5", "partIII/41", .inForce, []⟩,
   ⟨"sch5", "partIII/42", .inForce, []⟩,
   ⟨"sch5", "partIII/43", .inForce, []⟩,
   ⟨"sch5", "partIII/44", .inForce, []⟩,
   ⟨"sch5", "partIII/45", .inForce, []⟩,
   ⟨"sch8", "1", .inForce, []⟩,
   ⟨"sch8", "2", .inForce, []⟩,
   ⟨"sch8", "3", .inForce, []⟩,
   ⟨"sch8", "4", .inForce, []⟩,
   ⟨"sch8", "5", .inForce, []⟩,
   ⟨"sch8", "6", .inForce, []⟩,
   ⟨"sch8", "7", .inForce, []⟩,
   ⟨"sch8", "8", .inForce, []⟩,
   ⟨"sch8", "9", .inForce, []⟩,
   ⟨"sch8", "10", .inForce, []⟩,
   ⟨"sch8", "11", .inForce, []⟩,
   ⟨"sch8", "12", .inForce, []⟩,
   ⟨"sch8", "13", .inForce, []⟩,
   ⟨"sch8", "14", .inForce, []⟩,
   ⟨"sch8", "15", .inForce, []⟩,
   ⟨"sch8", "16", .inForce, []⟩,
   ⟨"sch8", "1", .inForce, []⟩,
   ⟨"sch8", "2", .inForce, []⟩,
   ⟨"sch8", "3", .inForce, []⟩,
   ⟨"sch8", "4", .inForce, []⟩,
   ⟨"sch8", "5", .inForce, []⟩,
   ⟨"sch8", "6", .inForce, []⟩,
   ⟨"sch8", "7", .inForce, []⟩,
   ⟨"sch8", "8", .inForce, []⟩,
   ⟨"sch8", "9", .inForce, []⟩,
   ⟨"sch8", "10", .inForce, []⟩,
   ⟨"sch8", "11", .inForce, []⟩,
   ⟨"sch8", "12", .inForce, []⟩,
   ⟨"sch8", "13", .inForce, []⟩,
   ⟨"sch8", "14", .inForce, []⟩,
   ⟨"sch8", "15", .inForce, []⟩,
   ⟨"sch8", "16", .inForce, []⟩,
   ⟨"sch8", "17", .inForce, []⟩,
   ⟨"sch8", "18", .inForce, []⟩,
   ⟨"sch8", "19", .inForce, []⟩,
   ⟨"sch8", "20", .inForce, []⟩,
   ⟨"sch8", "21", .inForce, []⟩,
   ⟨"sch8", "22", .inForce, []⟩,
   ⟨"sch8", "23", .inForce, []⟩,
   ⟨"sch8", "24", .inForce, []⟩,
   ⟨"sch8", "25", .inForce, []⟩,
   ⟨"sch8", "26", .inForce, []⟩,
   ⟨"sch8", "27", .inForce, []⟩,
   ⟨"sch8", "28", .inForce, []⟩,
   ⟨"sch8", "29", .inForce, []⟩,
   ⟨"sch9", "1", .inForce, []⟩,
   ⟨"sch9", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch9", "3", .inForce, []⟩,
   ⟨"sch9", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch9", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch9", "6", .inForce, []⟩,
   ⟨"sch9", "7", .inForce, []⟩,
   ⟨"sch9", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch9", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/c/i", .inForce⟩, ⟨"3/c/ii", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch9", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch9", "11", .inForce, []⟩,
   ⟨"sch9", "12", .inForce, []⟩,
   ⟨"sch9", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch9", "14", .inForce, []⟩,
   ⟨"sch9", "15", .inForce, []⟩,
   ⟨"sch9", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch9", "17", .inForce, []⟩,
   ⟨"sch9", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch9", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch9", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"sch9", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"sch9", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"sch9", "23", .inForce, []⟩,
   ⟨"sch9", "24", .inForce, []⟩,
   ⟨"sch9", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch9", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch9", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch9", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch9", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch9", "30", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch9", "31", .inForce, []⟩,
   ⟨"sch9", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch9", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch9", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch9", "35", .inForce, []⟩,
   ⟨"sch9", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch9", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch9", "38", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"sch9", "39", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"sch9", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch9", "41", .inForce, []⟩]
def instr_371_sections_5 : List Section :=
  [⟨"sch9", "42", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"sch9", "43", .inForce, []⟩,
   ⟨"sch9", "44", .inForce, []⟩,
   ⟨"sch9", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch9", "46", .inForce, []⟩,
   ⟨"sch9", "47", .inForce, []⟩,
   ⟨"sch9", "48", .inForce, []⟩,
   ⟨"sch9", "49", .inForce, []⟩,
   ⟨"sch9", "50", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch9", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch9", "52", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/a/iv", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch9", "53", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch9", "54", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch9", "55", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch9", "56", .inForce, []⟩,
   ⟨"sch9", "57", .inForce, []⟩,
   ⟨"sch9", "58", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch9", "59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch9", "60", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch9", "61", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch9", "62", .inForce, []⟩,
   ⟨"sch9", "63", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"sch9", "64", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch9", "65", .inForce, []⟩,
   ⟨"sch9", "66", .inForce, []⟩,
   ⟨"sch9", "67", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch9", "68", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch9", "69", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch9", "70", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"sch9", "71", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch9", "72", .inForce, []⟩]
def instr_371_sections : List Section :=
  instr_371_sections_0 ++ (instr_371_sections_1 ++ (instr_371_sections_2 ++ (instr_371_sections_3 ++ (instr_371_sections_4 ++ (instr_371_sections_5)))))
def instr_371_defs : List String :=
  ["Administration", "Authority", "budget", "building", "building line", "bye-laws", "cattle", "Chairman", "Chief Officer", "Code", "conservancy", "dairy", "Deputy Mayor", "District", "drain", "dwelling house", "Election Commission", "factory", "food", "Government", "infectious disease", "land", "Local Fund", "local government", "market", "Master Plan", "Mayor", "member", "Metropolitan Corporation", "misconduct", "municipal offence", "notification", "nuisance", "occupier", "owner", "peasant", "prescribed", "prohibited zone", "public road", "public place", "rate", "refuse", "rent", "revenue estate", "road", "rules", "Schedule", "streets line", "tax", "technocrat", "Union Council", "vehicle", "Vice Chairman", "village", "voter", "worker", "youth", "Zoning Regulation"]
def instr_371_internalRefs : List InternalRef :=
  [⟨"body:2", "11", "", 10, 6, "body"⟩, ⟨"body:2", "63", "", 62, 7, "body"⟩, ⟨"body:2", "12", "", 11, 10, "body"⟩, ⟨"body:2", "78", "", 77, 18, "body"⟩, ⟨"body:2", "12", "", 11, 10, "body"⟩, ⟨"body:2", "9", "", 8, 5, "body"⟩, ⟨"body:2", "7", "", 6, 7, "body"⟩, ⟨"body:2", "11", "", 10, 6, "body"⟩, ⟨"body:2", "2", "1/tt", 1, 95, "body"⟩, ⟨"body:6", "5", "", 4, 4, "body"⟩, ⟨"body:6", "7", "", 6, 7, "body"⟩, ⟨"body:8", "6", "", 5, 3, "body"⟩, ⟨"body:9", "9", "2", 8, 3, "body"⟩, ⟨"body:10", "11", "", 10, 6, "body"⟩, ⟨"body:10", "12", "", 11, 10, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:15", "11", "", 10, 6, "body"⟩, ⟨"body:15", "11", "", 10, 6, "body"⟩, ⟨"body:15", "15", "2", 14, 1, "body"⟩, ⟨"body:16", "12", "1", 11, 0, "body"⟩, ⟨"body:20", "20", "2", 19, 1, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:21", "21", "2", 20, 1, "body"⟩, ⟨"body:26", "25", "", 24, 5, "body"⟩, ⟨"body:26", "26", "1", 25, 0, "body"⟩, ⟨"body:31", "31", "2", 30, 1, "body"⟩, ⟨"body:32", "26", "", 25, 4, "body"⟩, ⟨"body:32", "25", "", 24, 5, "body"⟩, ⟨"body:32", "32", "1", 31, 0, "body"⟩, ⟨"body:32", "32", "2", 31, 1, "body"⟩, ⟨"body:33", "33", "1", 32, 0, "body"⟩, ⟨"body:45", "45", "1", 44, 0, "body"⟩, ⟨"body:49", "49", "a", 48, 0, "body"⟩, ⟨"body:59", "46", "", 45, 0, "body"⟩, ⟨"body:60", "56", "", 55, 7, "body"⟩, ⟨"body:60", "57", "", 56, 0, "body"⟩, ⟨"body:61", "46", "", 45, 0, "body"⟩, ⟨"body:62", "59", "", 58, 0, "body"⟩, ⟨"body:64", "64", "1", 63, 0, "body"⟩, ⟨"body:65", "65", "1", 64, 0, "body"⟩, ⟨"body:78", "78", "1", 77, 0, "body"⟩, ⟨"body:78", "78", "1", 77, 0, "body"⟩, ⟨"body:83", "83", "6", 82, 5, "body"⟩, ⟨"body:83", "83", "6", 82, 5, "body"⟩, ⟨"body:83", "83", "8", 82, 7, "body"⟩, ⟨"body:85", "85", "2", 84, 1, "body"⟩, ⟨"body:85", "85", "2", 84, 1, "body"⟩, ⟨"body:86", "85", "2", 84, 1, "body"⟩, ⟨"body:86", "95", "", 94, 19, "body"⟩, ⟨"body:88", "88", "1", 87, 0, "body"⟩, ⟨"body:90", "90", "3", 89, 2, "body"⟩, ⟨"body:93", "93", "1", 92, 0, "body"⟩, ⟨"body:95", "95", "6", 94, 11, "body"⟩, ⟨"body:95", "95", "1", 94, 0, "body"⟩, ⟨"body:96", "96", "1", 95, 0, "body"⟩, ⟨"body:96", "96", "1", 95, 0, "body"⟩, ⟨"body:99", "29", "", 28, 4, "body"⟩, ⟨"body:99", "99", "1", 98, 0, "body"⟩, ⟨"body:100", "3", "", 2, 4, "body"⟩, ⟨"body:102", "102", "1", 101, 0, "body"⟩, ⟨"body:105", "105", "2/c", 104, 4, "body"⟩, ⟨"body:105", "105", "2/a", 104, 2, "body"⟩, ⟨"body:105", "105", "2/b", 104, 3, "body"⟩, ⟨"body:105", "105", "2/c", 104, 4, "body"⟩, ⟨"body:107", "107", "1", 106, 0, "body"⟩, ⟨"body:108", "103", "2/c", 102, 5, "body"⟩, ⟨"body:111", "106", "", 105, 2, "body"⟩, ⟨"body:115", "115", "1", 114, 0, "body"⟩, ⟨"body:117", "117", "1", 116, 0, "body"⟩, ⟨"sch5:partIII/28", "105", "", 104, 11, "body"⟩]
def instr_371_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XXIII-1960", 874), ("body:2", "Municipal Administration Ordinance, 1960", 962), ("body:2", "ACT-V-1898", 164), ("body:2", "ORD-VI-1963", 754), ("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2", "ACT-XXV-1934", 550), ("body:2", "ACT-XVII-1967", 452), ("body:2", "ORD-XXIII-1960", 874), ("body:2", "ACT-X-2012", 273), ("body:2", "Islamabad Capital Territory Zoning Regulations 1992", 962), ("body:6", "ACT-XXXIV-1974", 623), ("body:17", "ACT-XXXIII-2017", 620), ("body:25", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:26", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:39", "ACT-V-1908", 165), ("body:71", "ORD-XXIII-1960", 874), ("body:73", "ORD-XXIII-1960", 874), ("body:73", "Islamabad Capital Territory Zoning Regulations 1992", 962), ("body:100", "Capital Territory Local Government Ordinance, 1979", 962), ("body:122", "ACT-XLV-1860", 399), ("body:127", "Capital Territory Local Government Ordinance, 1979", 962), ("body:127", "ORD-XXIII-1960", 874), ("body:127", "Municipal Administration Ordinance, 1960", 962), ("body:127", "Federal Capital Local Government Ordinance, 1979", 962), ("body:127", "ORD-XXIII-1960", 874), ("body:127", "Municipal Administration Ordinance, 1960", 962), ("body:127", "Capital Territory Local Government Ordinance, 1979", 962), ("body:127", "ORD-XXIII-1960", 874), ("body:127", "Municipal Administration Ordinance, 1960", 962), ("body:129", "Federal Capital Local Government Ordinance, 1979", 962), ("body:129", "Federal Capital Local Government Ordinance, 1979", 962), ("body:129", "ORD-XXIII-1960", 874), ("body:132", "Capital Territory Local Government Ordinance, 1979", 962), ("body:132", "Islamabad Capital Territory Local Government Ordinance, 2002", 962), ("body:132", "Islamabad Capital Territory Local Government Elections Ordinance, 2002", 962), ("body:132", "ORD-XXIII-1960", 874), ("body:132", "Capital Territory Local Government Ordinance, 1979", 962), ("body:132", "ORD-XXIII-1960", 874)]
def instr_371_defRefs : List (String × String × Nat) :=
  []
def instr_371 : Instr :=
  { code := "ACT-X-2015",
    title := "Islamabad Capital Territory Local Government Act, 2015",
    year := 2015,
    sections := instr_371_sections,
    defs := instr_371_defs,
    internalRefs := instr_371_internalRefs,
    externalRefs := instr_371_externalRefs,
    defRefs := instr_371_defRefs }
theorem instr_371_missing_sec : internalMissingSectionFaults instr_371 = [] := by decide +kernel
theorem instr_371_omitted_sec : internalOmittedSectionFaults instr_371 = [] := by decide +kernel
theorem instr_371_missing_sub : internalMissingSubFaults instr_371 = [("body:108", "103", "2/c")] := by decide +kernel
theorem instr_371_omitted_sub : internalOmittedSubFaults instr_371 = [] := by decide +kernel
theorem instr_371_external : externalFaults statuteIndex statuteIndexTree instr_371 = [("body:2", "Municipal Administration Ordinance, 1960"), ("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:2", "Islamabad Capital Territory Zoning Regulations 1992"), ("body:25", "the Constitution of the Islamic Republic of Pakistan"), ("body:26", "the Constitution of the Islamic Republic of Pakistan"), ("body:73", "Islamabad Capital Territory Zoning Regulations 1992"), ("body:100", "Capital Territory Local Government Ordinance, 1979"), ("body:127", "Capital Territory Local Government Ordinance, 1979"), ("body:127", "Municipal Administration Ordinance, 1960"), ("body:127", "Federal Capital Local Government Ordinance, 1979"), ("body:127", "Municipal Administration Ordinance, 1960"), ("body:127", "Capital Territory Local Government Ordinance, 1979"), ("body:127", "Municipal Administration Ordinance, 1960"), ("body:129", "Federal Capital Local Government Ordinance, 1979"), ("body:129", "Federal Capital Local Government Ordinance, 1979"), ("body:132", "Capital Territory Local Government Ordinance, 1979"), ("body:132", "Islamabad Capital Territory Local Government Ordinance, 2002"), ("body:132", "Islamabad Capital Territory Local Government Elections Ordinance, 2002"), ("body:132", "Capital Territory Local Government Ordinance, 1979")] := by decide +kernel
theorem instr_371_defrefs : defRefFaults instr_371 = [] := by decide +kernel
theorem instr_371_dup_secs : duplicateSectionKeys instr_371 = ["sch5:partIII/22", "sch5:partIII/23", "sch5:partIII/24", "sch5:partIII/25", "sch5:partIII/26", "sch5:partIII/27", "sch5:partIII/28", "sch8:1", "sch8:2", "sch8:3", "sch8:4", "sch8:5", "sch8:6", "sch8:7", "sch8:8", "sch8:9", "sch8:10", "sch8:11", "sch8:12", "sch8:13", "sch8:14", "sch8:15", "sch8:16"] := by decide +kernel
def instr_371_dup_subs_expected_0 : List (String × String) := []
theorem instr_371_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_371_sections_0, [], [], [], []⟩ = instr_371_dup_subs_expected_0 := by decide +kernel
def instr_371_dup_subs_expected_1 : List (String × String) := []
theorem instr_371_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_371_sections_1, [], [], [], []⟩ = instr_371_dup_subs_expected_1 := by decide +kernel
def instr_371_dup_subs_expected_2 : List (String × String) := []
theorem instr_371_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_371_sections_2, [], [], [], []⟩ = instr_371_dup_subs_expected_2 := by decide +kernel
def instr_371_dup_subs_expected_3 : List (String × String) := []
theorem instr_371_dup_subs_3 : duplicateSubPaths ⟨"", "", 0, instr_371_sections_3, [], [], [], []⟩ = instr_371_dup_subs_expected_3 := by decide +kernel
def instr_371_dup_subs_expected_4 : List (String × String) := []
theorem instr_371_dup_subs_4 : duplicateSubPaths ⟨"", "", 0, instr_371_sections_4, [], [], [], []⟩ = instr_371_dup_subs_expected_4 := by decide +kernel
def instr_371_dup_subs_expected_5 : List (String × String) := []
theorem instr_371_dup_subs_5 : duplicateSubPaths ⟨"", "", 0, instr_371_sections_5, [], [], [], []⟩ = instr_371_dup_subs_expected_5 := by decide +kernel
theorem instr_371_dup_subs : duplicateSubPaths instr_371 = instr_371_dup_subs_expected_0 ++ (instr_371_dup_subs_expected_1 ++ (instr_371_dup_subs_expected_2 ++ (instr_371_dup_subs_expected_3 ++ (instr_371_dup_subs_expected_4 ++ (instr_371_dup_subs_expected_5))))) := ((splitDupSub instr_371_sections_0 (instr_371_sections_1 ++ (instr_371_sections_2 ++ (instr_371_sections_3 ++ (instr_371_sections_4 ++ (instr_371_sections_5)))))).trans (appEq instr_371_dup_subs_0 ((splitDupSub instr_371_sections_1 (instr_371_sections_2 ++ (instr_371_sections_3 ++ (instr_371_sections_4 ++ (instr_371_sections_5))))).trans (appEq instr_371_dup_subs_1 ((splitDupSub instr_371_sections_2 (instr_371_sections_3 ++ (instr_371_sections_4 ++ (instr_371_sections_5)))).trans (appEq instr_371_dup_subs_2 ((splitDupSub instr_371_sections_3 (instr_371_sections_4 ++ (instr_371_sections_5))).trans (appEq instr_371_dup_subs_3 ((splitDupSub instr_371_sections_4 (instr_371_sections_5)).trans (appEq instr_371_dup_subs_4 instr_371_dup_subs_5))))))))))
theorem instr_371_body_gaps : bodySectionGaps instr_371 = [] := by decide +kernel

end PkLaw.Gen
