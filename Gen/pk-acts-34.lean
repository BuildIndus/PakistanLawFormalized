-- shard-weight: 71805 heavy=false
-- Generated shard pk-acts-34 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ORD-XXXVII-2002, ORD-XIX-1983, ACT-IV-1882, ORD-X-2025, ACT-XIII-2018, ACT-VI-2010, ACT-XXX-1976, ACT-VI-1878, ACT-II-1964, ACT-II-1882, ACT-II-1965, ACT-VII-1956, ACT-XX-1948, ACT-XIV-1948, ACT-XXXV-2021, ACT-X-1918, ACT-XIII-1880, ACT-LXXIV-1950, ACT-LXIII-1975, ACT-XIII-2026, ORD-LII-2002, ACT-XXX-2018-2, ORD-XLVI-1961, ACT-XXIII-1943, ORD-VII-1941, ORD-XXXII-1971, ACT-XXIII-1863, ACT-V-1967, ORD-VII-1959, ACT-XVIII-1958, ORD-XXVIII-1959, ACT-XVII-1958, PK-1965-WEST-PAKISTAN-AND-CONTROL-OF-LOUDSPEAKERS-SOUND-AMPLIFIERS-1965, ACT-III-1963, ORD-XX-1961, ORD-II-1962, ORD-VI-1960, ORD-XXXV-1959, ACT-XLV-1958, ACT-XXXVI-1958, ACT-XXXIV-1958, ORD-XXX-1961, ACT-XX-1958, ORD-XLII-1959, ORD-XXII-1962-2, ORD-XI-1960, ORD-XIV-1960, ACT-XXV-1958, ORD-XI-1959, ORD-V-1960, ACT-IV-1958, ORD-IV-1963, ACT-XXXIX-2018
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

-- ORD-XXXVII-2002: Transfer of Offenders Ordinance, 2002
def instr_874_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:agreement", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Competent Authority", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Inspector-General of Prisons", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:offender", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:specified country", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩]
def instr_874_defs : List String :=
  ["agreement", "Competent Authority", "Inspector-General of Prisons", "offender", "prescribed", "rules", "specified country"]
def instr_874_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:7", "7", "3", 6, 2, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:8", "7", "", 6, 5, "body"⟩, ⟨"body:8", "6", "d", 5, 3, "body"⟩, ⟨"body:9", "4", "", 3, 4, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "2", 8, 1, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:11", "9", "", 8, 4, "body"⟩, ⟨"body:11", "10", "", 9, 2, "body"⟩, ⟨"body:11", "9", "", 8, 4, "body"⟩, ⟨"body:11", "10", "", 9, 2, "body"⟩, ⟨"body:12", "9", "", 8, 4, "body"⟩]
def instr_874_externalRefs : List (String × String × Nat) :=
  [("body:12", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_874_defRefs : List (String × String × Nat) :=
  []
def instr_874 : Instr :=
  { code := "ORD-XXXVII-2002",
    title := "Transfer of Offenders Ordinance, 2002",
    year := 2002,
    sections := instr_874_sections,
    defs := instr_874_defs,
    internalRefs := instr_874_internalRefs,
    externalRefs := instr_874_externalRefs,
    defRefs := instr_874_defRefs }
theorem instr_874_missing_sec : internalMissingSectionFaults instr_874 = [] := by decide +kernel
theorem instr_874_omitted_sec : internalOmittedSectionFaults instr_874 = [] := by decide +kernel
theorem instr_874_missing_sub : internalMissingSubFaults instr_874 = [] := by decide +kernel
theorem instr_874_omitted_sub : internalOmittedSubFaults instr_874 = [] := by decide +kernel
theorem instr_874_external : externalFaults statuteIndex statuteIndexTree instr_874 = [("body:12", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_874_defrefs : defRefFaults instr_874 = [] := by decide +kernel
theorem instr_874_dup_secs : duplicateSectionKeys instr_874 = [] := by decide +kernel
theorem instr_874_dup_subs : duplicateSubPaths instr_874 = [] := by decide +kernel
theorem instr_874_body_gaps : bodySectionGaps instr_874 = [] := by decide +kernel

-- ORD-XIX-1983: Transfer of Population Welfare Programme (Field Activities) Ordinance, 1983
def instr_875_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:employee", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:field activities", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"c/iv", .inForce⟩, ⟨"c/v", .inForce⟩, ⟨"c/vi", .inForce⟩, ⟨"c/vii", .inForce⟩, ⟨"c/viii", .inForce⟩, ⟨"c/ix", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Population Welfare Programme", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_875_defs : List String :=
  ["employee", "field activities", "Population Welfare Programme"]
def instr_875_internalRefs : List InternalRef :=
  [⟨"body:5", "6", "1", 5, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩]
def instr_875_externalRefs : List (String × String × Nat) :=
  [("body:3", "ORD-XIV-1981", 803), ("body:3", "ORD-XIV-1981", 803)]
def instr_875_defRefs : List (String × String × Nat) :=
  []
def instr_875 : Instr :=
  { code := "ORD-XIX-1983",
    title := "Transfer of Population Welfare Programme (Field Activities) Ordinance, 1983",
    year := 1983,
    sections := instr_875_sections,
    defs := instr_875_defs,
    internalRefs := instr_875_internalRefs,
    externalRefs := instr_875_externalRefs,
    defRefs := instr_875_defRefs }
theorem instr_875_missing_sec : internalMissingSectionFaults instr_875 = [] := by decide +kernel
theorem instr_875_omitted_sec : internalOmittedSectionFaults instr_875 = [] := by decide +kernel
theorem instr_875_missing_sub : internalMissingSubFaults instr_875 = [] := by decide +kernel
theorem instr_875_omitted_sub : internalOmittedSubFaults instr_875 = [] := by decide +kernel
theorem instr_875_external : externalFaults statuteIndex statuteIndexTree instr_875 = [] := by decide +kernel
theorem instr_875_defrefs : defRefFaults instr_875 = [] := by decide +kernel
theorem instr_875_dup_secs : duplicateSectionKeys instr_875 = [] := by decide +kernel
theorem instr_875_dup_subs : duplicateSubPaths instr_875 = [] := by decide +kernel
theorem instr_875_body_gaps : bodySectionGaps instr_875 = [] := by decide +kernel

-- ACT-IV-1882: Transfer of Property Act, 1882
def instr_876_sections_0 : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"def:instrument", .inForce⟩, ⟨"def:registered", .inForce⟩, ⟨"def:attached to the earth", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Actionable claim", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"dd", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "53A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, [⟨"a", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "59A", .inForce, []⟩,
   ⟨"body", "60", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "60A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "60B", .inForce, []⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "63A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "65A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "67A", .inForce, []⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "69A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/i", .inForce⟩, ⟨"8/ii", .inForce⟩, ⟨"8/iii", .inForce⟩, ⟨"8/iv", .inForce⟩, ⟨"8/v", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, []⟩,
   ⟨"body", "72", .inForce, [⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "74", .omitted, []⟩,
   ⟨"body", "75", .omitted, []⟩]
def instr_876_sections_1 : List Section :=
  [⟨"body", "76", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, []⟩,
   ⟨"body", "78", .inForce, []⟩,
   ⟨"body", "79", .inForce, []⟩,
   ⟨"body", "80", .inForce, []⟩,
   ⟨"body", "81", .inForce, []⟩,
   ⟨"body", "82", .inForce, []⟩,
   ⟨"body", "83", .inForce, []⟩,
   ⟨"body", "84", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "85", .inForce, []⟩,
   ⟨"body", "86", .omitted, []⟩,
   ⟨"body", "87", .omitted, []⟩,
   ⟨"body", "88", .omitted, []⟩,
   ⟨"body", "89", .omitted, []⟩,
   ⟨"body", "90", .omitted, []⟩,
   ⟨"body", "91", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "92", .inForce, []⟩,
   ⟨"body", "93", .inForce, []⟩,
   ⟨"body", "94", .inForce, []⟩,
   ⟨"body", "95", .inForce, []⟩,
   ⟨"body", "96", .inForce, []⟩,
   ⟨"body", "97", .inForce, []⟩,
   ⟨"body", "98", .inForce, []⟩,
   ⟨"body", "99", .inForce, []⟩,
   ⟨"body", "100", .inForce, []⟩,
   ⟨"body", "101", .inForce, []⟩,
   ⟨"body", "102", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "103", .inForce, []⟩,
   ⟨"body", "104", .inForce, []⟩,
   ⟨"body", "105", .inForce, []⟩,
   ⟨"body", "106", .inForce, []⟩,
   ⟨"body", "107", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "108", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩]⟩,
   ⟨"body", "109", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "110", .inForce, []⟩,
   ⟨"body", "111", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "112", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "113", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "114", .inForce, []⟩,
   ⟨"body", "114A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "115", .inForce, []⟩,
   ⟨"body", "116", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "117", .inForce, []⟩,
   ⟨"body", "118", .inForce, []⟩,
   ⟨"body", "119", .inForce, []⟩,
   ⟨"body", "120", .inForce, []⟩,
   ⟨"body", "121", .inForce, []⟩,
   ⟨"body", "122", .inForce, []⟩,
   ⟨"body", "123", .inForce, []⟩,
   ⟨"body", "124", .inForce, []⟩,
   ⟨"body", "125", .inForce, []⟩,
   ⟨"body", "126", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "127", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "128", .inForce, []⟩,
   ⟨"body", "129", .inForce, []⟩,
   ⟨"body", "130", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩]⟩,
   ⟨"body", "131", .inForce, []⟩,
   ⟨"body", "132", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "133", .inForce, []⟩,
   ⟨"body", "134", .inForce, []⟩,
   ⟨"body", "135", .inForce, []⟩,
   ⟨"body", "135A", .omitted, []⟩,
   ⟨"body", "136", .inForce, []⟩,
   ⟨"body", "137", .inForce, [⟨"expl", .inForce⟩]⟩]
def instr_876_sections : List Section :=
  instr_876_sections_0 ++ (instr_876_sections_1)
def instr_876_defs : List String :=
  ["instrument", "registered", "attached to the earth", "Actionable claim"]
def instr_876_internalRefs : List InternalRef :=
  [⟨"body:1", "54", "", 54, 0, "body"⟩, ⟨"body:1", "54", "", 54, 0, "body"⟩, ⟨"body:15", "13", "", 12, 0, "body"⟩, ⟨"body:15", "14", "", 13, 0, "body"⟩, ⟨"body:16", "13", "", 12, 0, "body"⟩, ⟨"body:16", "14", "", 13, 0, "body"⟩, ⟨"body:18", "14", "", 13, 0, "body"⟩, ⟨"body:18", "16", "", 15, 0, "body"⟩, ⟨"body:18", "17", "", 16, 7, "body"⟩, ⟨"body:28", "10", "", 9, 1, "body"⟩, ⟨"body:28", "12", "", 11, 0, "body"⟩, ⟨"body:28", "21", "", 20, 0, "body"⟩, ⟨"body:28", "22", "", 21, 0, "body"⟩, ⟨"body:28", "23", "", 22, 0, "body"⟩, ⟨"body:28", "24", "", 23, 0, "body"⟩, ⟨"body:28", "25", "", 24, 4, "body"⟩, ⟨"body:28", "27", "", 26, 2, "body"⟩, ⟨"body:31", "12", "", 11, 0, "body"⟩, ⟨"body:63A", "63A", "2", 67, 1, "body"⟩, ⟨"body:65A", "65A", "2", 70, 1, "body"⟩, ⟨"body:65A", "65A", "1", 70, 0, "body"⟩, ⟨"body:65A", "65A", "2", 70, 1, "body"⟩, ⟨"body:67A", "67", "", 72, 4, "body"⟩, ⟨"body:68", "66", "", 71, 1, "body"⟩, ⟨"body:68", "68", "1/a", 74, 1, "body"⟩, ⟨"body:68", "68", "1/a", 74, 1, "body"⟩, ⟨"body:68", "68", "1/b", 74, 2, "body"⟩, ⟨"body:69", "69", "1", 75, 0, "body"⟩, ⟨"body:69", "69", "1/b", 75, 2, "body"⟩, ⟨"body:69A", "69", "", 75, 9, "body"⟩, ⟨"body:69A", "69A", "2", 76, 1, "body"⟩, ⟨"body:69A", "69A", "1", 76, 0, "body"⟩, ⟨"body:69A", "69A", "3", 76, 2, "body"⟩, ⟨"body:69A", "69A", "4", 76, 3, "body"⟩, ⟨"body:69A", "69A", "5", 76, 4, "body"⟩, ⟨"body:69A", "69A", "6", 76, 5, "body"⟩, ⟨"body:69A", "69A", "7", 76, 6, "body"⟩, ⟨"body:69A", "69A", "8", 76, 7, "body"⟩, ⟨"body:72", "72", "b", 79, 0, "body"⟩, ⟨"body:72", "72", "c", 79, 1, "body"⟩, ⟨"body:76", "76", "c", 83, 2, "body"⟩, ⟨"body:76", "76", "c", 83, 2, "body"⟩, ⟨"body:76", "76", "d", 83, 3, "body"⟩, ⟨"body:77", "76", "b", 83, 1, "body"⟩, ⟨"body:77", "76", "d", 83, 3, "body"⟩, ⟨"body:77", "76", "g", 83, 6, "body"⟩, ⟨"body:77", "76", "h", 83, 7, "body"⟩, ⟨"body:82", "81", "", 88, 0, "body"⟩, ⟨"body:84", "83", "", 90, 0, "body"⟩, ⟨"body:84", "83", "", 90, 0, "body"⟩, ⟨"body:84", "83", "", 90, 0, "body"⟩, ⟨"body:92", "91", "", 98, 3, "body"⟩, ⟨"body:93", "79", "", 86, 0, "body"⟩, ⟨"body:95", "92", "", 99, 0, "body"⟩, ⟨"body:102", "83", "", 90, 0, "body"⟩, ⟨"body:111", "111", "f", 118, 5, "body"⟩, ⟨"body:112", "111", "g", 118, 6, "body"⟩, ⟨"body:113", "111", "h", 118, 7, "body"⟩, ⟨"body:115", "114", "", 121, 0, "body"⟩, ⟨"body:116", "106", "", 113, 0, "body"⟩, ⟨"body:128", "127", "", 135, 2, "body"⟩, ⟨"body:130", "131", "", 139, 0, "body"⟩, ⟨"body:130", "130", "1", 138, 0, "body"⟩, ⟨"body:130", "132", "", 140, 2, "body"⟩]
def instr_876_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XVI-1908", 433), ("body:3", "ACT-XVI-1908", 433), ("body:4", "ACT-IX-1872", 102), ("body:58", "Banking Tribunals Ordinance, 1984", 962), ("body:69", "Banking Tribunals Ordinance, 1984", 962), ("body:73", "ACT-I-1894", 5), ("body:103", "ACT-V-1908", 165), ("body:130", "Insurance Act, 1938", 962)]
def instr_876_defRefs : List (String × String × Nat) :=
  []
def instr_876 : Instr :=
  { code := "ACT-IV-1882",
    title := "Transfer of Property Act, 1882",
    year := 1882,
    sections := instr_876_sections,
    defs := instr_876_defs,
    internalRefs := instr_876_internalRefs,
    externalRefs := instr_876_externalRefs,
    defRefs := instr_876_defRefs }
theorem instr_876_missing_sec : internalMissingSectionFaults instr_876 = [] := by decide +kernel
theorem instr_876_omitted_sec : internalOmittedSectionFaults instr_876 = [] := by decide +kernel
theorem instr_876_missing_sub : internalMissingSubFaults instr_876 = [] := by decide +kernel
theorem instr_876_omitted_sub : internalOmittedSubFaults instr_876 = [] := by decide +kernel
theorem instr_876_external : externalFaults statuteIndex statuteIndexTree instr_876 = [("body:58", "Banking Tribunals Ordinance, 1984"), ("body:69", "Banking Tribunals Ordinance, 1984"), ("body:130", "Insurance Act, 1938")] := by decide +kernel
theorem instr_876_defrefs : defRefFaults instr_876 = [] := by decide +kernel
theorem instr_876_dup_secs : duplicateSectionKeys instr_876 = [] := by decide +kernel
def instr_876_dup_subs_expected_0 : List (String × String) := [("body:69", "1/a"), ("body:69", "1/b")]
theorem instr_876_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_876_sections_0, [], [], [], []⟩ = instr_876_dup_subs_expected_0 := by decide +kernel
def instr_876_dup_subs_expected_1 : List (String × String) := []
theorem instr_876_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_876_sections_1, [], [], [], []⟩ = instr_876_dup_subs_expected_1 := by decide +kernel
theorem instr_876_dup_subs : duplicateSubPaths instr_876 = instr_876_dup_subs_expected_0 ++ (instr_876_dup_subs_expected_1) := ((splitDupSub instr_876_sections_0 (instr_876_sections_1)).trans (appEq instr_876_dup_subs_0 instr_876_dup_subs_1))
theorem instr_876_body_gaps : bodySectionGaps instr_876 = [] := by decide +kernel

-- ORD-X-2025: Transfer of Railways (Amendment) Ordinance, 2025
def instr_877_sections : List Section :=
  []
def instr_877_defs : List String :=
  []
def instr_877_internalRefs : List InternalRef :=
  []
def instr_877_externalRefs : List (String × String × Nat) :=
  []
def instr_877_defRefs : List (String × String × Nat) :=
  []
def instr_877 : Instr :=
  { code := "ORD-X-2025",
    title := "Transfer of Railways (Amendment) Ordinance, 2025",
    year := 2025,
    sections := instr_877_sections,
    defs := instr_877_defs,
    internalRefs := instr_877_internalRefs,
    externalRefs := instr_877_externalRefs,
    defRefs := instr_877_defRefs }
theorem instr_877_missing_sec : internalMissingSectionFaults instr_877 = [] := by decide +kernel
theorem instr_877_omitted_sec : internalOmittedSectionFaults instr_877 = [] := by decide +kernel
theorem instr_877_missing_sub : internalMissingSubFaults instr_877 = [] := by decide +kernel
theorem instr_877_omitted_sub : internalOmittedSubFaults instr_877 = [] := by decide +kernel
theorem instr_877_external : externalFaults statuteIndex statuteIndexTree instr_877 = [] := by decide +kernel
theorem instr_877_defrefs : defRefFaults instr_877 = [] := by decide +kernel
theorem instr_877_dup_secs : duplicateSectionKeys instr_877 = [] := by decide +kernel
theorem instr_877_dup_subs : duplicateSubPaths instr_877 = [] := by decide +kernel
theorem instr_877_body_gaps : bodySectionGaps instr_877 = [] := by decide +kernel

-- ACT-XIII-2018: Transgender Persons (Protection and Rights) Act, 2018 (Act No_ XIII of 2018)
def instr_878_sections : List Section :=
  [⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Act", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:CNIC", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:complainant", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:CRC", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:gender identity", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:harassment", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:NADRA", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:notification", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:PMDC", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/n/i", .inForce⟩, ⟨"1/n/ii", .inForce⟩, ⟨"1/n/iii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iii/a", .inForce⟩, ⟨"3/iii/b", .inForce⟩, ⟨"3/iii/c", .inForce⟩, ⟨"3/iii/d", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_878_defs : List String :=
  ["Act", "CNIC", "complainant", "CRC", "gender identity", "Government", "harassment", "NADRA", "notification", "PMDC", "prescribed", "rules"]
def instr_878_internalRefs : List InternalRef :=
  []
def instr_878_externalRefs : List (String × String × Nat) :=
  [("body:2", "Transgender Persons (Protection of Rights) Act, 2018", 962), ("body:2", "PMDC Ordinance, 1962", 962), ("body:2", "ACT-V-1898", 164), ("body:2", "ACT-XLV-1860", 399), ("body:3", "NADRA Ordinance, 2000", 962), ("body:3", "NADRA Ordinance, 2000", 962), ("body:8", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:9", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:13", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:14", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:16", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:18", "Constitution or The Pakistan Penal Code 1860", 962), ("body:18", "ACT-V-1898", 164), ("body:18", "ACT-V-1908", 165)]
def instr_878_defRefs : List (String × String × Nat) :=
  []
def instr_878 : Instr :=
  { code := "ACT-XIII-2018",
    title := "Transgender Persons (Protection and Rights) Act, 2018 (Act No_ XIII of 2018)",
    year := 2018,
    sections := instr_878_sections,
    defs := instr_878_defs,
    internalRefs := instr_878_internalRefs,
    externalRefs := instr_878_externalRefs,
    defRefs := instr_878_defRefs }
theorem instr_878_missing_sec : internalMissingSectionFaults instr_878 = [] := by decide +kernel
theorem instr_878_omitted_sec : internalOmittedSectionFaults instr_878 = [] := by decide +kernel
theorem instr_878_missing_sub : internalMissingSubFaults instr_878 = [] := by decide +kernel
theorem instr_878_omitted_sub : internalOmittedSubFaults instr_878 = [] := by decide +kernel
theorem instr_878_external : externalFaults statuteIndex statuteIndexTree instr_878 = [("body:2", "Transgender Persons (Protection of Rights) Act, 2018"), ("body:2", "PMDC Ordinance, 1962"), ("body:3", "NADRA Ordinance, 2000"), ("body:3", "NADRA Ordinance, 2000"), ("body:8", "the Constitution of the Islamic Republic of Pakistan"), ("body:9", "the Constitution of the Islamic Republic of Pakistan"), ("body:13", "the Constitution of the Islamic Republic of Pakistan"), ("body:14", "the Constitution of the Islamic Republic of Pakistan"), ("body:16", "the Constitution of the Islamic Republic of Pakistan"), ("body:18", "Constitution or The Pakistan Penal Code 1860")] := by decide +kernel
theorem instr_878_defrefs : defRefFaults instr_878 = [] := by decide +kernel
theorem instr_878_dup_secs : duplicateSectionKeys instr_878 = [] := by decide +kernel
theorem instr_878_dup_subs : duplicateSubPaths instr_878 = [] := by decide +kernel
theorem instr_878_body_gaps : bodySectionGaps instr_878 = [] := by decide +kernel

-- ACT-VI-2010: Transplantation of Human Organs and Tissue Act, 2010
def instr_879_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:brain dead", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:death", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:donor", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Evaluation Committee", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:human organ", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Monitoring Authority", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:payment", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"g/ii", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:recognized institution", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:recognized transplant surgeon or physician", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:transplantation", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩]
def instr_879_defs : List String :=
  ["brain dead", "death", "donor", "Evaluation Committee", "human organ", "Monitoring Authority", "payment", "prescribed", "recognized institution", "recognized transplant surgeon or physician", "transplantation"]
def instr_879_internalRefs : List InternalRef :=
  [⟨"body:2", "5", "", 4, 6, "body"⟩, ⟨"body:2", "8", "", 7, 20, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "3", 5, 4, "body"⟩, ⟨"body:7", "3", "1", 2, 0, "body"⟩, ⟨"body:7", "3", "", 2, 4, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:11", "11", "d", 10, 3, "body"⟩, ⟨"body:11", "11", "d", 10, 3, "body"⟩]
def instr_879_externalRefs : List (String × String × Nat) :=
  [("body:14", "ACT-V-1898", 164), ("body:14", "ACT-V-1898", 164), ("body:14", "ACT-V-1898", 164), ("body:15", "ACT-XLV-1860", 399)]
def instr_879_defRefs : List (String × String × Nat) :=
  []
def instr_879 : Instr :=
  { code := "ACT-VI-2010",
    title := "Transplantation of Human Organs and Tissue Act, 2010",
    year := 2010,
    sections := instr_879_sections,
    defs := instr_879_defs,
    internalRefs := instr_879_internalRefs,
    externalRefs := instr_879_externalRefs,
    defRefs := instr_879_defRefs }
theorem instr_879_missing_sec : internalMissingSectionFaults instr_879 = [] := by decide +kernel
theorem instr_879_omitted_sec : internalOmittedSectionFaults instr_879 = [] := by decide +kernel
theorem instr_879_missing_sub : internalMissingSubFaults instr_879 = [] := by decide +kernel
theorem instr_879_omitted_sub : internalOmittedSubFaults instr_879 = [] := by decide +kernel
theorem instr_879_external : externalFaults statuteIndex statuteIndexTree instr_879 = [] := by decide +kernel
theorem instr_879_defrefs : defRefFaults instr_879 = [] := by decide +kernel
theorem instr_879_dup_secs : duplicateSectionKeys instr_879 = [] := by decide +kernel
theorem instr_879_dup_subs : duplicateSubPaths instr_879 = [("body:4", "1"), ("body:4", "2"), ("body:4", "3"), ("body:11", "a"), ("body:11", "b"), ("body:11", "c")] := by decide +kernel
theorem instr_879_body_gaps : bodySectionGaps instr_879 = [] := by decide +kernel

-- ACT-XXX-1976: Travel Agencies Act, 1976
def instr_880_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:licence", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:licenced guide", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:travel agency", .inForce⟩, ⟨"f/i", .inForce⟩, ⟨"f/ii", .inForce⟩, ⟨"f/iii", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:tourist", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩]
def instr_880_defs : List String :=
  ["Committee", "licence", "licenced guide", "prescribed", "rules", "travel agency", "tourist"]
def instr_880_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 8, "body"⟩, ⟨"body:4", "10", "", 9, 0, "body"⟩, ⟨"body:4", "11", "", 10, 4, "body"⟩, ⟨"body:4", "4", "3", 3, 2, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:6", "5", "", 4, 3, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "3", 6, 2, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:9", "4", "", 3, 10, "body"⟩, ⟨"body:11", "7", "1", 6, 0, "body"⟩, ⟨"body:11", "7", "4", 6, 3, "body"⟩, ⟨"body:11", "4", "3", 3, 2, "body"⟩]
def instr_880_externalRefs : List (String × String × Nat) :=
  []
def instr_880_defRefs : List (String × String × Nat) :=
  []
def instr_880 : Instr :=
  { code := "ACT-XXX-1976",
    title := "Travel Agencies Act, 1976",
    year := 1976,
    sections := instr_880_sections,
    defs := instr_880_defs,
    internalRefs := instr_880_internalRefs,
    externalRefs := instr_880_externalRefs,
    defRefs := instr_880_defRefs }
theorem instr_880_missing_sec : internalMissingSectionFaults instr_880 = [] := by decide +kernel
theorem instr_880_omitted_sec : internalOmittedSectionFaults instr_880 = [] := by decide +kernel
theorem instr_880_missing_sub : internalMissingSubFaults instr_880 = [] := by decide +kernel
theorem instr_880_omitted_sub : internalOmittedSubFaults instr_880 = [] := by decide +kernel
theorem instr_880_external : externalFaults statuteIndex statuteIndexTree instr_880 = [] := by decide +kernel
theorem instr_880_defrefs : defRefFaults instr_880 = [] := by decide +kernel
theorem instr_880_dup_secs : duplicateSectionKeys instr_880 = [] := by decide +kernel
theorem instr_880_dup_subs : duplicateSubPaths instr_880 = [] := by decide +kernel
theorem instr_880_body_gaps : bodySectionGaps instr_880 = [] := by decide +kernel

-- ACT-VI-1878: Treasure-trove Act, 1878
def instr_881_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, [⟨"def:treasure", .inForce⟩, ⟨"def:Col1ector", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩]
def instr_881_defs : List String :=
  ["treasure", "Col1ector"]
def instr_881_internalRefs : List InternalRef :=
  [⟨"body:5", "4", "", 3, 3, "body"⟩, ⟨"body:6", "5", "", 4, 2, "body"⟩, ⟨"body:7", "5", "", 4, 2, "body"⟩, ⟨"body:8", "7", "", 6, 2, "body"⟩, ⟨"body:9", "8", "", 7, 0, "body"⟩, ⟨"body:10", "9", "", 8, 0, "body"⟩, ⟨"body:11", "5", "", 4, 2, "body"⟩, ⟨"body:12", "9", "", 8, 0, "body"⟩, ⟨"body:12", "9", "", 8, 0, "body"⟩, ⟨"body:15", "12", "", 11, 3, "body"⟩, ⟨"body:16", "9", "", 8, 0, "body"⟩, ⟨"body:20", "4", "", 3, 3, "body"⟩]
def instr_881_externalRefs : List (String × String × Nat) :=
  [("body:18", "ACT-V-1908", 165), ("body:21", "ACT-XLV-1860", 399)]
def instr_881_defRefs : List (String × String × Nat) :=
  []
def instr_881 : Instr :=
  { code := "ACT-VI-1878",
    title := "Treasure-trove Act, 1878",
    year := 1878,
    sections := instr_881_sections,
    defs := instr_881_defs,
    internalRefs := instr_881_internalRefs,
    externalRefs := instr_881_externalRefs,
    defRefs := instr_881_defRefs }
theorem instr_881_missing_sec : internalMissingSectionFaults instr_881 = [] := by decide +kernel
theorem instr_881_omitted_sec : internalOmittedSectionFaults instr_881 = [] := by decide +kernel
theorem instr_881_missing_sub : internalMissingSubFaults instr_881 = [] := by decide +kernel
theorem instr_881_omitted_sub : internalOmittedSubFaults instr_881 = [] := by decide +kernel
theorem instr_881_external : externalFaults statuteIndex statuteIndexTree instr_881 = [] := by decide +kernel
theorem instr_881_defrefs : defRefFaults instr_881 = [] := by decide +kernel
theorem instr_881_dup_secs : duplicateSectionKeys instr_881 = [] := by decide +kernel
theorem instr_881_dup_subs : duplicateSubPaths instr_881 = [] := by decide +kernel
theorem instr_881_body_gaps : bodySectionGaps instr_881 = [] := by decide +kernel

-- ACT-II-1964: Tribal Areas (Restoration of Judisdiction) Act, 1964
def instr_882_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_882_defs : List String :=
  []
def instr_882_internalRefs : List InternalRef :=
  []
def instr_882_externalRefs : List (String × String × Nat) :=
  [("body:2", "Constitution (First Amendment) Act, 1963", 962), ("body:3", "the Constitution", 962)]
def instr_882_defRefs : List (String × String × Nat) :=
  []
def instr_882 : Instr :=
  { code := "ACT-II-1964",
    title := "Tribal Areas (Restoration of Judisdiction) Act, 1964",
    year := 1964,
    sections := instr_882_sections,
    defs := instr_882_defs,
    internalRefs := instr_882_internalRefs,
    externalRefs := instr_882_externalRefs,
    defRefs := instr_882_defRefs }
theorem instr_882_missing_sec : internalMissingSectionFaults instr_882 = [] := by decide +kernel
theorem instr_882_omitted_sec : internalOmittedSectionFaults instr_882 = [] := by decide +kernel
theorem instr_882_missing_sub : internalMissingSubFaults instr_882 = [] := by decide +kernel
theorem instr_882_omitted_sub : internalOmittedSubFaults instr_882 = [] := by decide +kernel
theorem instr_882_external : externalFaults statuteIndex statuteIndexTree instr_882 = [("body:2", "Constitution (First Amendment) Act, 1963"), ("body:3", "the Constitution")] := by decide +kernel
theorem instr_882_defrefs : defRefFaults instr_882 = [] := by decide +kernel
theorem instr_882_dup_secs : duplicateSectionKeys instr_882 = [] := by decide +kernel
theorem instr_882_dup_subs : duplicateSubPaths instr_882 = [] := by decide +kernel
theorem instr_882_body_gaps : bodySectionGaps instr_882 = [] := by decide +kernel

-- ACT-II-1882: Trust Act, 1882
def instr_883_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .omitted, []⟩,
   ⟨"body", "3", .inForce, [⟨"def:registered", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"bb", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "20A", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"b", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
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
   ⟨"body", "38", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, []⟩,
   ⟨"body", "66", .inForce, []⟩,
   ⟨"body", "67", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, []⟩,
   ⟨"body", "73", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, [⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, []⟩,
   ⟨"body", "76", .inForce, []⟩,
   ⟨"body", "77", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "79", .inForce, []⟩,
   ⟨"body", "80", .inForce, []⟩,
   ⟨"body", "81", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "82", .inForce, []⟩,
   ⟨"body", "83", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, []⟩,
   ⟨"body", "85", .inForce, []⟩,
   ⟨"body", "86", .inForce, []⟩,
   ⟨"body", "87", .inForce, []⟩,
   ⟨"body", "88", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "89", .inForce, []⟩,
   ⟨"body", "90", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, []⟩,
   ⟨"body", "92", .inForce, []⟩,
   ⟨"body", "93", .inForce, []⟩,
   ⟨"body", "94", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "95", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "96", .inForce, []⟩]
def instr_883_defs : List String :=
  ["registered"]
def instr_883_internalRefs : List InternalRef :=
  [⟨"body:6", "5", "", 4, 0, "body"⟩, ⟨"body:16", "20", "", 19, 10, "body"⟩, ⟨"body:20", "20", "d", 19, 5, "body"⟩, ⟨"body:20", "20", "e", 19, 6, "body"⟩, ⟨"body:20", "20", "f", 19, 7, "body"⟩, ⟨"body:20A", "20", "", 19, 10, "body"⟩, ⟨"body:20A", "20", "c", 19, 4, "body"⟩, ⟨"body:20A", "20", "d", 19, 5, "body"⟩, ⟨"body:21", "20", "", 19, 10, "body"⟩, ⟨"body:23", "20", "", 19, 10, "body"⟩, ⟨"body:23", "20", "a", 19, 0, "body"⟩, ⟨"body:23", "20", "b", 19, 2, "body"⟩, ⟨"body:23", "20", "c", 19, 4, "body"⟩, ⟨"body:23", "20", "d", 19, 5, "body"⟩, ⟨"body:23", "20", "a", 19, 0, "body"⟩, ⟨"body:23", "20", "b", 19, 2, "body"⟩, ⟨"body:23", "20", "c", 19, 4, "body"⟩, ⟨"body:23", "20", "d", 19, 5, "body"⟩, ⟨"body:26", "13", "", 12, 0, "body"⟩, ⟨"body:26", "15", "", 14, 8, "body"⟩, ⟨"body:30", "23", "", 23, 15, "body"⟩, ⟨"body:30", "26", "", 26, 4, "body"⟩, ⟨"body:36", "17", "", 16, 0, "body"⟩, ⟨"body:40", "20", "", 19, 10, "body"⟩, ⟨"body:41", "20", "", 19, 10, "body"⟩, ⟨"body:64", "63", "", 63, 2, "body"⟩, ⟨"body:64", "63", "", 63, 2, "body"⟩, ⟨"body:72", "11", "", 10, 6, "body"⟩, ⟨"body:74", "73", "", 73, 2, "body"⟩, ⟨"body:75", "73", "", 73, 2, "body"⟩, ⟨"body:75", "74", "", 74, 2, "body"⟩]
def instr_883_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-IX-1872", 102), ("body:3", "ACT-IX-1872", 102), ("body:13", "Indian Registration Act, 1877", 962), ("body:20", "Part XIII of the Government of India Act, 1935", 962), ("body:21", "ACT-XIX-1883", 357), ("body:64", "ACT-IX-1872", 102), ("body:82", "ACT-V-1908", 165)]
def instr_883_defRefs : List (String × String × Nat) :=
  []
def instr_883 : Instr :=
  { code := "ACT-II-1882",
    title := "Trust Act, 1882",
    year := 1882,
    sections := instr_883_sections,
    defs := instr_883_defs,
    internalRefs := instr_883_internalRefs,
    externalRefs := instr_883_externalRefs,
    defRefs := instr_883_defRefs }
theorem instr_883_missing_sec : internalMissingSectionFaults instr_883 = [] := by decide +kernel
theorem instr_883_omitted_sec : internalOmittedSectionFaults instr_883 = [] := by decide +kernel
theorem instr_883_missing_sub : internalMissingSubFaults instr_883 = [] := by decide +kernel
theorem instr_883_omitted_sub : internalOmittedSubFaults instr_883 = [] := by decide +kernel
theorem instr_883_external : externalFaults statuteIndex statuteIndexTree instr_883 = [("body:13", "Indian Registration Act, 1877"), ("body:20", "Part XIII of the Government of India Act, 1935")] := by decide +kernel
theorem instr_883_defrefs : defRefFaults instr_883 = [] := by decide +kernel
theorem instr_883_dup_secs : duplicateSectionKeys instr_883 = [] := by decide +kernel
theorem instr_883_dup_subs : duplicateSubPaths instr_883 = [("body:11", "a"), ("body:11", "b"), ("body:23", "b"), ("body:23", "a"), ("body:23", "b"), ("body:23", "c"), ("body:23", "d"), ("body:23", "e"), ("body:23", "f")] := by decide +kernel
theorem instr_883_body_gaps : bodySectionGaps instr_883 = [] := by decide +kernel

-- ACT-II-1965: Unani, Ayurvedic and Homoeopathic Practitioners Act, 1965
def instr_884_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:approved", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"bb", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Homoeopathy", .inForce⟩, ⟨"def:Homeopath", .inForce⟩, ⟨"cc", .inForce⟩, ⟨"def:list", .inForce⟩, ⟨"ccc", .inForce⟩, ⟨"def:meeting", .inForce⟩, ⟨"cccc", .inForce⟩, ⟨"def:misconduct", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:President", .inForce⟩, ⟨"ee", .inForce⟩, ⟨"def:qualified", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:recognized", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:register", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:registered practitioner", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Tabib", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Unani and Ayurvedic systems of medicine", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Vaid", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Vice-President", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"cc", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .omitted⟩, ⟨"2", .omitted⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .omitted, []⟩,
   ⟨"body", "26", .omitted, []⟩,
   ⟨"body", "27", .omitted, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "34", .omitted, []⟩,
   ⟨"body", "35", .omitted, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "37A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩]
def instr_884_defs : List String :=
  ["approved", "Committee", "Council", "Homoeopathy", "Homeopath", "list", "meeting", "misconduct", "prescribed", "President", "qualified", "recognized", "register", "registered practitioner", "Registrar", "Tabib", "Unani and Ayurvedic systems of medicine", "Vaid", "Vice-President"]
def instr_884_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 2, "body"⟩, ⟨"body:2", "27", "", 26, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "2/b", 3, 8, "body"⟩, ⟨"body:4", "4", "2/c", 3, 9, "body"⟩, ⟨"body:4", "4", "2/a", 3, 7, "body"⟩, ⟨"body:12", "13", "", 12, 6, "body"⟩, ⟨"body:13", "22", "3", 21, 2, "body"⟩, ⟨"body:33", "25", "", 24, 0, "body"⟩, ⟨"body:33", "33", "1/b", 32, 2, "body"⟩, ⟨"body:33", "33", "1/c", 32, 3, "body"⟩, ⟨"body:33", "33", "2", 32, 4, "body"⟩, ⟨"body:36", "33", "2", 32, 4, "body"⟩, ⟨"body:37A", "17", "", 16, 9, "body"⟩, ⟨"body:37A", "37A", "1", 37, 0, "body"⟩, ⟨"body:41", "36", "", 35, 0, "body"⟩, ⟨"body:42", "42", "1", 42, 0, "body"⟩, ⟨"body:42", "42", "1", 42, 0, "body"⟩]
def instr_884_externalRefs : List (String × String × Nat) :=
  [("body:2", "Ayurvedic and Homoeopathic Practitioners (Amendment) Ordinance, 1978", 962), ("body:16", "ACT-XLV-1860", 399), ("body:24", "Medical and Dental Council Ordinance, 1962", 962)]
def instr_884_defRefs : List (String × String × Nat) :=
  []
def instr_884 : Instr :=
  { code := "ACT-II-1965",
    title := "Unani, Ayurvedic and Homoeopathic Practitioners Act, 1965",
    year := 1965,
    sections := instr_884_sections,
    defs := instr_884_defs,
    internalRefs := instr_884_internalRefs,
    externalRefs := instr_884_externalRefs,
    defRefs := instr_884_defRefs }
theorem instr_884_missing_sec : internalMissingSectionFaults instr_884 = [] := by decide +kernel
theorem instr_884_omitted_sec : internalOmittedSectionFaults instr_884 = [("body:2", "27"), ("body:33", "25")] := by decide +kernel
theorem instr_884_missing_sub : internalMissingSubFaults instr_884 = [] := by decide +kernel
theorem instr_884_omitted_sub : internalOmittedSubFaults instr_884 = [] := by decide +kernel
theorem instr_884_external : externalFaults statuteIndex statuteIndexTree instr_884 = [("body:2", "Ayurvedic and Homoeopathic Practitioners (Amendment) Ordinance, 1978"), ("body:24", "Medical and Dental Council Ordinance, 1962")] := by decide +kernel
theorem instr_884_defrefs : defRefFaults instr_884 = [] := by decide +kernel
theorem instr_884_dup_secs : duplicateSectionKeys instr_884 = [] := by decide +kernel
theorem instr_884_dup_subs : duplicateSubPaths instr_884 = [] := by decide +kernel
theorem instr_884_body_gaps : bodySectionGaps instr_884 = [] := by decide +kernel

-- ACT-VII-1956: United Nations (Declaration of Death of Missing Persons) Act, 1956
def instr_885_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, [⟨"prov", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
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
   ⟨"sch1", "1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩]
def instr_885_defs : List String :=
  []
def instr_885_internalRefs : List InternalRef :=
  []
def instr_885_externalRefs : List (String × String × Nat) :=
  [("body:5", "(Repeal.) Omitted by the Federal Laws (Revision and Declaration) Ordinance, 1981", 962)]
def instr_885_defRefs : List (String × String × Nat) :=
  []
def instr_885 : Instr :=
  { code := "ACT-VII-1956",
    title := "United Nations (Declaration of Death of Missing Persons) Act, 1956",
    year := 1956,
    sections := instr_885_sections,
    defs := instr_885_defs,
    internalRefs := instr_885_internalRefs,
    externalRefs := instr_885_externalRefs,
    defRefs := instr_885_defRefs }
theorem instr_885_missing_sec : internalMissingSectionFaults instr_885 = [] := by decide +kernel
theorem instr_885_omitted_sec : internalOmittedSectionFaults instr_885 = [] := by decide +kernel
theorem instr_885_missing_sub : internalMissingSubFaults instr_885 = [] := by decide +kernel
theorem instr_885_omitted_sub : internalOmittedSubFaults instr_885 = [] := by decide +kernel
theorem instr_885_external : externalFaults statuteIndex statuteIndexTree instr_885 = [("body:5", "(Repeal.) Omitted by the Federal Laws (Revision and Declaration) Ordinance, 1981")] := by decide +kernel
theorem instr_885_defrefs : defRefFaults instr_885 = [] := by decide +kernel
theorem instr_885_dup_secs : duplicateSectionKeys instr_885 = ["sch1:1", "sch1:2", "sch1:3", "sch1:1", "sch1:2", "sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:1", "sch1:2", "sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:1", "sch1:2", "sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:1", "sch1:2"] := by decide +kernel
theorem instr_885_dup_subs : duplicateSubPaths instr_885 = [] := by decide +kernel
theorem instr_885_body_gaps : bodySectionGaps instr_885 = [] := by decide +kernel

-- ACT-XX-1948: United Nations (Privileges and Immunities) Act, 1948
def instr_886_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩]
def instr_886_defs : List String :=
  []
def instr_886_internalRefs : List InternalRef :=
  []
def instr_886_externalRefs : List (String × String × Nat) :=
  []
def instr_886_defRefs : List (String × String × Nat) :=
  []
def instr_886 : Instr :=
  { code := "ACT-XX-1948",
    title := "United Nations (Privileges and Immunities) Act, 1948",
    year := 1948,
    sections := instr_886_sections,
    defs := instr_886_defs,
    internalRefs := instr_886_internalRefs,
    externalRefs := instr_886_externalRefs,
    defRefs := instr_886_defRefs }
theorem instr_886_missing_sec : internalMissingSectionFaults instr_886 = [] := by decide +kernel
theorem instr_886_omitted_sec : internalOmittedSectionFaults instr_886 = [] := by decide +kernel
theorem instr_886_missing_sub : internalMissingSubFaults instr_886 = [] := by decide +kernel
theorem instr_886_omitted_sub : internalOmittedSubFaults instr_886 = [] := by decide +kernel
theorem instr_886_external : externalFaults statuteIndex statuteIndexTree instr_886 = [] := by decide +kernel
theorem instr_886_defrefs : defRefFaults instr_886 = [] := by decide +kernel
theorem instr_886_dup_secs : duplicateSectionKeys instr_886 = [] := by decide +kernel
theorem instr_886_dup_subs : duplicateSubPaths instr_886 = [] := by decide +kernel
theorem instr_886_body_gaps : bodySectionGaps instr_886 = [] := by decide +kernel

-- ACT-XIV-1948: United Nations (Security Council) Act, 1948
def instr_887_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩]
def instr_887_defs : List String :=
  []
def instr_887_internalRefs : List InternalRef :=
  []
def instr_887_externalRefs : List (String × String × Nat) :=
  []
def instr_887_defRefs : List (String × String × Nat) :=
  []
def instr_887 : Instr :=
  { code := "ACT-XIV-1948",
    title := "United Nations (Security Council) Act, 1948",
    year := 1948,
    sections := instr_887_sections,
    defs := instr_887_defs,
    internalRefs := instr_887_internalRefs,
    externalRefs := instr_887_externalRefs,
    defRefs := instr_887_defRefs }
theorem instr_887_missing_sec : internalMissingSectionFaults instr_887 = [] := by decide +kernel
theorem instr_887_omitted_sec : internalOmittedSectionFaults instr_887 = [] := by decide +kernel
theorem instr_887_missing_sub : internalMissingSubFaults instr_887 = [] := by decide +kernel
theorem instr_887_omitted_sub : internalOmittedSubFaults instr_887 = [] := by decide +kernel
theorem instr_887_external : externalFaults statuteIndex statuteIndexTree instr_887 = [] := by decide +kernel
theorem instr_887_defrefs : defRefFaults instr_887 = [] := by decide +kernel
theorem instr_887_dup_secs : duplicateSectionKeys instr_887 = [] := by decide +kernel
theorem instr_887_dup_subs : duplicateSubPaths instr_887 = [] := by decide +kernel
theorem instr_887_body_gaps : bodySectionGaps instr_887 = [] := by decide +kernel

-- ACT-XXXV-2021: University of Islamabad Act, 2021
def instr_888_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Board of Governors", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Controller Examinations", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Constituent College", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Executive Committee", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Foundation", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Patron", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Representation Committees", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"v", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:Treasurer", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Teachers", .inForce⟩, ⟨"y", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"z", .inForce⟩, ⟨"def:University Teacher", .inForce⟩, ⟨"za", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"xxxi", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/c/iv", .inForce⟩, ⟨"1/c/v", .inForce⟩, ⟨"1/c/vi", .inForce⟩, ⟨"1/c/vii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩]
def instr_888_sections_1 : List Section :=
  [⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/n/i", .inForce⟩, ⟨"2/n/ii", .inForce⟩, ⟨"2/n/iii", .inForce⟩, ⟨"2/n/iv", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩]
def instr_888_sections : List Section :=
  instr_888_sections_0 ++ (instr_888_sections_1)
def instr_888_defs : List String :=
  ["Academic Council", "Authority", "Board of Governors", "Chancellor", "Controller Examinations", "Commission", "Constituent College", "Dean", "Department", "Director", "Executive Committee", "Faculty", "Foundation", "Government", "Patron", "Prescribed", "Principal", "Representation Committees", "Review Panel", "Search Committee", "Treasurer", "Teachers", "University", "University Teacher"]
def instr_888_internalRefs : List InternalRef :=
  [⟨"body:2", "24", "", 23, 14, "body"⟩, ⟨"body:2", "9", "", 8, 7, "body"⟩, ⟨"body:2", "12", "", 11, 10, "body"⟩, ⟨"body:3", "16", "", 15, 17, "body"⟩, ⟨"body:9", "20", "", 19, 13, "body"⟩, ⟨"body:17", "24", "", 23, 14, "body"⟩, ⟨"body:18", "26", "", 25, 18, "body"⟩, ⟨"body:18", "27", "", 26, 13, "body"⟩, ⟨"body:18", "28", "", 27, 0, "body"⟩, ⟨"body:20", "24", "", 23, 14, "body"⟩, ⟨"body:22", "24", "", 23, 14, "body"⟩, ⟨"body:24", "17", "", 16, 24, "body"⟩, ⟨"body:24", "20", "", 19, 13, "body"⟩, ⟨"body:24", "22", "", 21, 16, "body"⟩, ⟨"body:27", "6", "", 5, 2, "body"⟩]
def instr_888_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717)]
def instr_888_defRefs : List (String × String × Nat) :=
  []
def instr_888 : Instr :=
  { code := "ACT-XXXV-2021",
    title := "University of Islamabad Act, 2021",
    year := 2021,
    sections := instr_888_sections,
    defs := instr_888_defs,
    internalRefs := instr_888_internalRefs,
    externalRefs := instr_888_externalRefs,
    defRefs := instr_888_defRefs }
theorem instr_888_missing_sec : internalMissingSectionFaults instr_888 = [] := by decide +kernel
theorem instr_888_omitted_sec : internalOmittedSectionFaults instr_888 = [] := by decide +kernel
theorem instr_888_missing_sub : internalMissingSubFaults instr_888 = [] := by decide +kernel
theorem instr_888_omitted_sub : internalOmittedSubFaults instr_888 = [] := by decide +kernel
theorem instr_888_external : externalFaults statuteIndex statuteIndexTree instr_888 = [] := by decide +kernel
theorem instr_888_defrefs : defRefFaults instr_888 = [] := by decide +kernel
theorem instr_888_dup_secs : duplicateSectionKeys instr_888 = [] := by decide +kernel
def instr_888_dup_subs_expected_0 : List (String × String) := [("body:4", "xxxi")]
theorem instr_888_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_888_sections_0, [], [], [], []⟩ = instr_888_dup_subs_expected_0 := by decide +kernel
def instr_888_dup_subs_expected_1 : List (String × String) := []
theorem instr_888_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_888_sections_1, [], [], [], []⟩ = instr_888_dup_subs_expected_1 := by decide +kernel
theorem instr_888_dup_subs : duplicateSubPaths instr_888 = instr_888_dup_subs_expected_0 ++ (instr_888_dup_subs_expected_1) := ((splitDupSub instr_888_sections_0 (instr_888_sections_1)).trans (appEq instr_888_dup_subs_0 instr_888_dup_subs_1))
theorem instr_888_body_gaps : bodySectionGaps instr_888 = [] := by decide +kernel

-- ACT-X-1918: Usurious Loans Act, 1918
def instr_889_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:Interest", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:Loan", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:Suit to which this Act applies", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩]
def instr_889_defs : List String :=
  ["Interest", "Loan", "Suit to which this Act applies"]
def instr_889_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "", 2, 19, "body"⟩]
def instr_889_externalRefs : List (String × String × Nat) :=
  [("body:3", "Usury Laws Repeal Act, 1855", 962), ("body:3", "ACT-IV-1882", 76)]
def instr_889_defRefs : List (String × String × Nat) :=
  []
def instr_889 : Instr :=
  { code := "ACT-X-1918",
    title := "Usurious Loans Act, 1918",
    year := 1918,
    sections := instr_889_sections,
    defs := instr_889_defs,
    internalRefs := instr_889_internalRefs,
    externalRefs := instr_889_externalRefs,
    defRefs := instr_889_defRefs }
theorem instr_889_missing_sec : internalMissingSectionFaults instr_889 = [] := by decide +kernel
theorem instr_889_omitted_sec : internalOmittedSectionFaults instr_889 = [] := by decide +kernel
theorem instr_889_missing_sub : internalMissingSubFaults instr_889 = [] := by decide +kernel
theorem instr_889_omitted_sub : internalOmittedSubFaults instr_889 = [] := by decide +kernel
theorem instr_889_external : externalFaults statuteIndex statuteIndexTree instr_889 = [("body:3", "Usury Laws Repeal Act, 1855")] := by decide +kernel
theorem instr_889_defrefs : defRefFaults instr_889 = [] := by decide +kernel
theorem instr_889_dup_secs : duplicateSectionKeys instr_889 = [] := by decide +kernel
theorem instr_889_dup_subs : duplicateSubPaths instr_889 = [("body:3", "1/b/i"), ("body:3", "1/b/ii")] := by decide +kernel
theorem instr_889_body_gaps : bodySectionGaps instr_889 = [] := by decide +kernel

-- ACT-XIII-1880: Vaccination Act, 1880
def instr_890_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:Municipal Commissioners", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:parent", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:guardian", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:unprotected child", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:inoculation", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:vaccination-circle", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:vaccinator", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:vaccination-season", .inForce⟩]⟩,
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
   ⟨"body", "15", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩]
def instr_890_defs : List String :=
  ["Municipal Commissioners", "parent", "guardian", "unprotected child", "inoculation", "vaccination-circle", "vaccinator", "vaccination-season"]
def instr_890_internalRefs : List InternalRef :=
  [⟨"body:22", "22", "a", 21, 0, "body"⟩, ⟨"body:22", "22", "b", 21, 1, "body"⟩, ⟨"body:22", "22", "c", 21, 2, "body"⟩, ⟨"body:22", "22", "d", 21, 3, "body"⟩]
def instr_890_externalRefs : List (String × String × Nat) :=
  []
def instr_890_defRefs : List (String × String × Nat) :=
  []
def instr_890 : Instr :=
  { code := "ACT-XIII-1880",
    title := "Vaccination Act, 1880",
    year := 1880,
    sections := instr_890_sections,
    defs := instr_890_defs,
    internalRefs := instr_890_internalRefs,
    externalRefs := instr_890_externalRefs,
    defRefs := instr_890_defRefs }
theorem instr_890_missing_sec : internalMissingSectionFaults instr_890 = [] := by decide +kernel
theorem instr_890_omitted_sec : internalOmittedSectionFaults instr_890 = [] := by decide +kernel
theorem instr_890_missing_sub : internalMissingSubFaults instr_890 = [] := by decide +kernel
theorem instr_890_omitted_sub : internalOmittedSubFaults instr_890 = [] := by decide +kernel
theorem instr_890_external : externalFaults statuteIndex statuteIndexTree instr_890 = [] := by decide +kernel
theorem instr_890_defrefs : defRefFaults instr_890 = [] := by decide +kernel
theorem instr_890_dup_secs : duplicateSectionKeys instr_890 = [] := by decide +kernel
theorem instr_890_dup_subs : duplicateSubPaths instr_890 = [] := by decide +kernel
theorem instr_890_body_gaps : bodySectionGaps instr_890 = [] := by decide +kernel

-- ACT-LXXIV-1950: Vagrancy (Capital of the Federation) Act, 1950
def instr_891_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:Child", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:Poor House", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:Public place", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:Special Magistrate", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:Vagrant", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"7/e", .inForce⟩, ⟨"7/e/i", .inForce⟩, ⟨"7/e/ii", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"def:vagrant", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩]
def instr_891_defs : List String :=
  ["Child", "Poor House", "Prescribed", "Public place", "Special Magistrate", "Vagrant", "vagrant"]
def instr_891_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 0, "body"⟩, ⟨"body:5", "4", "", 3, 4, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:7", "5", "", 4, 4, "body"⟩, ⟨"body:7", "11", "", 10, 6, "body"⟩, ⟨"body:8", "7", "1", 6, 0, "body"⟩, ⟨"body:9", "5", "4", 4, 3, "body"⟩, ⟨"body:9", "6", "", 5, 3, "body"⟩, ⟨"body:9", "7", "", 6, 2, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "2", 8, 1, "body"⟩, ⟨"body:11", "11", "1/a", 10, 1, "body"⟩, ⟨"body:14", "13", "", 12, 0, "body"⟩, ⟨"body:15", "13", "", 12, 0, "body"⟩]
def instr_891_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-V-1898", 164)]
def instr_891_defRefs : List (String × String × Nat) :=
  []
def instr_891 : Instr :=
  { code := "ACT-LXXIV-1950",
    title := "Vagrancy (Capital of the Federation) Act, 1950",
    year := 1950,
    sections := instr_891_sections,
    defs := instr_891_defs,
    internalRefs := instr_891_internalRefs,
    externalRefs := instr_891_externalRefs,
    defRefs := instr_891_defRefs }
theorem instr_891_missing_sec : internalMissingSectionFaults instr_891 = [] := by decide +kernel
theorem instr_891_omitted_sec : internalOmittedSectionFaults instr_891 = [] := by decide +kernel
theorem instr_891_missing_sub : internalMissingSubFaults instr_891 = [] := by decide +kernel
theorem instr_891_omitted_sub : internalOmittedSubFaults instr_891 = [] := by decide +kernel
theorem instr_891_external : externalFaults statuteIndex statuteIndexTree instr_891 = [] := by decide +kernel
theorem instr_891_defrefs : defRefFaults instr_891 = [] := by decide +kernel
theorem instr_891_dup_secs : duplicateSectionKeys instr_891 = [] := by decide +kernel
theorem instr_891_dup_subs : duplicateSubPaths instr_891 = [] := by decide +kernel
theorem instr_891_body_gaps : bodySectionGaps instr_891 = [] := by decide +kernel

-- ACT-LXIII-1975: Validation of Laws Act, 1975
def instr_892_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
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
   ⟨"sch1", "39", .inForce, []⟩,
   ⟨"sch1", "40", .inForce, []⟩,
   ⟨"sch1", "41", .inForce, []⟩,
   ⟨"sch1", "42", .inForce, []⟩,
   ⟨"sch1", "43", .inForce, []⟩,
   ⟨"sch1", "44", .inForce, []⟩,
   ⟨"sch1", "45", .inForce, []⟩,
   ⟨"sch1", "46", .inForce, []⟩,
   ⟨"sch1", "47", .inForce, []⟩,
   ⟨"sch1", "48", .inForce, []⟩,
   ⟨"sch1", "49", .inForce, []⟩,
   ⟨"sch1", "50", .inForce, []⟩,
   ⟨"sch1", "51", .inForce, []⟩,
   ⟨"sch1", "52", .inForce, []⟩,
   ⟨"sch1", "53", .inForce, []⟩,
   ⟨"sch1", "54", .inForce, []⟩,
   ⟨"sch1", "55", .inForce, []⟩,
   ⟨"sch1", "56", .inForce, []⟩,
   ⟨"sch1", "57", .inForce, []⟩,
   ⟨"sch1", "58", .inForce, []⟩,
   ⟨"sch1", "59", .inForce, []⟩,
   ⟨"sch1", "60", .inForce, []⟩,
   ⟨"sch1", "61", .inForce, []⟩,
   ⟨"sch1", "62", .inForce, []⟩,
   ⟨"sch1", "63", .inForce, []⟩,
   ⟨"sch1", "64", .inForce, []⟩,
   ⟨"sch1", "65", .inForce, []⟩,
   ⟨"sch1", "66", .inForce, []⟩,
   ⟨"sch1", "67", .inForce, []⟩,
   ⟨"sch1", "68", .inForce, []⟩,
   ⟨"sch1", "69", .inForce, []⟩,
   ⟨"sch1", "70", .inForce, []⟩,
   ⟨"sch1", "71", .inForce, []⟩,
   ⟨"sch1", "72", .inForce, []⟩,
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
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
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
   ⟨"sch1", "39", .inForce, []⟩,
   ⟨"sch1", "40", .inForce, []⟩,
   ⟨"sch1", "41", .inForce, []⟩,
   ⟨"sch1", "42", .inForce, []⟩,
   ⟨"sch1", "43", .inForce, []⟩,
   ⟨"sch1", "44", .inForce, []⟩,
   ⟨"sch1", "45", .inForce, []⟩,
   ⟨"sch1", "46", .inForce, []⟩,
   ⟨"sch1", "47", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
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
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩,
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
   ⟨"sch1", "16", .inForce, []⟩]
def instr_892_defs : List String :=
  []
def instr_892_internalRefs : List InternalRef :=
  []
def instr_892_externalRefs_0 : List (String × String × Nat) :=
  [("sch1:1", "Province of West Pakistan (Dissolution) Order, 1970", 962), ("sch1:2", "High Courts (Establishment) Order, 1970", 962), ("sch1:3", "High Court Judges (Leave, Pension and Privileges) Order, 1970", 962), ("sch1:4", "Preparation of Electoral Rolls (Centrally Administered Tribal Areas) Order, 1970", 962), ("sch1:5", "High Court Judges (Leave, Pension and Privileges) (Amendment) Order, 1970", 962), ("sch1:6", "High Courts (Establishment) (Amendment) Order, 1970", 962), ("sch1:7", "High Courts (Establishment) (Second Amendment) Order, 1970", 962), ("sch1:8", "Judges (Compulsory Leave) Order, 1970", 962), ("sch1:9", "Dissolution of West Pakistan Province (Rights, Properties, Assets and Liabilities) Order, 1971", 962), ("sch1:10", "West Pakistan Statutory Corporations (Financing) Order, 1971", 962), ("sch1:11", "West Pakistan Water and Power Development Authority (Financing) Order, 1971", 962), ("sch1:12", "Pakistan Western Railway (Budgetary Arrangements and Investments) Order, 1971", 962), ("sch1:13", "Distribution of Revenues Order, 1971", 962), ("sch1:14", "Islamabad Capital Territory (Administration) Order, 1971", 962), ("sch1:15", "(Special Court) Order, 1971", 962), ("sch1:16", "West Pakistan Rangers (Reconstitution) Order, 1971", 962), ("sch1:17", "Sitting of the Supreme Court Order, 1971", 962), ("sch1:1", "Improper Acquisition of Property (Special Committees) Ordinance, 1969", 962), ("sch1:2", "International Monetary Fund and Bank (Amendment) Ordinance, 1969", 962), ("sch1:3", "State Bank of Pakistan (Amendment) Ordinance, 1969", 962), ("sch1:4", "Improper Acquisition of Property (Special Committees) (Amendment) Ordinance, 1969", 962), ("sch1:5", "British Statutes (Application to Pakistan) Repeal Ordinance, 1969", 962), ("sch1:6", "Income-tax (Amendment) Ordinance, 1969", 962), ("sch1:7", "Sales Tax (Amendment) Ordinance, 1969", 962), ("sch1:8", "Finance Ordinance, 1969", 962), ("sch1:9", "Securities and Exchange Ordinance, 1969", 962), ("sch1:10", "Improper Acquisition of Property (Special Committees) (Second Amendment) Ordinance, 1969", 962), ("sch1:11", "ORD-XIX-1969", 808), ("sch1:12", "Code of Criminal Procedure (Amendment) Ordinance, 1969", 962), ("sch1:14", "Industrial Relations Ordinance, 1969", 962), ("sch1:15", "Equity Participation Fund Ordinance, 1970", 962), ("sch1:16", "Industrial Development Bank of Pakistan (Amendment) Ordinance, 1970", 962), ("sch1:17", "State Bank of Pakistan (Amendment) Ordinance, 1970", 962), ("sch1:18", "Monopolies and Restrictive Trade Practices (Control and Prevention) Ordinance, 1970", 962), ("sch1:19", "Code of Civil Procedure (Amendment) Ordinance, 1970", 962), ("sch1:20", "ORD-VII-1970", 764), ("sch1:21", "Imports and Exports (Control) (Amendment) Ordinance, 1970", 962), ("sch1:22", "Chartered Accountants (Amendment) Ordinance, 1970", 962), ("sch1:23", "Wireless Telegraphy (Amendment) Ordinance, 1970", 962), ("sch1:24", "Finance Ordinance, 1970", 962), ("sch1:25", "Companies Profits (Workers Participation) (Amendment) Ordinance, 1970", 962)]
def instr_892_externalRefs_1 : List (String × String × Nat) :=
  [("sch1:26", "National and Provincial Assemblies (Elections) Ordinance, 1970", 962), ("sch1:27", "National Bank of Pakistan (Amendment) Ordinance, 1970", 962), ("sch1:28", "Sales Tax (Amendment) Ordinance, 1970", 962), ("sch1:29", "Census (Amendment) Ordinance, 1970", 962), ("sch1:30", "National and Provincial Assemblies (Elections) (Amendment) Ordinance, 1970", 962), ("sch1:31", "National and Provincial Assemblies (Elections) (Second Amendment) Ordinance, 1970", 962), ("sch1:32", "Industrial Relations (Amendment) Ordinance, 1970", 962), ("sch1:33", "ORD-XX-1970", 858), ("sch1:34", "National and Provincial Assemblies (Elections) (Third Amendment) Ordinance, 1970", 962), ("sch1:35", "ORD-XXII-1970", 868), ("sch1:36", "National and Provincial Assemblies (Elections) (Fourth Amendment) Ordinance, 1970", 962), ("sch1:37", "Cotton (Amendment) Ordinance, 1970", 962), ("sch1:38", "Insurance (Amendment) Ordinance, 1970", 962), ("sch1:39", "National and Provincial Assemblies (Elections) (Fifth Amendment) Ordinance, 1970", 962), ("sch1:40", "Tax Laws (Amendment) Ordinance, 1971", 962), ("sch1:41", "ORD-II-1971", 678), ("sch1:42", "Oil and Gas Development Corporation (Amendment) Ordinance, 1971", 962), ("sch1:43", "Trade Marks (Amendment) Ordinance, 1971", 962), ("sch1:44", "Pakistan Tobacco Board (Amendment) Ordinance, 1971", 962), ("sch1:45", "Commander-in-Chief (Delegation of Powers) Ordinance, 1971", 962), ("sch1:46", "Banking Companies (Amendment) Ordinance, 1971", 962), ("sch1:47", "Regulation of Mines and Oil-fields and Mineral Development (Government Control) (Amendment) Ordinance, 1971", 962), ("sch1:48", "ORD-IX-1971", 700), ("sch1:49", "Price Equalization Surcharge (Validation) Ordinance, 1971", 962), ("sch1:50", "ORD-XI-1971", 787), ("sch1:51", "Investment Corporation of Pakistan (Amendment) Ordinance, 1971", 962), ("sch1:52", "Pakistan Army Act (Amendment) Ordinance, 1971", 962), ("sch1:53", "Finance Ordinance, 1971", 962), ("sch1:54", "Railway Surcharge (Pakistan Western Railway) Ordinance, 1971", 962), ("sch1:55", "Equity Participation Fund (Amendment) Ordinance, 1971", 962), ("sch1:56", "Finance (Supplementary Provisions) Ordinance, 1971", 962), ("sch1:57", "Decorations (Amendment) Ordinance, 1971", 962), ("sch1:58", "Soldiers (Litigation) (Amendment) Ordinance, 1971", 962), ("sch1:59", "Industrial Development Bank of Pakistan (Amendment) Ordinance, 1971", 962), ("sch1:61", "State Bank of Pakistan (Amendment) Ordinance, 1971", 962), ("sch1:62", "Agricultural Development Bank (Amendment) Ordinance, 1971", 962), ("sch1:63", "Provincial Industrial Development Corporation (West Pakistan) (Amendment) Ordinance, 1971", 962), ("sch1:64", "ORD-XXVII-1971", 892), ("sch1:65", "Malaria Eradication Board (Amendment) Ordinance, 1971", 962), ("sch1:66", "National and Provincial Assemblies (Elections) (Amendment) Ordinance, 1971", 962), ("sch1:67", "Defence of Pakistan Ordinance, 1971", 962), ("sch1:68", "ORD-XXXI-1971", 909)]
def instr_892_externalRefs_2 : List (String × String × Nat) :=
  [("sch1:69", "ORD-XXXII-1971", 917), ("sch1:70", "Civil Aviation (Amendment) Ordinance, 1971", 962), ("sch1:71", "Control of Employment (Amendment) Ordinance, 1971", 962), ("sch1:72", "ORD-XXXVI-1971", 935), ("sch1:1", "Income-tax (Correction of Returns and False Declarations) Regulation, 1969", 962), ("sch1:2", "Improper Acquisition of Property Regulation, 1969", 962), ("sch1:5", "Improper Acquisition of Property Regulation, 1969", 962), ("sch1:6", "Government Agricultural Land (Recovery of Illegal Possession) Regulation, 1969", 962), ("sch1:7", "Enemy Property (Payment of Money Due to Enemy) Regulation, 1970", 962), ("sch1:8", "Withdrawal of Currency Notes (High Denominations) Regulation, 1971", 962), ("sch1:9", "Peshawar District and Tribal Areas (Settlement of Disputes) Regulation, 1971", 962), ("sch1:10", "Convention Muslim League and Awami League (Scrutiny of Funds) Regulation, 1971", 962), ("sch1:1", "National Assembly (Elections) (Centrally Administered Tribal Areas) Regulation, 1970", 962), ("sch1:2", "Centrally Administered Tribal Areas Development Corporation Regulation, 1970", 962), ("sch1:3", "National Assembly (Elections) (Centrally Administered Tribal Areas) (Amendment) Regulation, 1970", 962), ("sch1:1", "West Pakistan Tribunals of Inquiry Ordinance, 1969", 962), ("sch1:2", "West Pakistan Railway Servants Benevolent Fund Ordinance, 1969", 962), ("sch1:3", "Whipping (West Pakistan Amendment) Ordinance, 1969", 962), ("sch1:4", "West Pakistan Finance Ordinance, 1969", 962), ("sch1:5", "PK-1969-WEST-PAKISTAN-SHOPS-AND-ESTABLISHMENTS-ORDINANCE-1969", 947), ("sch1:6", "West Pakistan Railway Servants' Welfare Fund Ordinance, 1969", 962), ("sch1:7", "West Pakistan Publication of Books (Regulation and Control) Ordinance, 1969", 962), ("sch1:8", "West Pakistan Duty on Excessive Wastage of Spirits in Distilleries (Validation) Ordinance, 1969", 962), ("sch1:9", "ORD-XX-1969", 857), ("sch1:11", "West Pakistan Board of Intermediate and Secondary Education (Quetta) Ordinance, 1969", 962), ("sch1:12", "West Pakistan Civil Services (Appellate Tribunals) Ordinance, 1969", 962), ("sch1:13", "North-West Frontier Province Tenancy (Validation and Extension of Period for Payment of Compensation) Ordinance, 1969", 962), ("sch1:14", "Punjab Tenancy (Validation and Extension of Period for Payment of Compensation) Ordinance, 1969", 962), ("sch1:15", "Criminal Law (West Pakistan Amendment) Ordinance, 1969", 962), ("sch1:16", "West Pakistan Urban Immovable Property (Validation of Valuation List and Tax) Ordinance, 1969", 962), ("sch1:17", "Colonization of Government Lands (Punjab) (West Pakistan Amendment) Ordinance, 1969", 962), ("sch1:18", "West Pakistan Privy Purses (Charged Expenditure) Ordinance, 1969", 962), ("sch1:19", "ACT-VIII-1873", 239), ("sch1:19", "(Extension to III Lora Canal of Bannu District) Ordinance, 1969", 962), ("sch1:20", "Notaries (West Pakistan Amendment) Ordinance, 1969", 962), ("sch1:21", "Land Acquisition (West Pakistan Amendment) Ordinance, 1969", 962), ("sch1:22", "Canal and Drainage (West Pakistan Amendment) Ordinance, 1970", 962), ("sch1:23", "Prevention of Corruption (West Pakistan Amendment) Ordinance, 1970", 962), ("sch1:24", "West Pakistan Anti-Corruption Establishment (Amendment) Ordinance, 1970", 962), ("sch1:25", "Canal and Drainage Act (West Pakistan Second Amendment) Ordinance, 1970", 962), ("sch1:26", "Railways (Transport of Goods) (West Pakistan Amendment) Ordinance, 1970", 962), ("sch1:27", "West Pakistan Urban Rent Restriction (Amendment) Ordinance, 1970", 962)]
def instr_892_externalRefs_3 : List (String × String × Nat) :=
  [("sch1:28", "Pakistan Criminal Law (West Pakistan Amendment) Ordinance, 1970", 962), ("sch1:30", "West Pakistan Motor Vehicles (Amendment) Ordinance, 1970", 962), ("sch1:31", "West Pakistan Land Revenue (Amendment) Ordinance, 1970", 962), ("sch1:32", "Minimum Wages (West Pakistan Amendment) Ordinance, 1970", 962), ("sch1:33", "Agricultural Produce Markets (West Pakistan Amendment) Ordinance, 1970", 962), ("sch1:34", "West Pakistan Requisition of Stage Carriages (Temporary Powers) Ordinance, 1970", 962), ("sch1:35", "West Pakistan Jamia Islamia (Bahawalpur) (Amendment) Ordinance, 1970", 962), ("sch1:36", "West Pakistan Local Councils High Schools (Taking Over) Ordinance, 1970", 962), ("sch1:37", "West Pakistan Motor Vehicles (Amendment) Amending Ordinance, 1970", 962), ("sch1:38", "West Pakistan Repealing Ordinance, 1970", 962), ("sch1:40", "ORD-XX-1970-2", 859), ("sch1:41", "West Pakistan (Punjab) Finance Ordinance, 1970", 962), ("sch1:42", "West Pakistan (Sind) Finance Ordinance, 1970", 962), ("sch1:43", "West Pakistan (North-West Frontier Province) Finance Ordinance, 1970", 962), ("sch1:44", "West Pakistan (Baluchistan) Finance Ordinance, 1970", 962), ("sch1:45", "West Pakistan Motor Vehicles (Second Amendment) Ordinance, 1970", 962), ("sch1:46", "West Pakistan Land Reforms Regulation (Amendment) Ordinance, 1970", 962), ("sch1:47", "West Pakistan Publication of Textbooks (Regulation and Control) Ordinance, 1970", 962), ("sch1:1", "Chitral and Swat (Administration) Regulation, 1969", 962), ("sch1:2", "Amb (Administration) Regulation, 1969", 962), ("sch1:3", "Co-operative Societies Act, 1925", 962), ("sch1:3", "(Application to Tribal Areas of Peshawar, Dera Ismail Khan and Malakand Divisions) Regulation, 1970", 962), ("sch1:1", "West Pakistan Urban Immovable Property Tax (Punjab Amendment) Ordinance, 1970", 962), ("sch1:2", "Punjab Social Services Board Ordinance, 1970", 962), ("sch1:3", "West Pakistan Nursing Services (Punjab Amendment) Ordinance, 1970", 962), ("sch1:4", "West Pakistan Motor Vehicles Taxation (Punjab Amendment) Ordinance, 1970", 962), ("sch1:5", "Soil Reclamation (Punjab Amendment) Ordinance, 1970", 962), ("sch1:6", "Medical Colleges (Governing Bodies) (Punjab Repeal) Ordinance, 1970", 962), ("sch1:7", "West Pakistan Animals Slaughter Control (Punjab Amendment) Ordinance, 1970", 962), ("sch1:8", "West Pakistan Motor Vehicles (Punjab Amendment) Ordinance, 1970", 962), ("sch1:9", "West Pakistan Private Colleges (Management and Control) (Punjab Amendment) Ordinance, 1970", 962), ("sch1:10", "West Pakistan Co-operative Board (Dissolution) (Punjab Amendment) Ordinance, 1971", 962), ("sch1:11", "Thal (Increase in Value) (Validation of Levy of Tax) Ordinance, 1971", 962), ("sch1:12", "West Pakistan Board of Technical Education (Punjab Amendment) Ordinance, 1971", 962), ("sch1:13", "West Pakistan Consolidation of Holdings (Punjab Amendment) Ordinance, 1971", 962), ("sch1:14", "West Pakistan Text Book Board (Punjab Amendment) Ordinance, 1971", 962), ("sch1:15", "West Pakistan Publication of Textbooks (Regulation and Control) (Punjab Amendment) Ordinance, 1971", 962), ("sch1:16", "West Pakistan Criminal Law (Amendment) Act (Transfer of Pending Cases) Ordinance, 1971", 962), ("sch1:17", "Punjab Taunsa Barrage Betterment Tax Ordinance, 1971", 962), ("sch1:18", "Code of Criminal Procedure (Punjab Amendment) Ordinance, 1971", 962), ("sch1:19", "West Pakistan Employees' Social Security (Punjab Amendment) Ordinance, 1971", 962)]
def instr_892_externalRefs_4 : List (String × String × Nat) :=
  [("sch1:20", "Punjab Finance Ordinance, 1971", 962), ("sch1:21", "West Pakistan Entertainments Duty (Punjab Second Amendment) Ordinance, 1971", 962), ("sch1:22", "Punjab Fair Price Shops (Factories) Ordinance, 1971", 962), ("sch1:23", "Sewerage and Drainage (Amendment) Ordinance, 1971", 962), ("sch1:24", "Thal Development (Validating) Ordinance, 1971", 962), ("sch1:25", "West Pakistan Waqf Properties (Punjab Amendment) Ordinance, 1971", 962), ("sch1:26", "West Pakistan Agricultural University (Punjab Amendment) Ordinance, 1971", 962), ("sch1:27", "Canal and Drainage (Punjab Amendment) Ordinance, 1971", 962), ("sch1:28", "Punjab Cotton Control (Validation of Levy of Fees) Ordinance, 1971", 962), ("sch1:29", "West Pakistan (Board of Intermediate and Secondary Education, Lahore) (Punjab Amendment) Ordinance, 1971", 962), ("sch1:30", "West Pakistan Board of Technical Education (Punjab Second Amendment) Ordinance, 1971", 962), ("sch1:31", "West Pakistan Motor Vehicles (Punjab Amendment) Ordinance, 1971", 962), ("sch1:32", "Child Marriage Restraint (Punjab Amendment) Ordinance, 1971", 962), ("sch1:33", "West Pakistan Family Courts (Punjab Amendment) Ordinance, 1971", 962), ("sch1:34", "Punjab Local Government Institution (Dissolution) (Extension of Limitation) Ordinance, 1971", 962), ("sch1:35", "West Pakistan Employees' Social Security (Punjab Second Amendment) Ordinance, 1971", 962), ("sch1:37", "West Pakistan Finance (Punjab Amendment) Ordinance, 1971", 962), ("sch1:1", "West Pakistan Board of Revenue (Sind Amendment) Ordinance, 1970", 962), ("sch1:2", "West Pakistan Requisitioning of Immovable Property (Temporary Powers) (Sind Amendment) Ordinance, 1970", 962), ("sch1:3", "West Pakistan Horse-race Betting Tax (Sind Amendment) Ordinance, 1970", 962), ("sch1:4", "West Pakistan Motor Vehicles Taxation (Sind Amendment) Ordinance, 1970", 962), ("sch1:5", "Sind Abkari Act (Amendment) Ordinance, 1970", 962), ("sch1:6", "West Pakistan Tobacco Vend Act (Sind Amendment) Ordinance, 1970", 962), ("sch1:7", "Sind Private Colleges (Management and Control) Ordinance, 1970", 962), ("sch1:8", "Sind Consumption of Intoxicants Restriction Act (Amendment) Ordinance, 1970", 962), ("sch1:9", "Sind Textbook Board Ordinance, 1970", 962), ("sch1:10", "Civil Courts (Sind Amendment) Ordinance, 1970", 962), ("sch1:11", "West Pakistan Finance Act (Sind Amendment) Ordinance, 1970", 962), ("sch1:12", "Sind Board of Technical Education Ordinance, 1970", 962), ("sch1:13", "West Pakistan Criminal Law (Amendment) Act (Repeal) (Sind Amendment) Ordinance, 1971", 962), ("sch1:14", "West Pakistan Urban Immovable Property Tax Act (Sind Amendment) Ordinance, 1971", 962), ("sch1:15", "Factories Act (Sind Amendment) Ordinance, 1971", 962), ("sch1:16", "Land Acquisition (West Pakistan Amendment) (Repeal) Ordinance, 1971", 962), ("sch1:17", "Sind Finance Ordinance, 1971", 962), ("sch1:18", "Boilers Act (Sind Amendment) Ordinance, 1971", 962), ("sch1:19", "West Pakistan Historical Mosques and Shrines Fund Cess (Sind Amendment) Ordinance, 1971", 962), ("sch1:20", "West Pakistan Motor Vehicles (Sind Amendment) Ordinance, 1971", 962), ("sch1:21", "Sugar Factories Control Act (Sind Amendment) Ordinance, 1971", 962), ("sch1:22", "Sind (Town Committee, Bhirya Road) Validation of Octroi Tax Ordinance, 1971", 962), ("sch1:23", "West Pakistan Civil Courts (Sind Amendment) Ordinance, 1971", 962), ("sch1:23", "Cooperative Societies Act, 1925", 962)]
def instr_892_externalRefs_5 : List (String × String × Nat) :=
  [("sch1:1", "West Pakistan Board of Revenue (North-West Frontier Province Amendment) Ordinance, 1970", 962), ("sch1:2", "West Pakistan Employees' Social Security (North-West Frontier Province Amendment) Ordinance, 1970", 962), ("sch1:3", "West Pakistan Motor Vehicles (North-West Frontier Province Amendment) Ordinance, 1970", 962), ("sch1:4", "North-West Frontier Province Text Book Board Ordinance, 1971", 962), ("sch1:5", "North-West Frontier Province Government Educational and Training Institutions Ordinance, 1971", 962), ("sch1:6", "North-West Frontier Province Finance Ordinance, 1971", 962), ("sch1:7", "North West Frontier Province Cheshma Right Bank Canal Project (Control and Prevention of Speculation in Land) Ordinance, 1971", 962), ("sch1:8", "Factories Act (North-West Frontier Province Amendment) Ordinance, 1971", 962), ("sch1:8", "REGULATION The Tribal Areas (Application of Laws) Regulation, 1970", 962), ("sch1:1", "University of Baluchistan Ordinance, 1970", 962), ("sch1:2", "Baluchistan Civil Services (Appellate Tribunal) (Amendment) Ordinance, 1970", 962), ("sch1:3", "Baluchistan Pat Feeder Area (Settlement of Land Disputes) Ordinance, 1970", 962), ("sch1:4", "Baluchistan Pat Feeder Area (Settlement of Land Disputes) (Amendment) Ordinance, 1971", 962), ("sch1:5", "West Pakistan Publication of Books (Regulation and Control) (Baluchistan Amendment) Ordinance, 1971", 962), ("sch1:6", "Baluchistan Civil Services (Appellate Tribunal) (Amendment) Ordinance, 1971", 962), ("sch1:7", "Criminal Law (Special Provisions) (Baluchistan Amendment) Ordinance, 1971", 962), ("sch1:8", "Criminal Law (Special Provisions) (Baluchistan Second Amendment) Ordinance, 1971", 962), ("sch1:9", "Civil Procedure (Special Provisions) (Baluchistan Amendment) Ordinance, 1971", 962), ("sch1:10", "Baluchistan Pat Feeder Area (Settlement of Land Disputes) (Second Amendment) Ordinance, 1971", 962), ("sch1:11", "Baluchistan Finance Ordinance, 1971", 962), ("sch1:12", "Baluchistan Sea Fisheries Ordinance, 1971", 962), ("sch1:13", "West Pakistan Motor Vehicles (Baluchistan Amendment) Ordinance, 1971", 962), ("sch1:14", "University of Baluchistan (Amendment) Ordinance, 1971", 962), ("sch1:15", "West Pakistan Motor Vehicles (Baluchistan Second Amendment) Ordinance, 1971", 962), ("sch1:16", "Baluchistan Ministerial (English) Service Joint Cadre (Dissolution) Ordinance, 1971", 962), ("sch1:16", "REGULATION The West Pakistan Foodstuffs (Control) Act (Application to Tribal Areas) Regulation, 1971", 962)]
def instr_892_externalRefs : List (String × String × Nat) :=
  instr_892_externalRefs_0 ++ (instr_892_externalRefs_1 ++ (instr_892_externalRefs_2 ++ (instr_892_externalRefs_3 ++ (instr_892_externalRefs_4 ++ (instr_892_externalRefs_5)))))
def instr_892_defRefs : List (String × String × Nat) :=
  []
def instr_892 : Instr :=
  { code := "ACT-LXIII-1975",
    title := "Validation of Laws Act, 1975",
    year := 1975,
    sections := instr_892_sections,
    defs := instr_892_defs,
    internalRefs := instr_892_internalRefs,
    externalRefs := instr_892_externalRefs,
    defRefs := instr_892_defRefs }
theorem instr_892_missing_sec : internalMissingSectionFaults instr_892 = [] := by decide +kernel
theorem instr_892_omitted_sec : internalOmittedSectionFaults instr_892 = [] := by decide +kernel
theorem instr_892_missing_sub : internalMissingSubFaults instr_892 = [] := by decide +kernel
theorem instr_892_omitted_sub : internalOmittedSubFaults instr_892 = [] := by decide +kernel
def instr_892_external_expected_0 : List (String × String) :=
  [("sch1:1", "Province of West Pakistan (Dissolution) Order, 1970"), ("sch1:2", "High Courts (Establishment) Order, 1970"), ("sch1:3", "High Court Judges (Leave, Pension and Privileges) Order, 1970"), ("sch1:4", "Preparation of Electoral Rolls (Centrally Administered Tribal Areas) Order, 1970"), ("sch1:5", "High Court Judges (Leave, Pension and Privileges) (Amendment) Order, 1970"), ("sch1:6", "High Courts (Establishment) (Amendment) Order, 1970"), ("sch1:7", "High Courts (Establishment) (Second Amendment) Order, 1970"), ("sch1:8", "Judges (Compulsory Leave) Order, 1970"), ("sch1:9", "Dissolution of West Pakistan Province (Rights, Properties, Assets and Liabilities) Order, 1971"), ("sch1:10", "West Pakistan Statutory Corporations (Financing) Order, 1971"), ("sch1:11", "West Pakistan Water and Power Development Authority (Financing) Order, 1971"), ("sch1:12", "Pakistan Western Railway (Budgetary Arrangements and Investments) Order, 1971"), ("sch1:13", "Distribution of Revenues Order, 1971"), ("sch1:14", "Islamabad Capital Territory (Administration) Order, 1971"), ("sch1:15", "(Special Court) Order, 1971"), ("sch1:16", "West Pakistan Rangers (Reconstitution) Order, 1971"), ("sch1:17", "Sitting of the Supreme Court Order, 1971"), ("sch1:1", "Improper Acquisition of Property (Special Committees) Ordinance, 1969"), ("sch1:2", "International Monetary Fund and Bank (Amendment) Ordinance, 1969"), ("sch1:3", "State Bank of Pakistan (Amendment) Ordinance, 1969"), ("sch1:4", "Improper Acquisition of Property (Special Committees) (Amendment) Ordinance, 1969"), ("sch1:5", "British Statutes (Application to Pakistan) Repeal Ordinance, 1969"), ("sch1:6", "Income-tax (Amendment) Ordinance, 1969"), ("sch1:7", "Sales Tax (Amendment) Ordinance, 1969"), ("sch1:8", "Finance Ordinance, 1969"), ("sch1:9", "Securities and Exchange Ordinance, 1969"), ("sch1:10", "Improper Acquisition of Property (Special Committees) (Second Amendment) Ordinance, 1969"), ("sch1:12", "Code of Criminal Procedure (Amendment) Ordinance, 1969"), ("sch1:14", "Industrial Relations Ordinance, 1969"), ("sch1:15", "Equity Participation Fund Ordinance, 1970"), ("sch1:16", "Industrial Development Bank of Pakistan (Amendment) Ordinance, 1970"), ("sch1:17", "State Bank of Pakistan (Amendment) Ordinance, 1970"), ("sch1:18", "Monopolies and Restrictive Trade Practices (Control and Prevention) Ordinance, 1970"), ("sch1:19", "Code of Civil Procedure (Amendment) Ordinance, 1970"), ("sch1:21", "Imports and Exports (Control) (Amendment) Ordinance, 1970"), ("sch1:22", "Chartered Accountants (Amendment) Ordinance, 1970"), ("sch1:23", "Wireless Telegraphy (Amendment) Ordinance, 1970"), ("sch1:24", "Finance Ordinance, 1970"), ("sch1:25", "Companies Profits (Workers Participation) (Amendment) Ordinance, 1970")]
theorem instr_892_external_0 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_892_externalRefs_0, []⟩ = instr_892_external_expected_0 := by decide +kernel
def instr_892_external_expected_1 : List (String × String) :=
  [("sch1:26", "National and Provincial Assemblies (Elections) Ordinance, 1970"), ("sch1:27", "National Bank of Pakistan (Amendment) Ordinance, 1970"), ("sch1:28", "Sales Tax (Amendment) Ordinance, 1970"), ("sch1:29", "Census (Amendment) Ordinance, 1970"), ("sch1:30", "National and Provincial Assemblies (Elections) (Amendment) Ordinance, 1970"), ("sch1:31", "National and Provincial Assemblies (Elections) (Second Amendment) Ordinance, 1970"), ("sch1:32", "Industrial Relations (Amendment) Ordinance, 1970"), ("sch1:34", "National and Provincial Assemblies (Elections) (Third Amendment) Ordinance, 1970"), ("sch1:36", "National and Provincial Assemblies (Elections) (Fourth Amendment) Ordinance, 1970"), ("sch1:37", "Cotton (Amendment) Ordinance, 1970"), ("sch1:38", "Insurance (Amendment) Ordinance, 1970"), ("sch1:39", "National and Provincial Assemblies (Elections) (Fifth Amendment) Ordinance, 1970"), ("sch1:40", "Tax Laws (Amendment) Ordinance, 1971"), ("sch1:42", "Oil and Gas Development Corporation (Amendment) Ordinance, 1971"), ("sch1:43", "Trade Marks (Amendment) Ordinance, 1971"), ("sch1:44", "Pakistan Tobacco Board (Amendment) Ordinance, 1971"), ("sch1:45", "Commander-in-Chief (Delegation of Powers) Ordinance, 1971"), ("sch1:46", "Banking Companies (Amendment) Ordinance, 1971"), ("sch1:47", "Regulation of Mines and Oil-fields and Mineral Development (Government Control) (Amendment) Ordinance, 1971"), ("sch1:49", "Price Equalization Surcharge (Validation) Ordinance, 1971"), ("sch1:51", "Investment Corporation of Pakistan (Amendment) Ordinance, 1971"), ("sch1:52", "Pakistan Army Act (Amendment) Ordinance, 1971"), ("sch1:53", "Finance Ordinance, 1971"), ("sch1:54", "Railway Surcharge (Pakistan Western Railway) Ordinance, 1971"), ("sch1:55", "Equity Participation Fund (Amendment) Ordinance, 1971"), ("sch1:56", "Finance (Supplementary Provisions) Ordinance, 1971"), ("sch1:57", "Decorations (Amendment) Ordinance, 1971"), ("sch1:58", "Soldiers (Litigation) (Amendment) Ordinance, 1971"), ("sch1:59", "Industrial Development Bank of Pakistan (Amendment) Ordinance, 1971"), ("sch1:61", "State Bank of Pakistan (Amendment) Ordinance, 1971"), ("sch1:62", "Agricultural Development Bank (Amendment) Ordinance, 1971"), ("sch1:63", "Provincial Industrial Development Corporation (West Pakistan) (Amendment) Ordinance, 1971"), ("sch1:65", "Malaria Eradication Board (Amendment) Ordinance, 1971"), ("sch1:66", "National and Provincial Assemblies (Elections) (Amendment) Ordinance, 1971"), ("sch1:67", "Defence of Pakistan Ordinance, 1971")]
theorem instr_892_external_1 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_892_externalRefs_1, []⟩ = instr_892_external_expected_1 := by decide +kernel
def instr_892_external_expected_2 : List (String × String) :=
  [("sch1:70", "Civil Aviation (Amendment) Ordinance, 1971"), ("sch1:71", "Control of Employment (Amendment) Ordinance, 1971"), ("sch1:1", "Income-tax (Correction of Returns and False Declarations) Regulation, 1969"), ("sch1:2", "Improper Acquisition of Property Regulation, 1969"), ("sch1:5", "Improper Acquisition of Property Regulation, 1969"), ("sch1:6", "Government Agricultural Land (Recovery of Illegal Possession) Regulation, 1969"), ("sch1:7", "Enemy Property (Payment of Money Due to Enemy) Regulation, 1970"), ("sch1:8", "Withdrawal of Currency Notes (High Denominations) Regulation, 1971"), ("sch1:9", "Peshawar District and Tribal Areas (Settlement of Disputes) Regulation, 1971"), ("sch1:10", "Convention Muslim League and Awami League (Scrutiny of Funds) Regulation, 1971"), ("sch1:1", "National Assembly (Elections) (Centrally Administered Tribal Areas) Regulation, 1970"), ("sch1:2", "Centrally Administered Tribal Areas Development Corporation Regulation, 1970"), ("sch1:3", "National Assembly (Elections) (Centrally Administered Tribal Areas) (Amendment) Regulation, 1970"), ("sch1:1", "West Pakistan Tribunals of Inquiry Ordinance, 1969"), ("sch1:2", "West Pakistan Railway Servants Benevolent Fund Ordinance, 1969"), ("sch1:3", "Whipping (West Pakistan Amendment) Ordinance, 1969"), ("sch1:4", "West Pakistan Finance Ordinance, 1969"), ("sch1:6", "West Pakistan Railway Servants' Welfare Fund Ordinance, 1969"), ("sch1:7", "West Pakistan Publication of Books (Regulation and Control) Ordinance, 1969"), ("sch1:8", "West Pakistan Duty on Excessive Wastage of Spirits in Distilleries (Validation) Ordinance, 1969"), ("sch1:11", "West Pakistan Board of Intermediate and Secondary Education (Quetta) Ordinance, 1969"), ("sch1:12", "West Pakistan Civil Services (Appellate Tribunals) Ordinance, 1969"), ("sch1:13", "North-West Frontier Province Tenancy (Validation and Extension of Period for Payment of Compensation) Ordinance, 1969"), ("sch1:14", "Punjab Tenancy (Validation and Extension of Period for Payment of Compensation) Ordinance, 1969"), ("sch1:15", "Criminal Law (West Pakistan Amendment) Ordinance, 1969"), ("sch1:16", "West Pakistan Urban Immovable Property (Validation of Valuation List and Tax) Ordinance, 1969"), ("sch1:17", "Colonization of Government Lands (Punjab) (West Pakistan Amendment) Ordinance, 1969"), ("sch1:18", "West Pakistan Privy Purses (Charged Expenditure) Ordinance, 1969"), ("sch1:19", "(Extension to III Lora Canal of Bannu District) Ordinance, 1969"), ("sch1:20", "Notaries (West Pakistan Amendment) Ordinance, 1969"), ("sch1:21", "Land Acquisition (West Pakistan Amendment) Ordinance, 1969"), ("sch1:22", "Canal and Drainage (West Pakistan Amendment) Ordinance, 1970"), ("sch1:23", "Prevention of Corruption (West Pakistan Amendment) Ordinance, 1970"), ("sch1:24", "West Pakistan Anti-Corruption Establishment (Amendment) Ordinance, 1970"), ("sch1:25", "Canal and Drainage Act (West Pakistan Second Amendment) Ordinance, 1970"), ("sch1:26", "Railways (Transport of Goods) (West Pakistan Amendment) Ordinance, 1970"), ("sch1:27", "West Pakistan Urban Rent Restriction (Amendment) Ordinance, 1970")]
theorem instr_892_external_2 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_892_externalRefs_2, []⟩ = instr_892_external_expected_2 := by decide +kernel
def instr_892_external_expected_3 : List (String × String) :=
  [("sch1:28", "Pakistan Criminal Law (West Pakistan Amendment) Ordinance, 1970"), ("sch1:30", "West Pakistan Motor Vehicles (Amendment) Ordinance, 1970"), ("sch1:31", "West Pakistan Land Revenue (Amendment) Ordinance, 1970"), ("sch1:32", "Minimum Wages (West Pakistan Amendment) Ordinance, 1970"), ("sch1:33", "Agricultural Produce Markets (West Pakistan Amendment) Ordinance, 1970"), ("sch1:34", "West Pakistan Requisition of Stage Carriages (Temporary Powers) Ordinance, 1970"), ("sch1:35", "West Pakistan Jamia Islamia (Bahawalpur) (Amendment) Ordinance, 1970"), ("sch1:36", "West Pakistan Local Councils High Schools (Taking Over) Ordinance, 1970"), ("sch1:37", "West Pakistan Motor Vehicles (Amendment) Amending Ordinance, 1970"), ("sch1:38", "West Pakistan Repealing Ordinance, 1970"), ("sch1:41", "West Pakistan (Punjab) Finance Ordinance, 1970"), ("sch1:42", "West Pakistan (Sind) Finance Ordinance, 1970"), ("sch1:43", "West Pakistan (North-West Frontier Province) Finance Ordinance, 1970"), ("sch1:44", "West Pakistan (Baluchistan) Finance Ordinance, 1970"), ("sch1:45", "West Pakistan Motor Vehicles (Second Amendment) Ordinance, 1970"), ("sch1:46", "West Pakistan Land Reforms Regulation (Amendment) Ordinance, 1970"), ("sch1:47", "West Pakistan Publication of Textbooks (Regulation and Control) Ordinance, 1970"), ("sch1:1", "Chitral and Swat (Administration) Regulation, 1969"), ("sch1:2", "Amb (Administration) Regulation, 1969"), ("sch1:3", "Co-operative Societies Act, 1925"), ("sch1:3", "(Application to Tribal Areas of Peshawar, Dera Ismail Khan and Malakand Divisions) Regulation, 1970"), ("sch1:1", "West Pakistan Urban Immovable Property Tax (Punjab Amendment) Ordinance, 1970"), ("sch1:2", "Punjab Social Services Board Ordinance, 1970"), ("sch1:3", "West Pakistan Nursing Services (Punjab Amendment) Ordinance, 1970"), ("sch1:4", "West Pakistan Motor Vehicles Taxation (Punjab Amendment) Ordinance, 1970"), ("sch1:5", "Soil Reclamation (Punjab Amendment) Ordinance, 1970"), ("sch1:6", "Medical Colleges (Governing Bodies) (Punjab Repeal) Ordinance, 1970"), ("sch1:7", "West Pakistan Animals Slaughter Control (Punjab Amendment) Ordinance, 1970"), ("sch1:8", "West Pakistan Motor Vehicles (Punjab Amendment) Ordinance, 1970"), ("sch1:9", "West Pakistan Private Colleges (Management and Control) (Punjab Amendment) Ordinance, 1970"), ("sch1:10", "West Pakistan Co-operative Board (Dissolution) (Punjab Amendment) Ordinance, 1971"), ("sch1:11", "Thal (Increase in Value) (Validation of Levy of Tax) Ordinance, 1971"), ("sch1:12", "West Pakistan Board of Technical Education (Punjab Amendment) Ordinance, 1971"), ("sch1:13", "West Pakistan Consolidation of Holdings (Punjab Amendment) Ordinance, 1971"), ("sch1:14", "West Pakistan Text Book Board (Punjab Amendment) Ordinance, 1971"), ("sch1:15", "West Pakistan Publication of Textbooks (Regulation and Control) (Punjab Amendment) Ordinance, 1971"), ("sch1:16", "West Pakistan Criminal Law (Amendment) Act (Transfer of Pending Cases) Ordinance, 1971"), ("sch1:17", "Punjab Taunsa Barrage Betterment Tax Ordinance, 1971"), ("sch1:18", "Code of Criminal Procedure (Punjab Amendment) Ordinance, 1971"), ("sch1:19", "West Pakistan Employees' Social Security (Punjab Amendment) Ordinance, 1971")]
theorem instr_892_external_3 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_892_externalRefs_3, []⟩ = instr_892_external_expected_3 := by decide +kernel
def instr_892_external_expected_4 : List (String × String) :=
  [("sch1:20", "Punjab Finance Ordinance, 1971"), ("sch1:21", "West Pakistan Entertainments Duty (Punjab Second Amendment) Ordinance, 1971"), ("sch1:22", "Punjab Fair Price Shops (Factories) Ordinance, 1971"), ("sch1:23", "Sewerage and Drainage (Amendment) Ordinance, 1971"), ("sch1:24", "Thal Development (Validating) Ordinance, 1971"), ("sch1:25", "West Pakistan Waqf Properties (Punjab Amendment) Ordinance, 1971"), ("sch1:26", "West Pakistan Agricultural University (Punjab Amendment) Ordinance, 1971"), ("sch1:27", "Canal and Drainage (Punjab Amendment) Ordinance, 1971"), ("sch1:28", "Punjab Cotton Control (Validation of Levy of Fees) Ordinance, 1971"), ("sch1:29", "West Pakistan (Board of Intermediate and Secondary Education, Lahore) (Punjab Amendment) Ordinance, 1971"), ("sch1:30", "West Pakistan Board of Technical Education (Punjab Second Amendment) Ordinance, 1971"), ("sch1:31", "West Pakistan Motor Vehicles (Punjab Amendment) Ordinance, 1971"), ("sch1:32", "Child Marriage Restraint (Punjab Amendment) Ordinance, 1971"), ("sch1:33", "West Pakistan Family Courts (Punjab Amendment) Ordinance, 1971"), ("sch1:34", "Punjab Local Government Institution (Dissolution) (Extension of Limitation) Ordinance, 1971"), ("sch1:35", "West Pakistan Employees' Social Security (Punjab Second Amendment) Ordinance, 1971"), ("sch1:37", "West Pakistan Finance (Punjab Amendment) Ordinance, 1971"), ("sch1:1", "West Pakistan Board of Revenue (Sind Amendment) Ordinance, 1970"), ("sch1:2", "West Pakistan Requisitioning of Immovable Property (Temporary Powers) (Sind Amendment) Ordinance, 1970"), ("sch1:3", "West Pakistan Horse-race Betting Tax (Sind Amendment) Ordinance, 1970"), ("sch1:4", "West Pakistan Motor Vehicles Taxation (Sind Amendment) Ordinance, 1970"), ("sch1:5", "Sind Abkari Act (Amendment) Ordinance, 1970"), ("sch1:6", "West Pakistan Tobacco Vend Act (Sind Amendment) Ordinance, 1970"), ("sch1:7", "Sind Private Colleges (Management and Control) Ordinance, 1970"), ("sch1:8", "Sind Consumption of Intoxicants Restriction Act (Amendment) Ordinance, 1970"), ("sch1:9", "Sind Textbook Board Ordinance, 1970"), ("sch1:10", "Civil Courts (Sind Amendment) Ordinance, 1970"), ("sch1:11", "West Pakistan Finance Act (Sind Amendment) Ordinance, 1970"), ("sch1:12", "Sind Board of Technical Education Ordinance, 1970"), ("sch1:13", "West Pakistan Criminal Law (Amendment) Act (Repeal) (Sind Amendment) Ordinance, 1971"), ("sch1:14", "West Pakistan Urban Immovable Property Tax Act (Sind Amendment) Ordinance, 1971"), ("sch1:15", "Factories Act (Sind Amendment) Ordinance, 1971"), ("sch1:16", "Land Acquisition (West Pakistan Amendment) (Repeal) Ordinance, 1971"), ("sch1:17", "Sind Finance Ordinance, 1971"), ("sch1:18", "Boilers Act (Sind Amendment) Ordinance, 1971"), ("sch1:19", "West Pakistan Historical Mosques and Shrines Fund Cess (Sind Amendment) Ordinance, 1971"), ("sch1:20", "West Pakistan Motor Vehicles (Sind Amendment) Ordinance, 1971"), ("sch1:21", "Sugar Factories Control Act (Sind Amendment) Ordinance, 1971"), ("sch1:22", "Sind (Town Committee, Bhirya Road) Validation of Octroi Tax Ordinance, 1971"), ("sch1:23", "West Pakistan Civil Courts (Sind Amendment) Ordinance, 1971"), ("sch1:23", "Cooperative Societies Act, 1925")]
theorem instr_892_external_4 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_892_externalRefs_4, []⟩ = instr_892_external_expected_4 := by decide +kernel
def instr_892_external_expected_5 : List (String × String) :=
  [("sch1:1", "West Pakistan Board of Revenue (North-West Frontier Province Amendment) Ordinance, 1970"), ("sch1:2", "West Pakistan Employees' Social Security (North-West Frontier Province Amendment) Ordinance, 1970"), ("sch1:3", "West Pakistan Motor Vehicles (North-West Frontier Province Amendment) Ordinance, 1970"), ("sch1:4", "North-West Frontier Province Text Book Board Ordinance, 1971"), ("sch1:5", "North-West Frontier Province Government Educational and Training Institutions Ordinance, 1971"), ("sch1:6", "North-West Frontier Province Finance Ordinance, 1971"), ("sch1:7", "North West Frontier Province Cheshma Right Bank Canal Project (Control and Prevention of Speculation in Land) Ordinance, 1971"), ("sch1:8", "Factories Act (North-West Frontier Province Amendment) Ordinance, 1971"), ("sch1:8", "REGULATION The Tribal Areas (Application of Laws) Regulation, 1970"), ("sch1:1", "University of Baluchistan Ordinance, 1970"), ("sch1:2", "Baluchistan Civil Services (Appellate Tribunal) (Amendment) Ordinance, 1970"), ("sch1:3", "Baluchistan Pat Feeder Area (Settlement of Land Disputes) Ordinance, 1970"), ("sch1:4", "Baluchistan Pat Feeder Area (Settlement of Land Disputes) (Amendment) Ordinance, 1971"), ("sch1:5", "West Pakistan Publication of Books (Regulation and Control) (Baluchistan Amendment) Ordinance, 1971"), ("sch1:6", "Baluchistan Civil Services (Appellate Tribunal) (Amendment) Ordinance, 1971"), ("sch1:7", "Criminal Law (Special Provisions) (Baluchistan Amendment) Ordinance, 1971"), ("sch1:8", "Criminal Law (Special Provisions) (Baluchistan Second Amendment) Ordinance, 1971"), ("sch1:9", "Civil Procedure (Special Provisions) (Baluchistan Amendment) Ordinance, 1971"), ("sch1:10", "Baluchistan Pat Feeder Area (Settlement of Land Disputes) (Second Amendment) Ordinance, 1971"), ("sch1:11", "Baluchistan Finance Ordinance, 1971"), ("sch1:12", "Baluchistan Sea Fisheries Ordinance, 1971"), ("sch1:13", "West Pakistan Motor Vehicles (Baluchistan Amendment) Ordinance, 1971"), ("sch1:14", "University of Baluchistan (Amendment) Ordinance, 1971"), ("sch1:15", "West Pakistan Motor Vehicles (Baluchistan Second Amendment) Ordinance, 1971"), ("sch1:16", "Baluchistan Ministerial (English) Service Joint Cadre (Dissolution) Ordinance, 1971"), ("sch1:16", "REGULATION The West Pakistan Foodstuffs (Control) Act (Application to Tribal Areas) Regulation, 1971")]
theorem instr_892_external_5 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_892_externalRefs_5, []⟩ = instr_892_external_expected_5 := by decide +kernel
theorem instr_892_external : externalFaults statuteIndex statuteIndexTree instr_892 = instr_892_external_expected_0 ++ (instr_892_external_expected_1 ++ (instr_892_external_expected_2 ++ (instr_892_external_expected_3 ++ (instr_892_external_expected_4 ++ (instr_892_external_expected_5))))) :=
  ((splitExternal statuteIndex statuteIndexTree instr_892 instr_892_externalRefs_0 (instr_892_externalRefs_1 ++ (instr_892_externalRefs_2 ++ (instr_892_externalRefs_3 ++ (instr_892_externalRefs_4 ++ (instr_892_externalRefs_5))))) rfl).trans
    (appEq instr_892_external_0 ((splitExternal statuteIndex statuteIndexTree (⟨"", "", 0, [], [], [], instr_892_externalRefs_1 ++ (instr_892_externalRefs_2 ++ (instr_892_externalRefs_3 ++ (instr_892_externalRefs_4 ++ (instr_892_externalRefs_5)))), []⟩) instr_892_externalRefs_1 (instr_892_externalRefs_2 ++ (instr_892_externalRefs_3 ++ (instr_892_externalRefs_4 ++ (instr_892_externalRefs_5)))) rfl).trans
    (appEq instr_892_external_1 ((splitExternal statuteIndex statuteIndexTree (⟨"", "", 0, [], [], [], instr_892_externalRefs_2 ++ (instr_892_externalRefs_3 ++ (instr_892_externalRefs_4 ++ (instr_892_externalRefs_5))), []⟩) instr_892_externalRefs_2 (instr_892_externalRefs_3 ++ (instr_892_externalRefs_4 ++ (instr_892_externalRefs_5))) rfl).trans
    (appEq instr_892_external_2 ((splitExternal statuteIndex statuteIndexTree (⟨"", "", 0, [], [], [], instr_892_externalRefs_3 ++ (instr_892_externalRefs_4 ++ (instr_892_externalRefs_5)), []⟩) instr_892_externalRefs_3 (instr_892_externalRefs_4 ++ (instr_892_externalRefs_5)) rfl).trans
    (appEq instr_892_external_3 ((splitExternal statuteIndex statuteIndexTree (⟨"", "", 0, [], [], [], instr_892_externalRefs_4 ++ (instr_892_externalRefs_5), []⟩) instr_892_externalRefs_4 (instr_892_externalRefs_5) rfl).trans
    (appEq instr_892_external_4 instr_892_external_5))))))))))
theorem instr_892_defrefs : defRefFaults instr_892 = [] := by decide +kernel
theorem instr_892_dup_secs : duplicateSectionKeys instr_892 = ["sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:5", "sch1:6", "sch1:7", "sch1:8", "sch1:9", "sch1:10", "sch1:11", "sch1:12", "sch1:13", "sch1:14", "sch1:15", "sch1:16", "sch1:17", "sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:5", "sch1:6", "sch1:7", "sch1:8", "sch1:9", "sch1:10", "sch1:1", "sch1:2", "sch1:3", "sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:5", "sch1:6", "sch1:7", "sch1:8", "sch1:9", "sch1:10", "sch1:11", "sch1:12", "sch1:13", "sch1:14", "sch1:15", "sch1:16", "sch1:17", "sch1:18", "sch1:19", "sch1:20", "sch1:21", "sch1:22", "sch1:23", "sch1:24", "sch1:25", "sch1:26", "sch1:27", "sch1:28", "sch1:29", "sch1:30", "sch1:31", "sch1:32", "sch1:33", "sch1:34", "sch1:35", "sch1:36", "sch1:37", "sch1:38", "sch1:39", "sch1:40", "sch1:41", "sch1:42", "sch1:43", "sch1:44", "sch1:45", "sch1:46", "sch1:47", "sch1:1", "sch1:2", "sch1:3", "sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:5", "sch1:6", "sch1:7", "sch1:8", "sch1:9", "sch1:10", "sch1:11", "sch1:12", "sch1:13", "sch1:14", "sch1:15", "sch1:16", "sch1:17", "sch1:18", "sch1:19", "sch1:20", "sch1:21", "sch1:22", "sch1:23", "sch1:24", "sch1:25", "sch1:26", "sch1:27", "sch1:28", "sch1:29", "sch1:30", "sch1:31", "sch1:32", "sch1:33", "sch1:34", "sch1:35", "sch1:36", "sch1:37", "sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:5", "sch1:6", "sch1:7", "sch1:8", "sch1:9", "sch1:10", "sch1:11", "sch1:12", "sch1:13", "sch1:14", "sch1:15", "sch1:16", "sch1:17", "sch1:18", "sch1:19", "sch1:20", "sch1:21", "sch1:22", "sch1:23", "sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:5", "sch1:6", "sch1:7", "sch1:8", "sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:5", "sch1:6", "sch1:7", "sch1:8", "sch1:9", "sch1:10", "sch1:11", "sch1:12", "sch1:13", "sch1:14", "sch1:15", "sch1:16"] := by decide +kernel
theorem instr_892_dup_subs : duplicateSubPaths instr_892 = [] := by decide +kernel
theorem instr_892_body_gaps : bodySectionGaps instr_892 = [] := by decide +kernel

-- ACT-XIII-2026: Virtual Assets Act, 2026
def instr_893_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/a/iv", .inForce⟩, ⟨"2/a/v", .inForce⟩, ⟨"2/a/vi", .inForce⟩, ⟨"2/a/vii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:Asset-Referenced Token", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"def:PVARA", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"def:DLT", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:Controller", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"def:Customer", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"def:Customer Assets", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"def:Division concerned", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"def:Fiat-Referenced Token", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"def:HQLA", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"def:Inside information", .inForce⟩, ⟨"1/xii", .inForce⟩, ⟨"def:Insiders", .inForce⟩, ⟨"1/xiii", .inForce⟩, ⟨"def:Issuer", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/xiv", .inForce⟩, ⟨"def:Initial Virtual Asset Offering", .inForce⟩, ⟨"1/xv", .inForce⟩, ⟨"def:Key Individual", .inForce⟩, ⟨"1/xv/a", .inForce⟩, ⟨"1/xv/b", .inForce⟩, ⟨"1/xv/c", .inForce⟩, ⟨"1/xv/d", .inForce⟩, ⟨"1/xv/e", .inForce⟩, ⟨"1/xv/f", .inForce⟩, ⟨"1/xv/g", .inForce⟩, ⟨"1/xv/h", .inForce⟩, ⟨"1/xv/i", .inForce⟩, ⟨"1/xv/j", .inForce⟩, ⟨"1/xvi", .inForce⟩, ⟨"def:Licensee", .inForce⟩, ⟨"1/xvii", .inForce⟩, ⟨"1/xvii/a", .inForce⟩, ⟨"1/xvii/b", .inForce⟩, ⟨"1/xvii/c", .inForce⟩, ⟨"1/xviii", .inForce⟩, ⟨"def:Managing Director", .inForce⟩, ⟨"1/xix", .inForce⟩, ⟨"def:Virtual Asset Mining", .inForce⟩, ⟨"1/xx", .inForce⟩, ⟨"def:NFT", .inForce⟩, ⟨"1/xxi", .inForce⟩, ⟨"def:Official or Fiat Currency", .inForce⟩, ⟨"1/xxii", .inForce⟩, ⟨"def:Person", .inForce⟩, ⟨"1/xxiii", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"1/xxiv", .inForce⟩, ⟨"def:Regulations", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"1/xxvi", .inForce⟩, ⟨"def:Segregated Reserve", .inForce⟩, ⟨"1/xxvii", .inForce⟩, ⟨"def:Shariah Advisory Committee", .inForce⟩, ⟨"1/xxviii", .inForce⟩, ⟨"def:Special Court", .inForce⟩, ⟨"1/xxix", .inForce⟩, ⟨"def:Sponsor", .inForce⟩, ⟨"1/xxx", .inForce⟩, ⟨"def:Tribunal", .inForce⟩, ⟨"1/xxxi", .inForce⟩, ⟨"def:Virtual Asset", .inForce⟩, ⟨"1/xxxii", .inForce⟩, ⟨"def:Virtual Asset services", .inForce⟩, ⟨"1/xxxiii", .inForce⟩, ⟨"def:Virtual Asset Service Provider", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"5/g", .inForce⟩, ⟨"5/h", .inForce⟩, ⟨"5/i", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩]
def instr_893_sections_1 : List Section :=
  [⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "64", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, []⟩,
   ⟨"body", "66", .inForce, []⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, []⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, []⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, []⟩,
   ⟨"body", "74", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "9", .inForce, []⟩,
   ⟨"sch1", "10", .inForce, []⟩]
def instr_893_sections : List Section :=
  instr_893_sections_0 ++ (instr_893_sections_1)
def instr_893_defs : List String :=
  ["Asset-Referenced Token", "PVARA", "DLT", "Chairperson", "Controller", "Customer", "Customer Assets", "Division concerned", "Fiat-Referenced Token", "HQLA", "Inside information", "Insiders", "Issuer", "Initial Virtual Asset Offering", "Key Individual", "Licensee", "Managing Director", "Virtual Asset Mining", "NFT", "Official or Fiat Currency", "Person", "Prescribed", "Regulations", "Rules", "Segregated Reserve", "Shariah Advisory Committee", "Special Court", "Sponsor", "Tribunal", "Virtual Asset", "Virtual Asset services", "Virtual Asset Service Provider"]
def instr_893_internalRefs : List InternalRef :=
  [⟨"body:3", "18", "", 17, 2, "body"⟩, ⟨"body:8", "7", "", 6, 11, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:27", "24", "", 23, 4, "body"⟩, ⟨"body:37", "18", "", 17, 2, "body"⟩, ⟨"body:48", "48", "1", 47, 0, "body"⟩, ⟨"body:54", "52", "", 51, 6, "body"⟩, ⟨"body:57", "57", "1", 56, 0, "body"⟩, ⟨"body:58", "58", "1", 57, 0, "body"⟩, ⟨"body:59", "59", "1", 58, 0, "body"⟩, ⟨"body:59", "59", "1", 58, 0, "body"⟩, ⟨"body:59", "59", "2", 58, 6, "body"⟩, ⟨"body:70", "70", "1", 69, 0, "body"⟩]
def instr_893_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XIX-2017", 374), ("body:3", "ACT-VII-2010", 231), ("body:3", "ACT-XXXIII-1956", 617), ("body:3", "ACT-III-2015", 69), ("body:3", "ACT-VII-2010", 231), ("body:3", "ACT-XIX-2017", 374), ("body:5", "ACT-VII-1947", 222), ("body:9", "ACT-VII-2010", 231), ("body:14", "ACT-V-2019-2", 186), ("body:19", "ACT-XIX-2017", 374), ("body:23", "ACT-XIX-2017", 374), ("body:38", "ACT-XIX-2017", 374), ("body:46", "ACT-VII-2010", 231), ("body:46", "ACT-VII-2010", 231), ("body:46", "ACT-VII-2010", 231), ("body:47", "ACT-VII-2010", 231), ("body:50", "ACT-XIX-2017", 374), ("body:54", "ACT-V-1898", 164), ("body:54", "PO-X-1984", 961), ("body:57", "ACT-V-1898", 164), ("body:58", "ACT-V-1898", 164), ("body:64", "ACT-V-1908", 165), ("body:64", "ACT-V-1908", 165), ("body:66", "Income Tax Act, 2001", 962), ("body:69", "ACT-XLV-1860", 399), ("body:74", "Virtual Assets Ordinance, 2025", 962)]
def instr_893_defRefs : List (String × String × Nat) :=
  []
def instr_893 : Instr :=
  { code := "ACT-XIII-2026",
    title := "Virtual Assets Act, 2026",
    year := 2026,
    sections := instr_893_sections,
    defs := instr_893_defs,
    internalRefs := instr_893_internalRefs,
    externalRefs := instr_893_externalRefs,
    defRefs := instr_893_defRefs }
theorem instr_893_missing_sec : internalMissingSectionFaults instr_893 = [] := by decide +kernel
theorem instr_893_omitted_sec : internalOmittedSectionFaults instr_893 = [] := by decide +kernel
theorem instr_893_missing_sub : internalMissingSubFaults instr_893 = [] := by decide +kernel
theorem instr_893_omitted_sub : internalOmittedSubFaults instr_893 = [] := by decide +kernel
theorem instr_893_external : externalFaults statuteIndex statuteIndexTree instr_893 = [("body:66", "Income Tax Act, 2001"), ("body:74", "Virtual Assets Ordinance, 2025")] := by decide +kernel
theorem instr_893_defrefs : defRefFaults instr_893 = [] := by decide +kernel
theorem instr_893_dup_secs : duplicateSectionKeys instr_893 = [] := by decide +kernel
def instr_893_dup_subs_expected_0 : List (String × String) := []
theorem instr_893_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_893_sections_0, [], [], [], []⟩ = instr_893_dup_subs_expected_0 := by decide +kernel
def instr_893_dup_subs_expected_1 : List (String × String) := []
theorem instr_893_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_893_sections_1, [], [], [], []⟩ = instr_893_dup_subs_expected_1 := by decide +kernel
theorem instr_893_dup_subs : duplicateSubPaths instr_893 = instr_893_dup_subs_expected_0 ++ (instr_893_dup_subs_expected_1) := ((splitDupSub instr_893_sections_0 (instr_893_sections_1)).trans (appEq instr_893_dup_subs_0 instr_893_dup_subs_1))
theorem instr_893_body_gaps : bodySectionGaps instr_893 = [] := by decide +kernel

-- ORD-LII-2002: Virtual University Ordinance, 2002
def instr_894_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:affiliated colleges and institutes", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:Controller Examination", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:Educational Institution", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:Executive Council", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:Head", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:Rector", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:Registered graduate", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"def:teaching departments", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"1/w", .inForce⟩, ⟨"def:University Teacher", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/w", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/y", .inForce⟩, ⟨"1/z", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩]⟩]
def instr_894_sections_1 : List Section :=
  [⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"sch1", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"sch1", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch1", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩]
def instr_894_sections : List Section :=
  instr_894_sections_0 ++ (instr_894_sections_1)
def instr_894_defs : List String :=
  ["Academic Council", "affiliated colleges and institutes", "Authority", "Board", "Chairman", "Chancellor", "Commission", "Controller Examination", "Dean", "Director", "Educational Institution", "Executive Council", "Faculty", "Government", "Head", "prescribed", "Principal", "Rector", "Registered graduate", "Registrar", "teaching departments", "University", "University Teacher"]
def instr_894_internalRefs : List InternalRef :=
  [⟨"body:31", "27", "", 26, 14, "body"⟩]
def instr_894_externalRefs : List (String × String × Nat) :=
  [("body:15", "Chartered Accountants Act, 1961", 962)]
def instr_894_defRefs : List (String × String × Nat) :=
  []
def instr_894 : Instr :=
  { code := "ORD-LII-2002",
    title := "Virtual University Ordinance, 2002",
    year := 2002,
    sections := instr_894_sections,
    defs := instr_894_defs,
    internalRefs := instr_894_internalRefs,
    externalRefs := instr_894_externalRefs,
    defRefs := instr_894_defRefs }
theorem instr_894_missing_sec : internalMissingSectionFaults instr_894 = [] := by decide +kernel
theorem instr_894_omitted_sec : internalOmittedSectionFaults instr_894 = [] := by decide +kernel
theorem instr_894_missing_sub : internalMissingSubFaults instr_894 = [] := by decide +kernel
theorem instr_894_omitted_sub : internalOmittedSubFaults instr_894 = [] := by decide +kernel
theorem instr_894_external : externalFaults statuteIndex statuteIndexTree instr_894 = [("body:15", "Chartered Accountants Act, 1961")] := by decide +kernel
theorem instr_894_defrefs : defRefFaults instr_894 = [] := by decide +kernel
theorem instr_894_dup_secs : duplicateSectionKeys instr_894 = [] := by decide +kernel
def instr_894_dup_subs_expected_0 : List (String × String) := []
theorem instr_894_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_894_sections_0, [], [], [], []⟩ = instr_894_dup_subs_expected_0 := by decide +kernel
def instr_894_dup_subs_expected_1 : List (String × String) := []
theorem instr_894_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_894_sections_1, [], [], [], []⟩ = instr_894_dup_subs_expected_1 := by decide +kernel
theorem instr_894_dup_subs : duplicateSubPaths instr_894 = instr_894_dup_subs_expected_0 ++ (instr_894_dup_subs_expected_1) := ((splitDupSub instr_894_sections_0 (instr_894_sections_1)).trans (appEq instr_894_dup_subs_0 instr_894_dup_subs_1))
theorem instr_894_body_gaps : bodySectionGaps instr_894 = [] := by decide +kernel

-- ACT-XXX-2018-2: Voluntary Declaration of Domestic Assets Act, 2018
def instr_895_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:declarant", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:court of law", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:domestic assets", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:holder of public office", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/d/iii", .inForce⟩, ⟨"1/d/iv", .inForce⟩, ⟨"1/d/v", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/d/vi", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"def:Vice Chairman", .inForce⟩, ⟨"1/d/vii", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩]
def instr_895_defs : List String :=
  ["declarant", "court of law", "domestic assets", "holder of public office", "Vice Chairman"]
def instr_895_internalRefs : List InternalRef :=
  [⟨"body:2", "5", "", 4, 4, "body"⟩, ⟨"body:5", "6", "", 5, 0, "body"⟩, ⟨"body:5", "10", "", 9, 1, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "5", "", 4, 4, "body"⟩, ⟨"body:7", "10", "", 9, 1, "body"⟩, ⟨"body:8", "7", "", 6, 1, "body"⟩, ⟨"body:8", "6", "", 5, 0, "body"⟩, ⟨"body:8", "5", "", 4, 4, "body"⟩, ⟨"body:9", "8", "", 7, 2, "body"⟩, ⟨"body:9", "5", "", 4, 4, "body"⟩, ⟨"body:10", "5", "2", 4, 1, "body"⟩, ⟨"body:17", "5", "", 4, 4, "body"⟩, ⟨"body:17", "5", "", 4, 4, "body"⟩, ⟨"body:17", "10", "", 9, 1, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:18", "7", "", 6, 1, "body"⟩, ⟨"body:19", "7", "", 6, 1, "body"⟩]
def instr_895_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXX-2018", 593), ("body:2", "ORD-VII-1970", 764), ("body:2", "ORD-XLIX-2001", 824), ("body:8", "ORD-XLIX-2001", 824), ("body:9", "ORD-XLIX-2001", 824), ("body:17", "ORD-XLIX-2001", 824), ("body:17", "ACT-XXXIV-2017", 625), ("body:17", "ORD-XLIX-2001", 824)]
def instr_895_defRefs : List (String × String × Nat) :=
  []
def instr_895 : Instr :=
  { code := "ACT-XXX-2018-2",
    title := "Voluntary Declaration of Domestic Assets Act, 2018",
    year := 2018,
    sections := instr_895_sections,
    defs := instr_895_defs,
    internalRefs := instr_895_internalRefs,
    externalRefs := instr_895_externalRefs,
    defRefs := instr_895_defRefs }
theorem instr_895_missing_sec : internalMissingSectionFaults instr_895 = [] := by decide +kernel
theorem instr_895_omitted_sec : internalOmittedSectionFaults instr_895 = [] := by decide +kernel
theorem instr_895_missing_sub : internalMissingSubFaults instr_895 = [] := by decide +kernel
theorem instr_895_omitted_sub : internalOmittedSubFaults instr_895 = [] := by decide +kernel
theorem instr_895_external : externalFaults statuteIndex statuteIndexTree instr_895 = [] := by decide +kernel
theorem instr_895_defrefs : defRefFaults instr_895 = [] := by decide +kernel
theorem instr_895_dup_secs : duplicateSectionKeys instr_895 = [] := by decide +kernel
theorem instr_895_dup_subs : duplicateSubPaths instr_895 = [] := by decide +kernel
theorem instr_895_body_gaps : bodySectionGaps instr_895 = [] := by decide +kernel

-- ORD-XLVI-1961: Voluntary Social Welfare Agencies (Registration and Control) Ordinance, 1961
def instr_896_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:agency", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:governing body", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:register", .inForce⟩, ⟨"def:registered", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Registration Authority", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:voluntary social welfare agency", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩]
def instr_896_defs : List String :=
  ["agency", "governing body", "prescribed", "register", "registered", "Registration Authority", "voluntary social welfare agency"]
def instr_896_internalRefs : List InternalRef :=
  [⟨"body:2", "19", "", 18, 0, "body"⟩, ⟨"body:2", "4", "", 3, 4, "body"⟩, ⟨"body:4", "4", "3", 3, 2, "body"⟩, ⟨"body:5", "4", "3", 3, 2, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "3", 8, 2, "body"⟩, ⟨"body:12", "12", "1/b", 11, 2, "body"⟩]
def instr_896_externalRefs : List (String × String × Nat) :=
  []
def instr_896_defRefs : List (String × String × Nat) :=
  []
def instr_896 : Instr :=
  { code := "ORD-XLVI-1961",
    title := "Voluntary Social Welfare Agencies (Registration and Control) Ordinance, 1961",
    year := 1961,
    sections := instr_896_sections,
    defs := instr_896_defs,
    internalRefs := instr_896_internalRefs,
    externalRefs := instr_896_externalRefs,
    defRefs := instr_896_defRefs }
theorem instr_896_missing_sec : internalMissingSectionFaults instr_896 = [] := by decide +kernel
theorem instr_896_omitted_sec : internalOmittedSectionFaults instr_896 = [] := by decide +kernel
theorem instr_896_missing_sub : internalMissingSubFaults instr_896 = [] := by decide +kernel
theorem instr_896_omitted_sub : internalOmittedSubFaults instr_896 = [] := by decide +kernel
theorem instr_896_external : externalFaults statuteIndex statuteIndexTree instr_896 = [] := by decide +kernel
theorem instr_896_defrefs : defRefFaults instr_896 = [] := by decide +kernel
theorem instr_896_dup_secs : duplicateSectionKeys instr_896 = [] := by decide +kernel
theorem instr_896_dup_subs : duplicateSubPaths instr_896 = [] := by decide +kernel
theorem instr_896_body_gaps : bodySectionGaps instr_896 = [] := by decide +kernel

-- ACT-XXIII-1943: War Injuries (Compensation Insurance) Act, 1943
def instr_897_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:employer", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:the Fund", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:partial disablement", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:prescribe", .inForce⟩, ⟨"ff", .inForce⟩, ⟨"def:termination of hostilities", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:total disablement", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Scheme", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:wages", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:workman", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"5/g", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩]
def instr_897_defs : List String :=
  ["employer", "the Fund", "partial disablement", "prescribe", "termination of hostilities", "total disablement", "Scheme", "wages", "workman"]
def instr_897_internalRefs : List InternalRef :=
  [⟨"body:2", "11", "", 10, 5, "body"⟩, ⟨"body:2", "20", "", 19, 8, "body"⟩, ⟨"body:2", "7", "1", 6, 0, "body"⟩, ⟨"body:2", "6", "", 5, 6, "body"⟩, ⟨"body:3", "9", "1", 8, 0, "body"⟩, ⟨"body:3", "12", "2", 11, 1, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:7", "11", "2", 10, 2, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:11", "17", "", 16, 0, "body"⟩, ⟨"body:12", "8", "", 7, 0, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:14", "9", "2", 8, 1, "body"⟩, ⟨"body:14", "14", "2", 13, 1, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:15", "9", "1", 8, 0, "body"⟩, ⟨"body:17", "9", "2", 8, 1, "body"⟩, ⟨"body:18", "8", "", 7, 0, "body"⟩, ⟨"body:20", "7", "2", 6, 1, "body"⟩, ⟨"body:20", "7", "5/g", 6, 11, "body"⟩, ⟨"body:20", "7", "5", 6, 4, "body"⟩, ⟨"body:20", "11", "4", 10, 4, "body"⟩, ⟨"body:20", "14", "3", 13, 2, "body"⟩]
def instr_897_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-VIII-1923", 244), ("body:2", "ORD-VII-1941", 761), ("body:2", "ORD-VII-1941", 761), ("body:2", "ACT-VIII-1923", 244), ("body:2", "ACT-VIII-1923", 244), ("body:3", "ORD-VII-1941", 761), ("body:4", "ORD-VII-1941", 761), ("body:5", "ACT-VIII-1923", 244), ("body:5", "ACT-VIII-1923", 244), ("body:5", "ORD-VII-1941", 761), ("body:5", "ORD-VII-1941", 761), ("body:5", "ACT-VIII-1923", 244), ("body:5", "ORD-VII-1941", 761), ("body:5", "ACT-VIII-1923", 244), ("body:6", "ACT-LIII-1952", 129), ("body:6", "ACT-XXV-1934", 550), ("body:6", "ACT-IV-1923", 82), ("body:7", "ORD-VII-1941", 761), ("body:7", "ORD-VII-1941", 761), ("body:11", "ACT-V-1898", 164), ("body:20", "Omitted by the War Injuries (Compensation Insurance) (Amdt.) Ordinance, 1965", 962)]
def instr_897_defRefs : List (String × String × Nat) :=
  []
def instr_897 : Instr :=
  { code := "ACT-XXIII-1943",
    title := "War Injuries (Compensation Insurance) Act, 1943",
    year := 1943,
    sections := instr_897_sections,
    defs := instr_897_defs,
    internalRefs := instr_897_internalRefs,
    externalRefs := instr_897_externalRefs,
    defRefs := instr_897_defRefs }
theorem instr_897_missing_sec : internalMissingSectionFaults instr_897 = [] := by decide +kernel
theorem instr_897_omitted_sec : internalOmittedSectionFaults instr_897 = [] := by decide +kernel
theorem instr_897_missing_sub : internalMissingSubFaults instr_897 = [] := by decide +kernel
theorem instr_897_omitted_sub : internalOmittedSubFaults instr_897 = [] := by decide +kernel
theorem instr_897_external : externalFaults statuteIndex statuteIndexTree instr_897 = [("body:20", "Omitted by the War Injuries (Compensation Insurance) (Amdt.) Ordinance, 1965")] := by decide +kernel
theorem instr_897_defrefs : defRefFaults instr_897 = [] := by decide +kernel
theorem instr_897_dup_secs : duplicateSectionKeys instr_897 = [] := by decide +kernel
theorem instr_897_dup_subs : duplicateSubPaths instr_897 = [] := by decide +kernel
theorem instr_897_body_gaps : bodySectionGaps instr_897 = [] := by decide +kernel

-- ORD-VII-1941: War Injuries Ordinance, 1941
def instr_898_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:civil defence organization", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:continuance of hostilities", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:gainfully occupied person", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:scheme", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:war injury", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/a/i", .inForce⟩, ⟨"6/a/ii", .inForce⟩, ⟨"6/a/iii", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "5A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩]
def instr_898_defs : List String :=
  ["civil defence organization", "continuance of hostilities", "gainfully occupied person", "scheme", "war injury"]
def instr_898_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "2/b", 2, 5, "body"⟩, ⟨"body:5A", "3", "1", 2, 0, "body"⟩]
def instr_898_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-VIII-1923", 244)]
def instr_898_defRefs : List (String × String × Nat) :=
  []
def instr_898 : Instr :=
  { code := "ORD-VII-1941",
    title := "War Injuries Ordinance, 1941",
    year := 1941,
    sections := instr_898_sections,
    defs := instr_898_defs,
    internalRefs := instr_898_internalRefs,
    externalRefs := instr_898_externalRefs,
    defRefs := instr_898_defRefs }
theorem instr_898_missing_sec : internalMissingSectionFaults instr_898 = [] := by decide +kernel
theorem instr_898_omitted_sec : internalOmittedSectionFaults instr_898 = [] := by decide +kernel
theorem instr_898_missing_sub : internalMissingSubFaults instr_898 = [] := by decide +kernel
theorem instr_898_omitted_sub : internalOmittedSubFaults instr_898 = [] := by decide +kernel
theorem instr_898_external : externalFaults statuteIndex statuteIndexTree instr_898 = [] := by decide +kernel
theorem instr_898_defrefs : defRefFaults instr_898 = [] := by decide +kernel
theorem instr_898_dup_secs : duplicateSectionKeys instr_898 = [] := by decide +kernel
theorem instr_898_dup_subs : duplicateSubPaths instr_898 = [] := by decide +kernel
theorem instr_898_body_gaps : bodySectionGaps instr_898 = [] := by decide +kernel

-- ORD-XXXII-1971: War Risks Insurance Ordinance, 1971
def instr_899_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:building", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:company", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:factory", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:factory buildings", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:goods", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:goods in transit", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"def:goods vehicle", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:Scheme", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:war risks", .inForce⟩, ⟨"1/p/i", .inForce⟩, ⟨"1/p/ii", .inForce⟩, ⟨"1/p/iii", .inForce⟩, ⟨"1/p/iv", .inForce⟩, ⟨"1/p/v", .inForce⟩, ⟨"1/p/vi", .inForce⟩, ⟨"1/p/vii", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .omitted, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16A", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩]
def instr_899_defs : List String :=
  ["building", "company", "factory", "factory buildings", "Fund", "goods", "goods in transit", "goods vehicle", "prescribed", "Scheme", "war risks"]
def instr_899_internalRefs : List InternalRef :=
  [⟨"body:2", "16", "", 15, 5, "body"⟩, ⟨"body:2", "15", "", 14, 6, "body"⟩, ⟨"body:2", "4", "", 3, 7, "body"⟩, ⟨"body:2", "2", "1/p/i", 1, 33, "body"⟩, ⟨"body:2", "2", "1/p/ii", 1, 34, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:8", "2", "h/ii", 1, 40, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:9", "9", "2", 8, 2, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:12", "9", "", 8, 3, "body"⟩, ⟨"body:12", "10", "", 9, 0, "body"⟩, ⟨"body:13", "8", "", 7, 4, "body"⟩, ⟨"body:13", "9", "", 8, 3, "body"⟩, ⟨"body:13", "10", "", 9, 0, "body"⟩, ⟨"body:13", "8", "", 7, 4, "body"⟩, ⟨"body:13", "9", "", 8, 3, "body"⟩, ⟨"body:13", "10", "", 9, 0, "body"⟩, ⟨"body:15", "17", "", 17, 0, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:16", "16", "1/a", 15, 1, "body"⟩, ⟨"body:18", "18", "1", 18, 0, "body"⟩, ⟨"body:18", "18", "1", 18, 0, "body"⟩, ⟨"body:19", "19", "1", 19, 0, "body"⟩, ⟨"body:20", "13", "", 12, 1, "body"⟩]
def instr_899_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Act, 1913", 962), ("body:2", "ACT-IV-1923", 82), ("body:16", "ACT-IV-1923", 82), ("body:16", "ACT-IV-1923", 82)]
def instr_899_defRefs : List (String × String × Nat) :=
  []
def instr_899 : Instr :=
  { code := "ORD-XXXII-1971",
    title := "War Risks Insurance Ordinance, 1971",
    year := 1971,
    sections := instr_899_sections,
    defs := instr_899_defs,
    internalRefs := instr_899_internalRefs,
    externalRefs := instr_899_externalRefs,
    defRefs := instr_899_defRefs }
theorem instr_899_missing_sec : internalMissingSectionFaults instr_899 = [] := by decide +kernel
theorem instr_899_omitted_sec : internalOmittedSectionFaults instr_899 = [] := by decide +kernel
theorem instr_899_missing_sub : internalMissingSubFaults instr_899 = [("body:8", "2", "h/ii")] := by decide +kernel
theorem instr_899_omitted_sub : internalOmittedSubFaults instr_899 = [] := by decide +kernel
theorem instr_899_external : externalFaults statuteIndex statuteIndexTree instr_899 = [("body:2", "Companies Act, 1913")] := by decide +kernel
theorem instr_899_defrefs : defRefFaults instr_899 = [] := by decide +kernel
theorem instr_899_dup_secs : duplicateSectionKeys instr_899 = [] := by decide +kernel
theorem instr_899_dup_subs : duplicateSubPaths instr_899 = [("body:2", "a"), ("body:2", "b")] := by decide +kernel
theorem instr_899_body_gaps : bodySectionGaps instr_899 = [] := by decide +kernel

-- ACT-XXIII-1863: Waste Lands (Claims) Act, 1863
def instr_900_sections : List Section :=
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
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "23A", .inForce, []⟩,
   ⟨"body", "24", .repealed, []⟩]
def instr_900_defs : List String :=
  []
def instr_900_internalRefs : List InternalRef :=
  [⟨"body:4", "6", "", 5, 0, "body"⟩, ⟨"body:10", "5", "", 4, 0, "body"⟩, ⟨"body:10", "6", "", 5, 0, "body"⟩, ⟨"body:10", "6", "", 5, 0, "body"⟩, ⟨"body:18", "1", "", 0, 0, "body"⟩, ⟨"body:22", "19", "", 18, 0, "body"⟩, ⟨"body:23A", "6", "", 5, 0, "body"⟩, ⟨"body:23A", "10", "", 9, 0, "body"⟩, ⟨"body:23A", "22", "", 21, 0, "body"⟩, ⟨"body:23A", "23", "", 22, 0, "body"⟩]
def instr_900_externalRefs : List (String × String × Nat) :=
  [("body:11", "ACT-V-1908", 165)]
def instr_900_defRefs : List (String × String × Nat) :=
  []
def instr_900 : Instr :=
  { code := "ACT-XXIII-1863",
    title := "Waste Lands (Claims) Act, 1863",
    year := 1863,
    sections := instr_900_sections,
    defs := instr_900_defs,
    internalRefs := instr_900_internalRefs,
    externalRefs := instr_900_externalRefs,
    defRefs := instr_900_defRefs }
theorem instr_900_missing_sec : internalMissingSectionFaults instr_900 = [] := by decide +kernel
theorem instr_900_omitted_sec : internalOmittedSectionFaults instr_900 = [] := by decide +kernel
theorem instr_900_missing_sub : internalMissingSubFaults instr_900 = [] := by decide +kernel
theorem instr_900_omitted_sub : internalOmittedSubFaults instr_900 = [] := by decide +kernel
theorem instr_900_external : externalFaults statuteIndex statuteIndexTree instr_900 = [] := by decide +kernel
theorem instr_900_defrefs : defRefFaults instr_900 = [] := by decide +kernel
theorem instr_900_dup_secs : duplicateSectionKeys instr_900 = [] := by decide +kernel
theorem instr_900_dup_subs : duplicateSubPaths instr_900 = [] := by decide +kernel
theorem instr_900_body_gaps : bodySectionGaps instr_900 = [] := by decide +kernel

-- ACT-V-1967: Weights and Measures (International System) Act, 1967
def instr_901_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:ampere", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:Assistant Controller", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:candela", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:commercial weight or measure", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:Controller", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:Deputy Controller", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:First General Conference of Weights and Measures", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:Inspector", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:International Bureau of Weights and Measures", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:kilogram", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"def:measuring instrument", .inForce⟩, ⟨"13", .inForce⟩, ⟨"def:metre", .inForce⟩, ⟨"def:mole", .inForce⟩, ⟨"14", .inForce⟩, ⟨"def:normal atmospheric pressure", .inForce⟩, ⟨"15", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"16", .inForce⟩, ⟨"def:reference standards", .inForce⟩, ⟨"17", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"18", .inForce⟩, ⟨"def:second", .inForce⟩, ⟨"19", .inForce⟩, ⟨"def:secondary standard", .inForce⟩, ⟨"20", .inForce⟩, ⟨"def:stamping", .inForce⟩, ⟨"def:standard instrument", .inForce⟩, ⟨"21", .inForce⟩, ⟨"def:standard measure", .inForce⟩, ⟨"22", .inForce⟩, ⟨"def:standard weight", .inForce⟩, ⟨"23", .inForce⟩, ⟨"24", .inForce⟩, ⟨"25", .inForce⟩, ⟨"def:weighing instrument", .inForce⟩, ⟨"def:working instrument", .inForce⟩, ⟨"26", .inForce⟩, ⟨"def:working standard", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .omitted, []⟩,
   ⟨"body", "18", .omitted, []⟩,
   ⟨"body", "19", .omitted, []⟩,
   ⟨"body", "20", .omitted, []⟩,
   ⟨"body", "21", .omitted, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .omitted, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .omitted, []⟩,
   ⟨"body", "26", .omitted, []⟩,
   ⟨"body", "27", .omitted, []⟩,
   ⟨"body", "28", .omitted, []⟩,
   ⟨"body", "29", .omitted, []⟩,
   ⟨"body", "30", .omitted, []⟩,
   ⟨"body", "31", .omitted, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .omitted, []⟩,
   ⟨"body", "34", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "35", .omitted, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .omitted, []⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch2", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch2", "partI/1", .inForce, []⟩,
   ⟨"sch2", "partI/2", .inForce, []⟩,
   ⟨"sch2", "partII", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch2", "partII/1", .inForce, []⟩,
   ⟨"sch2", "partII/2", .inForce, []⟩,
   ⟨"sch2", "partII/3", .inForce, []⟩,
   ⟨"sch2", "partII/4", .inForce, []⟩,
   ⟨"sch2", "partII/5", .inForce, []⟩,
   ⟨"sch2", "partII/6", .inForce, []⟩]
def instr_901_defs : List String :=
  ["ampere", "Assistant Controller", "candela", "commercial weight or measure", "Controller", "Deputy Controller", "First General Conference of Weights and Measures", "Inspector", "International Bureau of Weights and Measures", "kilogram", "measuring instrument", "metre", "mole", "normal atmospheric pressure", "prescribed", "reference standards", "rules", "second", "secondary standard", "stamping", "standard instrument", "standard measure", "standard weight", "weighing instrument", "working instrument", "working standard"]
def instr_901_internalRefs : List InternalRef :=
  [⟨"body:2", "14", "", 14, 5, "body"⟩, ⟨"body:2", "14", "", 14, 5, "body"⟩, ⟨"body:2", "14", "", 14, 5, "body"⟩, ⟨"body:2", "14", "", 14, 5, "body"⟩, ⟨"body:2", "10", "", 9, 2, "body"⟩, ⟨"body:2", "11", "", 10, 2, "body"⟩, ⟨"body:2", "13", "", 12, 2, "body"⟩, ⟨"body:2", "8", "1", 7, 0, "body"⟩, ⟨"body:2", "8", "1", 7, 0, "body"⟩, ⟨"body:2", "13A", "", 13, 3, "body"⟩, ⟨"body:2", "12", "", 11, 3, "body"⟩, ⟨"body:8", "5", "", 4, 7, "body"⟩, ⟨"body:8", "7", "", 6, 1, "body"⟩, ⟨"body:8", "5", "1", 4, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "2", 8, 1, "body"⟩, ⟨"body:10", "8", "1", 7, 0, "body"⟩, ⟨"body:16", "16", "1", 16, 0, "body"⟩, ⟨"body:22", "22", "2", 22, 1, "body"⟩, ⟨"body:22", "22", "1", 22, 0, "body"⟩, ⟨"body:24", "24", "1", 24, 0, "body"⟩, ⟨"body:34", "11", "", 10, 2, "body"⟩, ⟨"body:34", "12", "", 11, 3, "body"⟩, ⟨"body:39", "39", "1", 39, 0, "body"⟩, ⟨"body:39", "39", "1", 39, 0, "body"⟩, ⟨"body:40", "39", "", 39, 3, "body"⟩, ⟨"body:42", "42", "1", 42, 0, "body"⟩, ⟨"body:42", "42", "2", 42, 1, "body"⟩]
def instr_901_externalRefs : List (String × String × Nat) :=
  [("body:9", "ACT-IX-1939", 110), ("body:14", "ACT-XLV-1860", 399), ("sch2:partI/1", "ACT-II-1889", 24), ("sch2:partI/2", "ACT-IX-1939", 110), ("sch2:partII/1", "Weights and Measures of Capacity Act, 1871", 962), ("sch2:partII/2", "Sind Weights and Measures Act, 1932", 962), ("sch2:partII/3", "Bombay Weights and Measures Act, 1932", 962), ("sch2:partII/4", "Punjab Weights and Measures Act, 1941", 962), ("sch2:partII/5", "Bahawalpur State Weights and Measures Act, 1946", 962), ("sch2:partII/6", "NorthWest Frontier Weights and Measures Act, 1947", 962)]
def instr_901_defRefs : List (String × String × Nat) :=
  []
def instr_901 : Instr :=
  { code := "ACT-V-1967",
    title := "Weights and Measures (International System) Act, 1967",
    year := 1967,
    sections := instr_901_sections,
    defs := instr_901_defs,
    internalRefs := instr_901_internalRefs,
    externalRefs := instr_901_externalRefs,
    defRefs := instr_901_defRefs }
theorem instr_901_missing_sec : internalMissingSectionFaults instr_901 = [] := by decide +kernel
theorem instr_901_omitted_sec : internalOmittedSectionFaults instr_901 = [] := by decide +kernel
theorem instr_901_missing_sub : internalMissingSubFaults instr_901 = [] := by decide +kernel
theorem instr_901_omitted_sub : internalOmittedSubFaults instr_901 = [] := by decide +kernel
theorem instr_901_external : externalFaults statuteIndex statuteIndexTree instr_901 = [("sch2:partII/1", "Weights and Measures of Capacity Act, 1871"), ("sch2:partII/2", "Sind Weights and Measures Act, 1932"), ("sch2:partII/3", "Bombay Weights and Measures Act, 1932"), ("sch2:partII/4", "Punjab Weights and Measures Act, 1941"), ("sch2:partII/5", "Bahawalpur State Weights and Measures Act, 1946"), ("sch2:partII/6", "NorthWest Frontier Weights and Measures Act, 1947")] := by decide +kernel
theorem instr_901_defrefs : defRefFaults instr_901 = [] := by decide +kernel
theorem instr_901_dup_secs : duplicateSectionKeys instr_901 = [] := by decide +kernel
theorem instr_901_dup_subs : duplicateSubPaths instr_901 = [] := by decide +kernel
theorem instr_901_body_gaps : bodySectionGaps instr_901 = [] := by decide +kernel

-- ORD-VII-1959: West Pakistan Agricultural Bank (Recovery of Dues) Ordinance, 1959
def instr_902_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_902_defs : List String :=
  []
def instr_902_internalRefs : List InternalRef :=
  []
def instr_902_externalRefs : List (String × String × Nat) :=
  [("body:2", "Agricultural Bank Act, 1957", 962)]
def instr_902_defRefs : List (String × String × Nat) :=
  []
def instr_902 : Instr :=
  { code := "ORD-VII-1959",
    title := "West Pakistan Agricultural Bank (Recovery of Dues) Ordinance, 1959",
    year := 1959,
    sections := instr_902_sections,
    defs := instr_902_defs,
    internalRefs := instr_902_internalRefs,
    externalRefs := instr_902_externalRefs,
    defRefs := instr_902_defRefs }
theorem instr_902_missing_sec : internalMissingSectionFaults instr_902 = [] := by decide +kernel
theorem instr_902_omitted_sec : internalOmittedSectionFaults instr_902 = [] := by decide +kernel
theorem instr_902_missing_sub : internalMissingSubFaults instr_902 = [] := by decide +kernel
theorem instr_902_omitted_sub : internalOmittedSubFaults instr_902 = [] := by decide +kernel
theorem instr_902_external : externalFaults statuteIndex statuteIndexTree instr_902 = [("body:2", "Agricultural Bank Act, 1957")] := by decide +kernel
theorem instr_902_defrefs : defRefFaults instr_902 = [] := by decide +kernel
theorem instr_902_dup_secs : duplicateSectionKeys instr_902 = [] := by decide +kernel
theorem instr_902_dup_subs : duplicateSubPaths instr_902 = [] := by decide +kernel
theorem instr_902_body_gaps : bodySectionGaps instr_902 = [] := by decide +kernel

-- ACT-XVIII-1958: West Pakistan Agricultural Development Finance Corporation (Recovery of Arrears) Act, 1958
def instr_903_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩]
def instr_903_defs : List String :=
  []
def instr_903_internalRefs : List InternalRef :=
  []
def instr_903_externalRefs : List (String × String × Nat) :=
  [("body:2", "Agricultural Development Finance Corporation Act, 1952", 962)]
def instr_903_defRefs : List (String × String × Nat) :=
  []
def instr_903 : Instr :=
  { code := "ACT-XVIII-1958",
    title := "West Pakistan Agricultural Development Finance Corporation (Recovery of Arrears) Act, 1958",
    year := 1958,
    sections := instr_903_sections,
    defs := instr_903_defs,
    internalRefs := instr_903_internalRefs,
    externalRefs := instr_903_externalRefs,
    defRefs := instr_903_defRefs }
theorem instr_903_missing_sec : internalMissingSectionFaults instr_903 = [] := by decide +kernel
theorem instr_903_omitted_sec : internalOmittedSectionFaults instr_903 = [] := by decide +kernel
theorem instr_903_missing_sub : internalMissingSubFaults instr_903 = [] := by decide +kernel
theorem instr_903_omitted_sub : internalOmittedSubFaults instr_903 = [] := by decide +kernel
theorem instr_903_external : externalFaults statuteIndex statuteIndexTree instr_903 = [("body:2", "Agricultural Development Finance Corporation Act, 1952")] := by decide +kernel
theorem instr_903_defrefs : defRefFaults instr_903 = [] := by decide +kernel
theorem instr_903_dup_secs : duplicateSectionKeys instr_903 = [] := by decide +kernel
theorem instr_903_dup_subs : duplicateSubPaths instr_903 = [] := by decide +kernel
theorem instr_903_body_gaps : bodySectionGaps instr_903 = [] := by decide +kernel

-- ORD-XXVIII-1959: West Pakistan Agricultural Pests Ordinance, 1959
def instr_904_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:affected area", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:agricultural pest", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:crops", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:infested crop", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Inspector", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:occupier", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:preventive measures", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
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
   ⟨"sch1", "26", .inForce, []⟩]
def instr_904_defs : List String :=
  ["affected area", "agricultural pest", "crops", "Government", "infested crop", "Inspector", "occupier", "preventive measures", "prescribed"]
def instr_904_internalRefs : List InternalRef :=
  [⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "3", 6, 2, "body"⟩, ⟨"body:8", "7", "1", 6, 0, "body"⟩, ⟨"body:10", "3", "", 2, 2, "body"⟩, ⟨"body:10", "4", "", 3, 0, "body"⟩, ⟨"body:10", "3", "", 2, 2, "body"⟩, ⟨"body:10", "4", "", 3, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:15", "6", "", 5, 3, "body"⟩]
def instr_904_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-XLV-1860", 399), ("body:16", "North-West Frontier Province Sugarcane (Protection against Pyrilla Pest) Act, 1950", 962), ("body:16", "Sind Boll Worm Act, 1947", 962), ("body:16", "North-West Frontier Province Fruit-Fly (Preventive Measures) Act, 1950", 962)]
def instr_904_defRefs : List (String × String × Nat) :=
  []
def instr_904 : Instr :=
  { code := "ORD-XXVIII-1959",
    title := "West Pakistan Agricultural Pests Ordinance, 1959",
    year := 1959,
    sections := instr_904_sections,
    defs := instr_904_defs,
    internalRefs := instr_904_internalRefs,
    externalRefs := instr_904_externalRefs,
    defRefs := instr_904_defRefs }
theorem instr_904_missing_sec : internalMissingSectionFaults instr_904 = [] := by decide +kernel
theorem instr_904_omitted_sec : internalOmittedSectionFaults instr_904 = [] := by decide +kernel
theorem instr_904_missing_sub : internalMissingSubFaults instr_904 = [] := by decide +kernel
theorem instr_904_omitted_sub : internalOmittedSubFaults instr_904 = [] := by decide +kernel
theorem instr_904_external : externalFaults statuteIndex statuteIndexTree instr_904 = [("body:16", "North-West Frontier Province Sugarcane (Protection against Pyrilla Pest) Act, 1950"), ("body:16", "Sind Boll Worm Act, 1947"), ("body:16", "North-West Frontier Province Fruit-Fly (Preventive Measures) Act, 1950")] := by decide +kernel
theorem instr_904_defrefs : defRefFaults instr_904 = [] := by decide +kernel
theorem instr_904_dup_secs : duplicateSectionKeys instr_904 = [] := by decide +kernel
theorem instr_904_dup_subs : duplicateSubPaths instr_904 = [] := by decide +kernel
theorem instr_904_body_gaps : bodySectionGaps instr_904 = [] := by decide +kernel

-- ACT-XVII-1958: West Pakistan Agriculturists' Loans Act, 1958
def instr_905_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_905_defs : List String :=
  []
def instr_905_internalRefs : List InternalRef :=
  []
def instr_905_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-XII-1884", 302), ("body:5", "Agriculturists' Loans (Punjab Amendment) Act, 1951", 962), ("body:5", "Agriculturists' Loans (Punjab Amendment) Act, 1955", 962), ("body:5", "Agriculturists' Loans (Sind Amendment) Act, 1941", 962), ("body:5", "Khairpur State Agriculturists' Loans Act, 1952", 962), ("body:5", "West Pakistan Agriculturists' Loans Ordinance, 1958", 962)]
def instr_905_defRefs : List (String × String × Nat) :=
  []
def instr_905 : Instr :=
  { code := "ACT-XVII-1958",
    title := "West Pakistan Agriculturists' Loans Act, 1958",
    year := 1958,
    sections := instr_905_sections,
    defs := instr_905_defs,
    internalRefs := instr_905_internalRefs,
    externalRefs := instr_905_externalRefs,
    defRefs := instr_905_defRefs }
theorem instr_905_missing_sec : internalMissingSectionFaults instr_905 = [] := by decide +kernel
theorem instr_905_omitted_sec : internalOmittedSectionFaults instr_905 = [] := by decide +kernel
theorem instr_905_missing_sub : internalMissingSubFaults instr_905 = [] := by decide +kernel
theorem instr_905_omitted_sub : internalOmittedSubFaults instr_905 = [] := by decide +kernel
theorem instr_905_external : externalFaults statuteIndex statuteIndexTree instr_905 = [("body:5", "Agriculturists' Loans (Punjab Amendment) Act, 1951"), ("body:5", "Agriculturists' Loans (Punjab Amendment) Act, 1955"), ("body:5", "Agriculturists' Loans (Sind Amendment) Act, 1941"), ("body:5", "Khairpur State Agriculturists' Loans Act, 1952"), ("body:5", "West Pakistan Agriculturists' Loans Ordinance, 1958")] := by decide +kernel
theorem instr_905_defrefs : defRefFaults instr_905 = [] := by decide +kernel
theorem instr_905_dup_secs : duplicateSectionKeys instr_905 = [] := by decide +kernel
theorem instr_905_dup_subs : duplicateSubPaths instr_905 = [] := by decide +kernel
theorem instr_905_body_gaps : bodySectionGaps instr_905 = [] := by decide +kernel

-- PK-1965-WEST-PAKISTAN-AND-CONTROL-OF-LOUDSPEAKERS-SOUND-AMPLIFIERS-1965: West Pakistan and Control of Loudspeakers sound Amplifiers, 1965
def instr_906_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩]
def instr_906_defs : List String :=
  []
def instr_906_internalRefs : List InternalRef :=
  [⟨"body:3", "2", "", 1, 10, "body"⟩]
def instr_906_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-V-1898", 164)]
def instr_906_defRefs : List (String × String × Nat) :=
  []
def instr_906 : Instr :=
  { code := "PK-1965-WEST-PAKISTAN-AND-CONTROL-OF-LOUDSPEAKERS-SOUND-AMPLIFIERS-1965",
    title := "West Pakistan and Control of Loudspeakers sound Amplifiers, 1965",
    year := 1965,
    sections := instr_906_sections,
    defs := instr_906_defs,
    internalRefs := instr_906_internalRefs,
    externalRefs := instr_906_externalRefs,
    defRefs := instr_906_defRefs }
theorem instr_906_missing_sec : internalMissingSectionFaults instr_906 = [] := by decide +kernel
theorem instr_906_omitted_sec : internalOmittedSectionFaults instr_906 = [] := by decide +kernel
theorem instr_906_missing_sub : internalMissingSubFaults instr_906 = [] := by decide +kernel
theorem instr_906_omitted_sub : internalOmittedSubFaults instr_906 = [] := by decide +kernel
theorem instr_906_external : externalFaults statuteIndex statuteIndexTree instr_906 = [] := by decide +kernel
theorem instr_906_defrefs : defRefFaults instr_906 = [] := by decide +kernel
theorem instr_906_dup_secs : duplicateSectionKeys instr_906 = [] := by decide +kernel
theorem instr_906_dup_subs : duplicateSubPaths instr_906 = [] := by decide +kernel
theorem instr_906_body_gaps : bodySectionGaps instr_906 = [] := by decide +kernel

-- ACT-III-1963: West Pakistan Animals Slaughter Control Act, 1963
def instr_907_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:animal", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:carcass", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:cull", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:local authority", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:slaughter", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:slaughter-house", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:stock yard", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:area", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:useful animal", .inForce⟩, ⟨"k/i", .inForce⟩, ⟨"k/ii", .inForce⟩, ⟨"k/iii", .inForce⟩, ⟨"k/iv", .inForce⟩, ⟨"k/v", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Veterinary Officer", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"ii", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩]
def instr_907_defs : List String :=
  ["animal", "carcass", "cull", "Government", "local authority", "prescribed", "slaughter", "slaughter-house", "stock yard", "area", "useful animal", "Veterinary Officer"]
def instr_907_internalRefs : List InternalRef :=
  [⟨"body:8", "3", "2/c", 2, 4, "body"⟩, ⟨"body:8", "3", "2/c", 2, 4, "body"⟩]
def instr_907_externalRefs : List (String × String × Nat) :=
  [("body:2", "Electoral College Act, 1964", 962), ("body:2", "ACT-II-1924", 30), ("body:10", "ACT-V-1898", 164), ("body:12", "Karachi Cattle Slaughter Control Act, 1950", 962)]
def instr_907_defRefs : List (String × String × Nat) :=
  []
def instr_907 : Instr :=
  { code := "ACT-III-1963",
    title := "West Pakistan Animals Slaughter Control Act, 1963",
    year := 1963,
    sections := instr_907_sections,
    defs := instr_907_defs,
    internalRefs := instr_907_internalRefs,
    externalRefs := instr_907_externalRefs,
    defRefs := instr_907_defRefs }
theorem instr_907_missing_sec : internalMissingSectionFaults instr_907 = [] := by decide +kernel
theorem instr_907_omitted_sec : internalOmittedSectionFaults instr_907 = [] := by decide +kernel
theorem instr_907_missing_sub : internalMissingSubFaults instr_907 = [] := by decide +kernel
theorem instr_907_omitted_sub : internalOmittedSubFaults instr_907 = [] := by decide +kernel
theorem instr_907_external : externalFaults statuteIndex statuteIndexTree instr_907 = [("body:2", "Electoral College Act, 1964"), ("body:12", "Karachi Cattle Slaughter Control Act, 1950")] := by decide +kernel
theorem instr_907_defrefs : defRefFaults instr_907 = [] := by decide +kernel
theorem instr_907_dup_secs : duplicateSectionKeys instr_907 = [] := by decide +kernel
theorem instr_907_dup_subs : duplicateSubPaths instr_907 = [] := by decide +kernel
theorem instr_907_body_gaps : bodySectionGaps instr_907 = [] := by decide +kernel

-- ORD-XX-1961: West Pakistan Anti-Corruption Establishment Ordinance, 1961
def instr_908_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Establishment", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Public servant", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Schedule", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩]
def instr_908_defs : List String :=
  ["Establishment", "Director", "Government", "Public servant", "Schedule"]
def instr_908_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 6, "body"⟩, ⟨"body:2", "4", "", 3, 3, "body"⟩]
def instr_908_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 399), ("body:3", "Pakistan Special Police Establishment Ordinance, 1948", 962), ("body:3", "ACT-V-1898", 164), ("body:3", "ACT-V-1898", 164), ("body:7", "Sind Prevention of Bribery and Corruption Act, 1950", 962)]
def instr_908_defRefs : List (String × String × Nat) :=
  []
def instr_908 : Instr :=
  { code := "ORD-XX-1961",
    title := "West Pakistan Anti-Corruption Establishment Ordinance, 1961",
    year := 1961,
    sections := instr_908_sections,
    defs := instr_908_defs,
    internalRefs := instr_908_internalRefs,
    externalRefs := instr_908_externalRefs,
    defRefs := instr_908_defRefs }
theorem instr_908_missing_sec : internalMissingSectionFaults instr_908 = [] := by decide +kernel
theorem instr_908_omitted_sec : internalOmittedSectionFaults instr_908 = [] := by decide +kernel
theorem instr_908_missing_sub : internalMissingSubFaults instr_908 = [] := by decide +kernel
theorem instr_908_omitted_sub : internalOmittedSubFaults instr_908 = [] := by decide +kernel
theorem instr_908_external : externalFaults statuteIndex statuteIndexTree instr_908 = [("body:3", "Pakistan Special Police Establishment Ordinance, 1948"), ("body:7", "Sind Prevention of Bribery and Corruption Act, 1950")] := by decide +kernel
theorem instr_908_defrefs : defRefFaults instr_908 = [] := by decide +kernel
theorem instr_908_dup_secs : duplicateSectionKeys instr_908 = [] := by decide +kernel
theorem instr_908_dup_subs : duplicateSubPaths instr_908 = [] := by decide +kernel
theorem instr_908_body_gaps : bodySectionGaps instr_908 = [] := by decide +kernel

-- ORD-II-1962: West Pakistan Civil Courts Ordinance, 1962
def instr_909_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:High Court", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:land", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:land suit", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:small cause", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:unclassed suit", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩, ⟨"3/b/iii", .inForce⟩, ⟨"3/b/iv", .inForce⟩, ⟨"3/b/v", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def instr_909_defs : List String :=
  ["Government", "High Court", "land", "land suit", "prescribed", "small cause", "unclassed suit"]
def instr_909_internalRefs : List InternalRef :=
  [⟨"body:16", "14", "", 13, 2, "body"⟩, ⟨"body:16", "15", "", 14, 1, "body"⟩, ⟨"body:22", "21", "", 20, 0, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:24", "24", "2", 23, 1, "body"⟩, ⟨"body:28", "28", "1", 27, 0, "body"⟩]
def instr_909_externalRefs : List (String × String × Nat) :=
  [("body:2", "Provincial Small Cause Courts Act, 1887", 962), ("body:3", "Provincial Small Cause Courts Act, 1887", 962), ("body:11", "Provincial Small Cause Courts Act, 1887", 962), ("body:12", "ACT-XXXIX-1925", 630), ("body:15", "ACT-V-1908", 165), ("body:16", "ACT-V-1908", 165), ("body:24", "ACT-V-1908", 165), ("body:24", "West Pakistan Civil Courts (Amendment) Act, 1963", 962), ("body:24", "ACT-V-1908", 165), ("body:24", "ACT-XXXIX-1925", 630), ("body:24", "Lunacy Act, 1912", 962), ("body:24", "Lunacy Act, 1912", 962), ("body:24", "ACT-VIII-1890", 240), ("body:24", "ACT-VIII-1890", 240), ("body:24", "ACT-VIII-1890", 240)]
def instr_909_defRefs : List (String × String × Nat) :=
  []
def instr_909 : Instr :=
  { code := "ORD-II-1962",
    title := "West Pakistan Civil Courts Ordinance, 1962",
    year := 1962,
    sections := instr_909_sections,
    defs := instr_909_defs,
    internalRefs := instr_909_internalRefs,
    externalRefs := instr_909_externalRefs,
    defRefs := instr_909_defRefs }
theorem instr_909_missing_sec : internalMissingSectionFaults instr_909 = [] := by decide +kernel
theorem instr_909_omitted_sec : internalOmittedSectionFaults instr_909 = [] := by decide +kernel
theorem instr_909_missing_sub : internalMissingSubFaults instr_909 = [] := by decide +kernel
theorem instr_909_omitted_sub : internalOmittedSubFaults instr_909 = [] := by decide +kernel
theorem instr_909_external : externalFaults statuteIndex statuteIndexTree instr_909 = [("body:2", "Provincial Small Cause Courts Act, 1887"), ("body:3", "Provincial Small Cause Courts Act, 1887"), ("body:11", "Provincial Small Cause Courts Act, 1887"), ("body:24", "West Pakistan Civil Courts (Amendment) Act, 1963"), ("body:24", "Lunacy Act, 1912"), ("body:24", "Lunacy Act, 1912")] := by decide +kernel
theorem instr_909_defrefs : defRefFaults instr_909 = [] := by decide +kernel
theorem instr_909_dup_secs : duplicateSectionKeys instr_909 = [] := by decide +kernel
theorem instr_909_dup_subs : duplicateSubPaths instr_909 = [] := by decide +kernel
theorem instr_909_body_gaps : bodySectionGaps instr_909 = [] := by decide +kernel

-- ORD-VI-1960: West Pakistan Consolidation of Holdings Ordinance, 1960
def instr_910_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:arrears of land-revenue", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Board of Revenue", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Collector", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Commissioner", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Consolidation Officer", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:consolidation of holdings", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:estate", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"g/ii", .inForce⟩, ⟨"g/iii", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:holding", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:land-revenue", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Revenue Officer", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:sub-division", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "18A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/g/i", .inForce⟩, ⟨"2/j", .inForce⟩]⟩]
def instr_910_defs : List String :=
  ["arrears of land-revenue", "Board of Revenue", "Collector", "Commissioner", "Consolidation Officer", "consolidation of holdings", "estate", "Government", "holding", "land-revenue", "prescribed", "Registrar", "Revenue Officer", "sub-division"]
def instr_910_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "2", 2, 1, "body"⟩, ⟨"body:8", "7", "1", 6, 0, "body"⟩, ⟨"body:9", "3", "2", 2, 1, "body"⟩, ⟨"body:9", "29", "", 29, 10, "body"⟩, ⟨"body:11", "10", "4", 9, 3, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:13", "13", "2", 12, 3, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:13", "13", "2", 12, 3, "body"⟩, ⟨"body:13", "13", "3", 12, 4, "body"⟩, ⟨"body:17", "29", "", 29, 10, "body"⟩, ⟨"body:18A", "18", "", 17, 0, "body"⟩, ⟨"body:19", "15", "", 14, 4, "body"⟩, ⟨"body:21", "12", "", 11, 0, "body"⟩, ⟨"body:21", "20", "", 20, 1, "body"⟩, ⟨"body:29", "3", "2", 2, 1, "body"⟩, ⟨"body:29", "3", "2", 2, 1, "body"⟩]
def instr_910_externalRefs : List (String × String × Nat) :=
  [("body:2", "West Pakistan Board of Revenue Act, 1957", 962), ("body:4", "Pakistan (Administration of Evacuee Property) Act, 1957", 962), ("body:4", "Displaced Persons (Land Settlement) Act, 1958", 962), ("body:11", "ACT-IX-1908", 106), ("body:29", "Punjab Consolidation of Holdings Act, 1936", 962), ("body:29", "North- West Frontier Province Consolidation of Holdings Act, 1946", 962)]
def instr_910_defRefs : List (String × String × Nat) :=
  []
def instr_910 : Instr :=
  { code := "ORD-VI-1960",
    title := "West Pakistan Consolidation of Holdings Ordinance, 1960",
    year := 1960,
    sections := instr_910_sections,
    defs := instr_910_defs,
    internalRefs := instr_910_internalRefs,
    externalRefs := instr_910_externalRefs,
    defRefs := instr_910_defRefs }
theorem instr_910_missing_sec : internalMissingSectionFaults instr_910 = [] := by decide +kernel
theorem instr_910_omitted_sec : internalOmittedSectionFaults instr_910 = [] := by decide +kernel
theorem instr_910_missing_sub : internalMissingSubFaults instr_910 = [] := by decide +kernel
theorem instr_910_omitted_sub : internalOmittedSubFaults instr_910 = [] := by decide +kernel
theorem instr_910_external : externalFaults statuteIndex statuteIndexTree instr_910 = [("body:2", "West Pakistan Board of Revenue Act, 1957"), ("body:4", "Pakistan (Administration of Evacuee Property) Act, 1957"), ("body:4", "Displaced Persons (Land Settlement) Act, 1958"), ("body:29", "Punjab Consolidation of Holdings Act, 1936"), ("body:29", "North- West Frontier Province Consolidation of Holdings Act, 1946")] := by decide +kernel
theorem instr_910_defrefs : defRefFaults instr_910 = [] := by decide +kernel
theorem instr_910_dup_secs : duplicateSectionKeys instr_910 = [] := by decide +kernel
theorem instr_910_dup_subs : duplicateSubPaths instr_910 = [] := by decide +kernel
theorem instr_910_body_gaps : bodySectionGaps instr_910 = [] := by decide +kernel

-- ORD-XXXV-1959: West Pakistan Control of Goondas Ordinance, 1959
def instr_911_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "1A", .inForce, [⟨"a", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Tribunal", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"prov", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩, ⟨"u", .inForce⟩, ⟨"v", .inForce⟩, ⟨"w", .inForce⟩, ⟨"x", .inForce⟩, ⟨"y", .inForce⟩, ⟨"z", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/d/iii", .inForce⟩, ⟨"1/d/iv", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/e/i", .inForce⟩, ⟨"1/e/ii", .inForce⟩, ⟨"1/e/iii", .inForce⟩, ⟨"1/e/iv", .inForce⟩, ⟨"1/e/v", .inForce⟩, ⟨"1/e/vi", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21A", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "22A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "22B", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .omitted, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27A", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "partII", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "partII/1", .inForce, []⟩,
   ⟨"sch1", "partII/2", .inForce, []⟩,
   ⟨"sch1", "partII/2", .inForce, []⟩,
   ⟨"sch1", "partII/3", .inForce, []⟩]
def instr_911_defs : List String :=
  ["Government", "prescribed", "Tribunal"]
def instr_911_internalRefs : List InternalRef :=
  [⟨"body:1A", "2", "", 2, 2, "body"⟩, ⟨"body:5", "13", "a", 13, 0, "body"⟩, ⟨"body:5", "13", "b", 13, 1, "body"⟩, ⟨"body:5", "13", "c", 13, 2, "body"⟩, ⟨"body:5", "13", "d", 13, 3, "body"⟩, ⟨"body:5", "13", "e", 13, 4, "body"⟩, ⟨"body:5", "13", "f", 13, 5, "body"⟩, ⟨"body:5", "13", "g", 13, 6, "body"⟩, ⟨"body:5", "13", "h", 13, 7, "body"⟩, ⟨"body:5", "13", "i", 13, 8, "body"⟩, ⟨"body:5", "13", "j", 13, 9, "body"⟩, ⟨"body:5", "13", "k", 13, 10, "body"⟩, ⟨"body:5", "13", "l", 13, 11, "body"⟩, ⟨"body:5", "5", "2", 5, 5, "body"⟩, ⟨"body:6", "5", "", 5, 11, "body"⟩, ⟨"body:7", "6", "", 6, 4, "body"⟩, ⟨"body:14", "13", "", 13, 26, "body"⟩, ⟨"body:14", "14", "1/b", 14, 2, "body"⟩, ⟨"body:14", "14", "1/d", 14, 4, "body"⟩, ⟨"body:14", "14", "1/e", 14, 9, "body"⟩, ⟨"body:15", "13", "", 13, 26, "body"⟩, ⟨"body:15", "14", "", 14, 17, "body"⟩, ⟨"body:16", "14", "1/a", 14, 1, "body"⟩, ⟨"body:16", "14", "1/a", 14, 1, "body"⟩, ⟨"body:16", "16", "1", 16, 0, "body"⟩, ⟨"body:17", "10", "", 10, 0, "body"⟩, ⟨"body:17", "13", "", 13, 26, "body"⟩, ⟨"body:18", "4", "", 4, 0, "body"⟩, ⟨"body:18", "8", "", 8, 3, "body"⟩, ⟨"body:18", "13", "", 13, 26, "body"⟩, ⟨"body:18", "14", "", 14, 17, "body"⟩, ⟨"body:18", "16", "", 16, 8, "body"⟩, ⟨"body:19", "4", "", 4, 0, "body"⟩, ⟨"body:19", "13", "", 13, 26, "body"⟩, ⟨"body:19", "16", "", 16, 8, "body"⟩, ⟨"body:20", "13", "", 13, 26, "body"⟩, ⟨"body:21", "14", "1/d", 14, 4, "body"⟩, ⟨"body:21", "14", "1/e", 14, 9, "body"⟩, ⟨"body:22A", "13", "", 13, 26, "body"⟩, ⟨"body:22B", "22A", "", 24, 6, "body"⟩, ⟨"body:22B", "14", "", 14, 17, "body"⟩, ⟨"body:22B", "13", "", 13, 26, "body"⟩, ⟨"body:28", "14", "1/d", 14, 4, "body"⟩, ⟨"body:28", "28", "1", 32, 0, "body"⟩]
def instr_911_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-V-1898", 164), ("body:4", "ACT-V-1898", 164), ("body:7", "ACT-V-1898", 164), ("body:7", "ACT-V-1898", 164), ("body:7", "ACT-V-1898", 164), ("body:10", "ACT-V-1898", 164), ("body:13", "West Pakistan Suppression of Prostitution Ordinance, 1961", 962), ("body:13", "ACT-XLV-1860", 399), ("body:13", "ACT-XLV-1860", 399), ("body:13", "ACT-XLV-1860", 399), ("body:13", "ACT-XLV-1860", 399), ("body:13", "ACT-XLV-1860", 399), ("body:13", "ACT-XLV-1860", 399), ("body:16", "ACT-V-1898", 164), ("body:16", "ACT-V-1898", 164), ("body:18", "ACT-IX-1908", 106), ("body:21A", "ACT-XLV-1860", 399), ("body:21A", "Whipping Act, 1909", 962), ("body:22A", "ORD-XLV-1960", 825), ("sch1:4", "ACT-XLV-1860", 399), ("sch1:3", "ACT-XLV-1860", 399), ("sch1:2", "ACT-XLV-1860", 399), ("sch1:3", "ACT-XLV-1860", 399), ("sch1:3", "ACT-XLV-1860", 399), ("sch1:2", "ACT-XLV-1860", 399), ("sch1:4", "ACT-XLV-1860", 399), ("sch1:6", "ACT-XLV-1860", 399), ("sch1:6", "ACT-XLV-1860", 399), ("sch1:6", "ACT-XLV-1860", 399), ("sch1:3", "ACT-XLV-1860", 399), ("sch1:3", "ACT-XLV-1860", 399), ("sch1:3", "ACT-XLV-1860", 399), ("sch1:3", "ACT-XLV-1860", 399), ("sch1:partII/1", "Opium Act, 1878", 962)]
def instr_911_defRefs : List (String × String × Nat) :=
  [("body:16", "Tribunal", 2)]
def instr_911 : Instr :=
  { code := "ORD-XXXV-1959",
    title := "West Pakistan Control of Goondas Ordinance, 1959",
    year := 1959,
    sections := instr_911_sections,
    defs := instr_911_defs,
    internalRefs := instr_911_internalRefs,
    externalRefs := instr_911_externalRefs,
    defRefs := instr_911_defRefs }
theorem instr_911_missing_sec : internalMissingSectionFaults instr_911 = [] := by decide +kernel
theorem instr_911_omitted_sec : internalOmittedSectionFaults instr_911 = [] := by decide +kernel
theorem instr_911_missing_sub : internalMissingSubFaults instr_911 = [] := by decide +kernel
theorem instr_911_omitted_sub : internalOmittedSubFaults instr_911 = [] := by decide +kernel
theorem instr_911_external : externalFaults statuteIndex statuteIndexTree instr_911 = [("body:13", "West Pakistan Suppression of Prostitution Ordinance, 1961"), ("body:21A", "Whipping Act, 1909"), ("sch1:partII/1", "Opium Act, 1878")] := by decide +kernel
theorem instr_911_defrefs : defRefFaults instr_911 = [] := by decide +kernel
theorem instr_911_dup_secs : duplicateSectionKeys instr_911 = ["sch1:2", "sch1:3", "sch1:2", "sch1:3", "sch1:2", "sch1:3", "sch1:4", "sch1:2", "sch1:3", "sch1:2", "sch1:partII/2"] := by decide +kernel
theorem instr_911_dup_subs : duplicateSubPaths instr_911 = [] := by decide +kernel
theorem instr_911_body_gaps : bodySectionGaps instr_911 = [] := by decide +kernel

-- ACT-XLV-1958: West Pakistan Departmental Inquiries (Powers) Act, 1958
def instr_912_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩]
def instr_912_defs : List String :=
  []
def instr_912_internalRefs : List InternalRef :=
  [⟨"body:3", "2", "", 1, 1, "body"⟩]
def instr_912_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1908", 165), ("body:4", "West Pakistan Departmental Inquiries (Powers) Ordinance, 1958", 962)]
def instr_912_defRefs : List (String × String × Nat) :=
  []
def instr_912 : Instr :=
  { code := "ACT-XLV-1958",
    title := "West Pakistan Departmental Inquiries (Powers) Act, 1958",
    year := 1958,
    sections := instr_912_sections,
    defs := instr_912_defs,
    internalRefs := instr_912_internalRefs,
    externalRefs := instr_912_externalRefs,
    defRefs := instr_912_defRefs }
theorem instr_912_missing_sec : internalMissingSectionFaults instr_912 = [] := by decide +kernel
theorem instr_912_omitted_sec : internalOmittedSectionFaults instr_912 = [] := by decide +kernel
theorem instr_912_missing_sub : internalMissingSubFaults instr_912 = [] := by decide +kernel
theorem instr_912_omitted_sub : internalOmittedSubFaults instr_912 = [] := by decide +kernel
theorem instr_912_external : externalFaults statuteIndex statuteIndexTree instr_912 = [("body:4", "West Pakistan Departmental Inquiries (Powers) Ordinance, 1958")] := by decide +kernel
theorem instr_912_defrefs : defRefFaults instr_912 = [] := by decide +kernel
theorem instr_912_dup_secs : duplicateSectionKeys instr_912 = [] := by decide +kernel
theorem instr_912_dup_subs : duplicateSubPaths instr_912 = [] := by decide +kernel
theorem instr_912_body_gaps : bodySectionGaps instr_912 = [] := by decide +kernel

-- ACT-XXXVI-1958: West Pakistan Epidemic Diseases Act, 1958
def instr_913_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩]
def instr_913_defs : List String :=
  []
def instr_913_internalRefs : List InternalRef :=
  []
def instr_913_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XLV-1860", 399), ("body:5", "Epidemic Diseases Act, 1897", 962), ("body:5", "Khairpur State Epidemic Diseases Act, 1941", 962), ("body:5", "Epidemic Diseases (Punjab Amendment) Act, 1944", 962)]
def instr_913_defRefs : List (String × String × Nat) :=
  []
def instr_913 : Instr :=
  { code := "ACT-XXXVI-1958",
    title := "West Pakistan Epidemic Diseases Act, 1958",
    year := 1958,
    sections := instr_913_sections,
    defs := instr_913_defs,
    internalRefs := instr_913_internalRefs,
    externalRefs := instr_913_externalRefs,
    defRefs := instr_913_defRefs }
theorem instr_913_missing_sec : internalMissingSectionFaults instr_913 = [] := by decide +kernel
theorem instr_913_omitted_sec : internalOmittedSectionFaults instr_913 = [] := by decide +kernel
theorem instr_913_missing_sub : internalMissingSubFaults instr_913 = [] := by decide +kernel
theorem instr_913_omitted_sub : internalOmittedSubFaults instr_913 = [] := by decide +kernel
theorem instr_913_external : externalFaults statuteIndex statuteIndexTree instr_913 = [("body:5", "Epidemic Diseases Act, 1897"), ("body:5", "Khairpur State Epidemic Diseases Act, 1941"), ("body:5", "Epidemic Diseases (Punjab Amendment) Act, 1944")] := by decide +kernel
theorem instr_913_defrefs : defRefFaults instr_913 = [] := by decide +kernel
theorem instr_913_dup_secs : duplicateSectionKeys instr_913 = [] := by decide +kernel
theorem instr_913_dup_subs : duplicateSubPaths instr_913 = [] := by decide +kernel
theorem instr_913_body_gaps : bodySectionGaps instr_913 = [] := by decide +kernel

-- ACT-XXXIV-1958: West Pakistan Essential Services (Maintenance) Act, 1958
def instr_914_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:employment", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:essential service", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Government", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩]
def instr_914_defs : List String :=
  ["employment", "essential service", "Government"]
def instr_914_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "4", "1", 3, 0, "body"⟩]
def instr_914_externalRefs : List (String × String × Nat) :=
  [("body:10", "North-West Frontier Province Essential Services (Maintenance) Act, 1946", 962), ("body:10", "West Pakistan Essential Services (Maintenance) Ordinance, 1957", 962)]
def instr_914_defRefs : List (String × String × Nat) :=
  []
def instr_914 : Instr :=
  { code := "ACT-XXXIV-1958",
    title := "West Pakistan Essential Services (Maintenance) Act, 1958",
    year := 1958,
    sections := instr_914_sections,
    defs := instr_914_defs,
    internalRefs := instr_914_internalRefs,
    externalRefs := instr_914_externalRefs,
    defRefs := instr_914_defRefs }
theorem instr_914_missing_sec : internalMissingSectionFaults instr_914 = [] := by decide +kernel
theorem instr_914_omitted_sec : internalOmittedSectionFaults instr_914 = [] := by decide +kernel
theorem instr_914_missing_sub : internalMissingSubFaults instr_914 = [] := by decide +kernel
theorem instr_914_omitted_sub : internalOmittedSubFaults instr_914 = [] := by decide +kernel
theorem instr_914_external : externalFaults statuteIndex statuteIndexTree instr_914 = [("body:10", "North-West Frontier Province Essential Services (Maintenance) Act, 1946"), ("body:10", "West Pakistan Essential Services (Maintenance) Ordinance, 1957")] := by decide +kernel
theorem instr_914_defrefs : defRefFaults instr_914 = [] := by decide +kernel
theorem instr_914_dup_secs : duplicateSectionKeys instr_914 = [] := by decide +kernel
theorem instr_914_dup_subs : duplicateSubPaths instr_914 = [] := by decide +kernel
theorem instr_914_body_gaps : bodySectionGaps instr_914 = [] := by decide +kernel

-- ORD-XXX-1961: West Pakistan Fisheries Ordinance, 1961
def instr_915_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Director of Fisheries", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:fish", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:fixed engine", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:special permit", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:private water", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:water", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/i/ii", .inForce⟩, ⟨"2/i/iii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch2", "1", .inForce, []⟩,
   ⟨"sch2", "2", .inForce, []⟩,
   ⟨"sch2", "3", .inForce, []⟩,
   ⟨"sch2", "4", .inForce, []⟩,
   ⟨"sch2", "5", .inForce, []⟩,
   ⟨"sch2", "6", .inForce, []⟩,
   ⟨"sch2", "7", .inForce, []⟩]
def instr_915_defs : List String :=
  ["Director of Fisheries", "fish", "fixed engine", "Government", "special permit", "prescribed", "private water", "water"]
def instr_915_internalRefs : List InternalRef :=
  [⟨"body:5", "4", "", 3, 2, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:15", "6", "", 5, 0, "body"⟩, ⟨"body:15", "7", "", 6, 0, "body"⟩, ⟨"body:15", "8", "", 7, 0, "body"⟩, ⟨"body:15", "9", "", 8, 2, "body"⟩, ⟨"body:15", "11", "", 10, 2, "body"⟩, ⟨"body:17", "6", "", 5, 0, "body"⟩, ⟨"body:17", "7", "", 6, 0, "body"⟩, ⟨"body:17", "11", "", 10, 2, "body"⟩, ⟨"body:17", "8", "", 7, 0, "body"⟩, ⟨"body:17", "9", "", 8, 2, "body"⟩, ⟨"body:17", "10", "", 9, 0, "body"⟩, ⟨"body:17", "12", "", 11, 0, "body"⟩, ⟨"body:24", "24", "1/a", 23, 1, "body"⟩]
def instr_915_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XLV-1860", 399), ("body:27", "Punjab Fisheries Act, 1941", 962), ("body:27", "Bahawalpur State Fisheries Act, 1951", 962)]
def instr_915_defRefs : List (String × String × Nat) :=
  []
def instr_915 : Instr :=
  { code := "ORD-XXX-1961",
    title := "West Pakistan Fisheries Ordinance, 1961",
    year := 1961,
    sections := instr_915_sections,
    defs := instr_915_defs,
    internalRefs := instr_915_internalRefs,
    externalRefs := instr_915_externalRefs,
    defRefs := instr_915_defRefs }
theorem instr_915_missing_sec : internalMissingSectionFaults instr_915 = [] := by decide +kernel
theorem instr_915_omitted_sec : internalOmittedSectionFaults instr_915 = [] := by decide +kernel
theorem instr_915_missing_sub : internalMissingSubFaults instr_915 = [] := by decide +kernel
theorem instr_915_omitted_sub : internalOmittedSubFaults instr_915 = [] := by decide +kernel
theorem instr_915_external : externalFaults statuteIndex statuteIndexTree instr_915 = [("body:27", "Punjab Fisheries Act, 1941"), ("body:27", "Bahawalpur State Fisheries Act, 1951")] := by decide +kernel
theorem instr_915_defrefs : defRefFaults instr_915 = [] := by decide +kernel
theorem instr_915_dup_secs : duplicateSectionKeys instr_915 = [] := by decide +kernel
theorem instr_915_dup_subs : duplicateSubPaths instr_915 = [] := by decide +kernel
theorem instr_915_body_gaps : bodySectionGaps instr_915 = [] := by decide +kernel

-- ACT-XX-1958: West Pakistan Foodstuffs (Control) Act, 1958
def instr_916_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:foodstuff", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:notified order", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_916_defs : List String :=
  ["foodstuff", "Government", "notified order"]
def instr_916_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "3", "", 2, 11, "body"⟩, ⟨"body:5", "3", "", 2, 11, "body"⟩, ⟨"body:6", "3", "", 2, 11, "body"⟩, ⟨"body:6", "3", "", 2, 11, "body"⟩, ⟨"body:6", "3", "3", 2, 11, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "3", "", 2, 11, "body"⟩, ⟨"body:8", "3", "", 2, 11, "body"⟩, ⟨"body:9", "3", "", 2, 11, "body"⟩, ⟨"body:12", "3", "", 2, 11, "body"⟩, ⟨"body:13", "3", "", 2, 11, "body"⟩, ⟨"body:13", "3", "", 2, 11, "body"⟩]
def instr_916_externalRefs : List (String × String × Nat) :=
  [("body:10", "ACT-XLV-1860", 399), ("body:11", "Evidence Act, 1872", 962), ("body:14", "Bahawalpur Foodgrains Control Act, 1947", 962), ("body:14", "Bahawalpur Control of Essential Supplies Commodities Act, 1948", 962), ("body:14", "West Pakistan Foodstuffs (Control) Ordinance, 1957", 962)]
def instr_916_defRefs : List (String × String × Nat) :=
  []
def instr_916 : Instr :=
  { code := "ACT-XX-1958",
    title := "West Pakistan Foodstuffs (Control) Act, 1958",
    year := 1958,
    sections := instr_916_sections,
    defs := instr_916_defs,
    internalRefs := instr_916_internalRefs,
    externalRefs := instr_916_externalRefs,
    defRefs := instr_916_defRefs }
theorem instr_916_missing_sec : internalMissingSectionFaults instr_916 = [] := by decide +kernel
theorem instr_916_omitted_sec : internalOmittedSectionFaults instr_916 = [] := by decide +kernel
theorem instr_916_missing_sub : internalMissingSubFaults instr_916 = [("body:6", "3", "3")] := by decide +kernel
theorem instr_916_omitted_sub : internalOmittedSubFaults instr_916 = [] := by decide +kernel
theorem instr_916_external : externalFaults statuteIndex statuteIndexTree instr_916 = [("body:11", "Evidence Act, 1872"), ("body:14", "Bahawalpur Foodgrains Control Act, 1947"), ("body:14", "Bahawalpur Control of Essential Supplies Commodities Act, 1948"), ("body:14", "West Pakistan Foodstuffs (Control) Ordinance, 1957")] := by decide +kernel
theorem instr_916_defrefs : defRefFaults instr_916 = [] := by decide +kernel
theorem instr_916_dup_secs : duplicateSectionKeys instr_916 = [] := by decide +kernel
theorem instr_916_dup_subs : duplicateSubPaths instr_916 = [] := by decide +kernel
theorem instr_916_body_gaps : bodySectionGaps instr_916 = [] := by decide +kernel

-- ORD-XLII-1959: West Pakistan Goats (Restriction) Ordinance, 1959
def instr_917_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:slaughter-house", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩]
def instr_917_defs : List String :=
  ["Government", "prescribed", "slaughter-house"]
def instr_917_internalRefs : List InternalRef :=
  [⟨"body:6", "3", "", 2, 3, "body"⟩, ⟨"body:6", "4", "", 3, 0, "body"⟩, ⟨"body:6", "5", "", 4, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:9", "8", "1", 7, 0, "body"⟩]
def instr_917_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-V-1898", 164), ("body:10", "ACT-V-1898", 164)]
def instr_917_defRefs : List (String × String × Nat) :=
  []
def instr_917 : Instr :=
  { code := "ORD-XLII-1959",
    title := "West Pakistan Goats (Restriction) Ordinance, 1959",
    year := 1959,
    sections := instr_917_sections,
    defs := instr_917_defs,
    internalRefs := instr_917_internalRefs,
    externalRefs := instr_917_externalRefs,
    defRefs := instr_917_defRefs }
theorem instr_917_missing_sec : internalMissingSectionFaults instr_917 = [] := by decide +kernel
theorem instr_917_omitted_sec : internalOmittedSectionFaults instr_917 = [] := by decide +kernel
theorem instr_917_missing_sub : internalMissingSubFaults instr_917 = [] := by decide +kernel
theorem instr_917_omitted_sub : internalOmittedSubFaults instr_917 = [] := by decide +kernel
theorem instr_917_external : externalFaults statuteIndex statuteIndexTree instr_917 = [] := by decide +kernel
theorem instr_917_defrefs : defRefFaults instr_917 = [] := by decide +kernel
theorem instr_917_dup_secs : duplicateSectionKeys instr_917 = [] := by decide +kernel
theorem instr_917_dup_subs : duplicateSubPaths instr_917 = [] := by decide +kernel
theorem instr_917_body_gaps : bodySectionGaps instr_917 = [] := by decide +kernel

-- ORD-XXII-1962-2: West Pakistan Government Dues Recovery Ordinance, 1962
def instr_918_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩]
def instr_918_defs : List String :=
  []
def instr_918_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩]
def instr_918_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-I-1890", 4)]
def instr_918_defRefs : List (String × String × Nat) :=
  []
def instr_918 : Instr :=
  { code := "ORD-XXII-1962-2",
    title := "West Pakistan Government Dues Recovery Ordinance, 1962",
    year := 1962,
    sections := instr_918_sections,
    defs := instr_918_defs,
    internalRefs := instr_918_internalRefs,
    externalRefs := instr_918_externalRefs,
    defRefs := instr_918_defRefs }
theorem instr_918_missing_sec : internalMissingSectionFaults instr_918 = [] := by decide +kernel
theorem instr_918_omitted_sec : internalOmittedSectionFaults instr_918 = [] := by decide +kernel
theorem instr_918_missing_sub : internalMissingSubFaults instr_918 = [] := by decide +kernel
theorem instr_918_omitted_sub : internalOmittedSubFaults instr_918 = [] := by decide +kernel
theorem instr_918_external : externalFaults statuteIndex statuteIndexTree instr_918 = [] := by decide +kernel
theorem instr_918_defrefs : defRefFaults instr_918 = [] := by decide +kernel
theorem instr_918_dup_secs : duplicateSectionKeys instr_918 = [] := by decide +kernel
theorem instr_918_dup_subs : duplicateSubPaths instr_918 = [] := by decide +kernel
theorem instr_918_body_gaps : bodySectionGaps instr_918 = [] := by decide +kernel

-- ORD-XI-1960: West Pakistan Government Educational and Training Institutions Ordinance, 1960
def instr_919_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:institution", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Principal", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩]
def instr_919_defs : List String :=
  ["Board", "Chairman", "institution", "Government", "Member", "prescribed", "Principal"]
def instr_919_internalRefs : List InternalRef :=
  [⟨"body:2", "1", "2", 0, 1, "body"⟩, ⟨"body:9", "1", "2", 0, 1, "body"⟩, ⟨"body:10", "1", "2", 0, 1, "body"⟩]
def instr_919_externalRefs : List (String × String × Nat) :=
  [("body:16", "ACT-XLV-1860", 399)]
def instr_919_defRefs : List (String × String × Nat) :=
  []
def instr_919 : Instr :=
  { code := "ORD-XI-1960",
    title := "West Pakistan Government Educational and Training Institutions Ordinance, 1960",
    year := 1960,
    sections := instr_919_sections,
    defs := instr_919_defs,
    internalRefs := instr_919_internalRefs,
    externalRefs := instr_919_externalRefs,
    defRefs := instr_919_defRefs }
theorem instr_919_missing_sec : internalMissingSectionFaults instr_919 = [] := by decide +kernel
theorem instr_919_omitted_sec : internalOmittedSectionFaults instr_919 = [] := by decide +kernel
theorem instr_919_missing_sub : internalMissingSubFaults instr_919 = [] := by decide +kernel
theorem instr_919_omitted_sub : internalOmittedSubFaults instr_919 = [] := by decide +kernel
theorem instr_919_external : externalFaults statuteIndex statuteIndexTree instr_919 = [] := by decide +kernel
theorem instr_919_defrefs : defRefFaults instr_919 = [] := by decide +kernel
theorem instr_919_dup_secs : duplicateSectionKeys instr_919 = [] := by decide +kernel
theorem instr_919_dup_subs : duplicateSubPaths instr_919 = [] := by decide +kernel
theorem instr_919_body_gaps : bodySectionGaps instr_919 = [] := by decide +kernel

-- ORD-XIV-1960: West Pakistan Government Servants Benevolent Fund Ordinance, 1960
def instr_920_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:gazetted Government servant", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Government Servant", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:non-gazetted Government servant", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "6A", .inForce, []⟩,
   ⟨"body", "6B", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩]
def instr_920_defs : List String :=
  ["Fund", "gazetted Government servant", "Government", "Government Servant", "non-gazetted Government servant", "prescribed"]
def instr_920_internalRefs : List InternalRef :=
  [⟨"body:5", "3", "3/a", 2, 3, "body"⟩, ⟨"body:6A", "6", "", 5, 10, "body"⟩, ⟨"body:6B", "6", "", 5, 10, "body"⟩]
def instr_920_externalRefs : List (String × String × Nat) :=
  []
def instr_920_defRefs : List (String × String × Nat) :=
  []
def instr_920 : Instr :=
  { code := "ORD-XIV-1960",
    title := "West Pakistan Government Servants Benevolent Fund Ordinance, 1960",
    year := 1960,
    sections := instr_920_sections,
    defs := instr_920_defs,
    internalRefs := instr_920_internalRefs,
    externalRefs := instr_920_externalRefs,
    defRefs := instr_920_defRefs }
theorem instr_920_missing_sec : internalMissingSectionFaults instr_920 = [] := by decide +kernel
theorem instr_920_omitted_sec : internalOmittedSectionFaults instr_920 = [] := by decide +kernel
theorem instr_920_missing_sub : internalMissingSubFaults instr_920 = [] := by decide +kernel
theorem instr_920_omitted_sub : internalOmittedSubFaults instr_920 = [] := by decide +kernel
theorem instr_920_external : externalFaults statuteIndex statuteIndexTree instr_920 = [] := by decide +kernel
theorem instr_920_defrefs : defRefFaults instr_920 = [] := by decide +kernel
theorem instr_920_dup_secs : duplicateSectionKeys instr_920 = [] := by decide +kernel
theorem instr_920_dup_subs : duplicateSubPaths instr_920 = [] := by decide +kernel
theorem instr_920_body_gaps : bodySectionGaps instr_920 = [] := by decide +kernel

-- ACT-XXV-1958: West Pakistan Graveyards (Preservation and Maintenance) Act, 1958
def instr_921_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:building", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:graveyard", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:High Court", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:land", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:Tribunal", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩]
def instr_921_defs : List String :=
  ["building", "Committee", "Government", "graveyard", "High Court", "land", "prescribed", "Tribunal"]
def instr_921_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 2, "body"⟩, ⟨"body:2", "7", "", 6, 0, "body"⟩, ⟨"body:5", "4", "", 3, 7, "body"⟩, ⟨"body:6", "5", "", 4, 0, "body"⟩, ⟨"body:7", "6", "", 5, 0, "body"⟩, ⟨"body:7", "8", "", 7, 2, "body"⟩, ⟨"body:7", "9", "", 8, 1, "body"⟩, ⟨"body:8", "6", "", 5, 0, "body"⟩, ⟨"body:8", "5", "", 4, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:9", "6", "", 5, 0, "body"⟩, ⟨"body:9", "5", "", 4, 0, "body"⟩, ⟨"body:10", "9", "", 8, 1, "body"⟩, ⟨"body:11", "8", "1", 7, 0, "body"⟩, ⟨"body:11", "9", "", 8, 1, "body"⟩, ⟨"body:11", "10", "", 9, 0, "body"⟩, ⟨"body:12", "6", "", 5, 0, "body"⟩, ⟨"body:13", "12", "", 11, 0, "body"⟩, ⟨"body:15", "15", "2", 14, 6, "body"⟩, ⟨"body:17", "8", "", 7, 2, "body"⟩, ⟨"body:19", "15", "", 14, 8, "body"⟩]
def instr_921_externalRefs : List (String × String × Nat) :=
  [("body:2", "City of Lahore Corporation Act, 1941", 962), ("body:2", "Punjab Municipal Act, 1911", 962), ("body:2", "ACT-I-1894", 5), ("body:8", "ACT-I-1894", 5), ("body:16", "ACT-V-1908", 165), ("body:16", "ACT-V-1898", 164), ("body:16", "ACT-V-1898", 164), ("body:16", "Evidence Act, 1872", 962)]
def instr_921_defRefs : List (String × String × Nat) :=
  []
def instr_921 : Instr :=
  { code := "ACT-XXV-1958",
    title := "West Pakistan Graveyards (Preservation and Maintenance) Act, 1958",
    year := 1958,
    sections := instr_921_sections,
    defs := instr_921_defs,
    internalRefs := instr_921_internalRefs,
    externalRefs := instr_921_externalRefs,
    defRefs := instr_921_defRefs }
theorem instr_921_missing_sec : internalMissingSectionFaults instr_921 = [] := by decide +kernel
theorem instr_921_omitted_sec : internalOmittedSectionFaults instr_921 = [] := by decide +kernel
theorem instr_921_missing_sub : internalMissingSubFaults instr_921 = [] := by decide +kernel
theorem instr_921_omitted_sub : internalOmittedSubFaults instr_921 = [] := by decide +kernel
theorem instr_921_external : externalFaults statuteIndex statuteIndexTree instr_921 = [("body:2", "City of Lahore Corporation Act, 1941"), ("body:2", "Punjab Municipal Act, 1911"), ("body:16", "Evidence Act, 1872")] := by decide +kernel
theorem instr_921_defrefs : defRefFaults instr_921 = [] := by decide +kernel
theorem instr_921_dup_secs : duplicateSectionKeys instr_921 = [] := by decide +kernel
theorem instr_921_dup_subs : duplicateSubPaths instr_921 = [] := by decide +kernel
theorem instr_921_body_gaps : bodySectionGaps instr_921 = [] := by decide +kernel

-- ORD-XI-1959: West Pakistan Hindu Women's Rights to Agricultural Land Ordinance, 1959
def instr_922_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_922_defs : List String :=
  []
def instr_922_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 5, "body"⟩, ⟨"body:3", "3", "3", 2, 3, "body"⟩, ⟨"body:3", "3", "3", 2, 3, "body"⟩]
def instr_922_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XXXIX-1925", 630), ("body:4", "Hindu Women's Rights to Property Act, 1937", 962), ("body:4", "North-West Frontier Province Hindu Women's Rights to Property (Extension to Agricultural Land) Act, 1942", 962), ("body:4", "Hindu Women's Rights to Property (Sind Extension to Agricultural Land) Act, 1943", 962)]
def instr_922_defRefs : List (String × String × Nat) :=
  []
def instr_922 : Instr :=
  { code := "ORD-XI-1959",
    title := "West Pakistan Hindu Women's Rights to Agricultural Land Ordinance, 1959",
    year := 1959,
    sections := instr_922_sections,
    defs := instr_922_defs,
    internalRefs := instr_922_internalRefs,
    externalRefs := instr_922_externalRefs,
    defRefs := instr_922_defRefs }
theorem instr_922_missing_sec : internalMissingSectionFaults instr_922 = [] := by decide +kernel
theorem instr_922_omitted_sec : internalOmittedSectionFaults instr_922 = [] := by decide +kernel
theorem instr_922_missing_sub : internalMissingSubFaults instr_922 = [] := by decide +kernel
theorem instr_922_omitted_sub : internalOmittedSubFaults instr_922 = [] := by decide +kernel
theorem instr_922_external : externalFaults statuteIndex statuteIndexTree instr_922 = [("body:4", "Hindu Women's Rights to Property Act, 1937"), ("body:4", "North-West Frontier Province Hindu Women's Rights to Property (Extension to Agricultural Land) Act, 1942"), ("body:4", "Hindu Women's Rights to Property (Sind Extension to Agricultural Land) Act, 1943")] := by decide +kernel
theorem instr_922_defrefs : defRefFaults instr_922 = [] := by decide +kernel
theorem instr_922_dup_secs : duplicateSectionKeys instr_922 = [] := by decide +kernel
theorem instr_922_dup_subs : duplicateSubPaths instr_922 = [] := by decide +kernel
theorem instr_922_body_gaps : bodySectionGaps instr_922 = [] := by decide +kernel

-- ORD-V-1960: West Pakistan Historical Mosques and Shrines Fund Cess Ordinance, 1960
def instr_923_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:cess", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:historical mosque", .inForce⟩, ⟨"cc", .inForce⟩, ⟨"def:historical shrine", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:land revenue", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:urban immovable property tax", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩]
def instr_923_defs : List String :=
  ["cess", "Government", "historical mosque", "historical shrine", "land revenue", "prescribed", "urban immovable property tax"]
def instr_923_internalRefs : List InternalRef :=
  []
def instr_923_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1958", 172)]
def instr_923_defRefs : List (String × String × Nat) :=
  []
def instr_923 : Instr :=
  { code := "ORD-V-1960",
    title := "West Pakistan Historical Mosques and Shrines Fund Cess Ordinance, 1960",
    year := 1960,
    sections := instr_923_sections,
    defs := instr_923_defs,
    internalRefs := instr_923_internalRefs,
    externalRefs := instr_923_externalRefs,
    defRefs := instr_923_defRefs }
theorem instr_923_missing_sec : internalMissingSectionFaults instr_923 = [] := by decide +kernel
theorem instr_923_omitted_sec : internalOmittedSectionFaults instr_923 = [] := by decide +kernel
theorem instr_923_missing_sub : internalMissingSubFaults instr_923 = [] := by decide +kernel
theorem instr_923_omitted_sub : internalOmittedSubFaults instr_923 = [] := by decide +kernel
theorem instr_923_external : externalFaults statuteIndex statuteIndexTree instr_923 = [] := by decide +kernel
theorem instr_923_defrefs : defRefFaults instr_923 = [] := by decide +kernel
theorem instr_923_dup_secs : duplicateSectionKeys instr_923 = [] := by decide +kernel
theorem instr_923_dup_subs : duplicateSubPaths instr_923 = [] := by decide +kernel
theorem instr_923_body_gaps : bodySectionGaps instr_923 = [] := by decide +kernel

-- ACT-IV-1958: West Pakistan Horse-race Betting Tax Act, 1958
def instr_924_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:backer", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:betting", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:book-maker", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:manager", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:race-meeting", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:totalizator", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "4B", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_924_defs : List String :=
  ["backer", "betting", "book-maker", "Government", "manager", "prescribed", "race-meeting", "totalizator"]
def instr_924_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4A", "4A", "b", 4, 1, "body"⟩, ⟨"body:7", "3", "", 2, 3, "body"⟩, ⟨"body:7", "4", "", 3, 4, "body"⟩, ⟨"body:8", "8", "1", 9, 0, "body"⟩, ⟨"body:9", "3", "", 2, 3, "body"⟩, ⟨"body:9", "4", "", 3, 4, "body"⟩, ⟨"body:9", "7", "", 8, 0, "body"⟩, ⟨"body:10", "10", "1/a", 11, 1, "body"⟩, ⟨"body:10", "10", "2", 11, 6, "body"⟩]
def instr_924_externalRefs : List (String × String × Nat) :=
  [("body:8", "ACT-XLV-1860", 399), ("body:12", "Sind Betting Tax Act, 1938", 962), ("body:12", "Punjab Horse-Race Betting Tax Act, 1950", 962), ("body:12", "Sind Betting Tax Act, 1938", 962)]
def instr_924_defRefs : List (String × String × Nat) :=
  []
def instr_924 : Instr :=
  { code := "ACT-IV-1958",
    title := "West Pakistan Horse-race Betting Tax Act, 1958",
    year := 1958,
    sections := instr_924_sections,
    defs := instr_924_defs,
    internalRefs := instr_924_internalRefs,
    externalRefs := instr_924_externalRefs,
    defRefs := instr_924_defRefs }
theorem instr_924_missing_sec : internalMissingSectionFaults instr_924 = [] := by decide +kernel
theorem instr_924_omitted_sec : internalOmittedSectionFaults instr_924 = [] := by decide +kernel
theorem instr_924_missing_sub : internalMissingSubFaults instr_924 = [] := by decide +kernel
theorem instr_924_omitted_sub : internalOmittedSubFaults instr_924 = [] := by decide +kernel
theorem instr_924_external : externalFaults statuteIndex statuteIndexTree instr_924 = [("body:12", "Sind Betting Tax Act, 1938"), ("body:12", "Punjab Horse-Race Betting Tax Act, 1950"), ("body:12", "Sind Betting Tax Act, 1938")] := by decide +kernel
theorem instr_924_defrefs : defRefFaults instr_924 = [] := by decide +kernel
theorem instr_924_dup_secs : duplicateSectionKeys instr_924 = [] := by decide +kernel
theorem instr_924_dup_subs : duplicateSubPaths instr_924 = [] := by decide +kernel
theorem instr_924_body_gaps : bodySectionGaps instr_924 = [] := by decide +kernel

-- ORD-IV-1963: West Pakistan Industries (Control on Establishment and Enlargement) Ordinance, 1963
def instr_925_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:industrial undertaking", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:local area", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩]
def instr_925_defs : List String :=
  ["Director", "Government", "industrial undertaking", "local area", "rules"]
def instr_925_internalRefs : List InternalRef :=
  [⟨"body:1", "2", "", 1, 10, "body"⟩, ⟨"body:2", "3", "", 2, 0, "body"⟩, ⟨"body:2", "12", "", 11, 0, "body"⟩, ⟨"body:2", "3", "", 2, 0, "body"⟩, ⟨"body:2", "12", "", 11, 0, "body"⟩, ⟨"body:2", "1", "3", 0, 2, "body"⟩, ⟨"body:7", "3", "", 2, 0, "body"⟩, ⟨"body:7", "4", "", 3, 2, "body"⟩, ⟨"body:7", "3", "", 2, 0, "body"⟩, ⟨"body:7", "4", "", 3, 2, "body"⟩]
def instr_925_externalRefs : List (String × String × Nat) :=
  []
def instr_925_defRefs : List (String × String × Nat) :=
  []
def instr_925 : Instr :=
  { code := "ORD-IV-1963",
    title := "West Pakistan Industries (Control on Establishment and Enlargement) Ordinance, 1963",
    year := 1963,
    sections := instr_925_sections,
    defs := instr_925_defs,
    internalRefs := instr_925_internalRefs,
    externalRefs := instr_925_externalRefs,
    defRefs := instr_925_defRefs }
theorem instr_925_missing_sec : internalMissingSectionFaults instr_925 = [] := by decide +kernel
theorem instr_925_omitted_sec : internalOmittedSectionFaults instr_925 = [] := by decide +kernel
theorem instr_925_missing_sub : internalMissingSubFaults instr_925 = [] := by decide +kernel
theorem instr_925_omitted_sub : internalOmittedSubFaults instr_925 = [] := by decide +kernel
theorem instr_925_external : externalFaults statuteIndex statuteIndexTree instr_925 = [] := by decide +kernel
theorem instr_925_defrefs : defRefFaults instr_925 = [] := by decide +kernel
theorem instr_925_dup_secs : duplicateSectionKeys instr_925 = [] := by decide +kernel
theorem instr_925_dup_subs : duplicateSubPaths instr_925 = [] := by decide +kernel
theorem instr_925_body_gaps : bodySectionGaps instr_925 = [] := by decide +kernel

-- ACT-XXXIX-2018: West Pakistan Juvenile Smoking (Repeal) Act, 2018
def instr_926_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩]
def instr_926_defs : List String :=
  []
def instr_926_internalRefs : List InternalRef :=
  []
def instr_926_externalRefs : List (String × String × Nat) :=
  []
def instr_926_defRefs : List (String × String × Nat) :=
  []
def instr_926 : Instr :=
  { code := "ACT-XXXIX-2018",
    title := "West Pakistan Juvenile Smoking (Repeal) Act, 2018",
    year := 2018,
    sections := instr_926_sections,
    defs := instr_926_defs,
    internalRefs := instr_926_internalRefs,
    externalRefs := instr_926_externalRefs,
    defRefs := instr_926_defRefs }
theorem instr_926_missing_sec : internalMissingSectionFaults instr_926 = [] := by decide +kernel
theorem instr_926_omitted_sec : internalOmittedSectionFaults instr_926 = [] := by decide +kernel
theorem instr_926_missing_sub : internalMissingSubFaults instr_926 = [] := by decide +kernel
theorem instr_926_omitted_sub : internalOmittedSubFaults instr_926 = [] := by decide +kernel
theorem instr_926_external : externalFaults statuteIndex statuteIndexTree instr_926 = [] := by decide +kernel
theorem instr_926_defrefs : defRefFaults instr_926 = [] := by decide +kernel
theorem instr_926_dup_secs : duplicateSectionKeys instr_926 = [] := by decide +kernel
theorem instr_926_dup_subs : duplicateSubPaths instr_926 = [] := by decide +kernel
theorem instr_926_body_gaps : bodySectionGaps instr_926 = [] := by decide +kernel

end PkLaw.Gen
