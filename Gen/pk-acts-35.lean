-- shard-weight: 54805 heavy=false
-- Generated shard pk-acts-35 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-XVII-1967, ORD-XXXI-1960, ORD-XXXII-1958, ACT-XXXII-1958, ACT-V-1962, ACT-XXXIII-1958, ORD-XX-1970-2, ORD-II-1960, ACT-I-2019, ACT-XIX-1964, ORD-XI-1962, ORD-XV-1960, ORD-XIII-1970, ACT-XXX-1958, ORD-LVIII-1959, PK-1969-WEST-PAKISTAN-SHOPS-AND-ESTABLISHMENTS-ORDINANCE-1969, ACT-III-1972, ORD-XXXIV-1959, ACT-XXXVIII-1958, ORD-VIII-1962, ORD-XXII-1959, ACT-V-1958, ORD-XVIII-1959, ORD-XXVII-1958, ORD-XX-1958, ACT-V-1913, ACT-VIII-1912, ACT-XVII-1933, ACT-XXI-2017, ORD-XXIX-1985, ORD-XI-1972, ORD-XXXVI-1971, ACT-VIII-1923, ACT-VII-1903, ACT-XV-2020, ORD-XVIII-1980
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

-- ACT-XVII-1967: West Pakistan Land-Revenue Act, 1967
def instr_927_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"def:agricultural year", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:arrears of land-revenue", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:assessment circle", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:Board of Revenue", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:boundary mark", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:commencement", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:defaulter", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:encumbrance", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:estate", .inForce⟩, ⟨"9/i", .inForce⟩, ⟨"9/ii", .inForce⟩, ⟨"9/iii", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:holding", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"def:land-lord", .inForce⟩, ⟨"13", .inForce⟩, ⟨"def:land-owner", .inForce⟩, ⟨"14", .inForce⟩, ⟨"def:land-revenue", .inForce⟩, ⟨"15", .inForce⟩, ⟨"def:legal practitioner", .inForce⟩, ⟨"16", .inForce⟩, ⟨"16/expl", .inForce⟩, ⟨"16/a", .inForce⟩, ⟨"16/b", .inForce⟩, ⟨"16/c", .inForce⟩, ⟨"16/d", .inForce⟩, ⟨"16/e", .inForce⟩, ⟨"16/f", .inForce⟩, ⟨"16/g", .inForce⟩, ⟨"16/h", .inForce⟩, ⟨"16/i", .inForce⟩, ⟨"16/j", .inForce⟩, ⟨"16/k", .inForce⟩, ⟨"16/l", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"20", .inForce⟩, ⟨"def:rates and cesses", .inForce⟩, ⟨"20/a", .inForce⟩, ⟨"20/b", .inForce⟩, ⟨"20/c", .inForce⟩, ⟨"20/d", .inForce⟩, ⟨"21", .inForce⟩, ⟨"def:rent", .inForce⟩, ⟨"22", .inForce⟩, ⟨"def:Revenue Court", .inForce⟩, ⟨"23", .inForce⟩, ⟨"def:Revenue Officer", .inForce⟩, ⟨"24", .inForce⟩, ⟨"def:survey mark", .inForce⟩, ⟨"25", .inForce⟩, ⟨"def:Khasra number", .inForce⟩, ⟨"26", .inForce⟩, ⟨"def:tenant", .inForce⟩, ⟨"26/a", .inForce⟩, ⟨"26/b", .inForce⟩, ⟨"26/c", .inForce⟩, ⟨"27", .inForce⟩, ⟨"def:tenancy", .inForce⟩, ⟨"28", .inForce⟩, ⟨"def:Village Officer", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩]
def instr_927_sections_1 : List Section :=
  [⟨"body", "56", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, []⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, []⟩,
   ⟨"body", "73", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, []⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, []⟩,
   ⟨"body", "78", .inForce, []⟩,
   ⟨"body", "79", .inForce, []⟩,
   ⟨"body", "80", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "81", .inForce, [⟨"l", .inForce⟩]⟩,
   ⟨"body", "82", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "85", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "86", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "87", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "88", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "89", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "90", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "92", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "93", .inForce, []⟩,
   ⟨"body", "94", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "95", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "96", .inForce, []⟩,
   ⟨"body", "97", .inForce, []⟩,
   ⟨"body", "98", .inForce, []⟩,
   ⟨"body", "99", .inForce, []⟩,
   ⟨"body", "100", .inForce, []⟩,
   ⟨"body", "101", .inForce, []⟩,
   ⟨"body", "102", .inForce, []⟩,
   ⟨"body", "103", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "104", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "105", .inForce, []⟩,
   ⟨"body", "106", .inForce, []⟩,
   ⟨"body", "107", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "108", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "109", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "110", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "111", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "112", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "113", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "114", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "115", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "115A", .inForce, []⟩,
   ⟨"body", "116", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "117", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "118", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "119", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "120", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_927_sections_2 : List Section :=
  [⟨"body", "121", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "122", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "123", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩]⟩,
   ⟨"body", "124", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "125", .inForce, []⟩,
   ⟨"body", "126", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "127", .inForce, []⟩,
   ⟨"body", "128", .inForce, []⟩,
   ⟨"body", "129", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "130", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "131", .inForce, []⟩,
   ⟨"body", "132", .inForce, []⟩,
   ⟨"body", "133", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "134", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "135", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "136", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩]⟩,
   ⟨"body", "137", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "138", .inForce, []⟩,
   ⟨"body", "139", .inForce, []⟩,
   ⟨"body", "140", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "141", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩]⟩,
   ⟨"body", "142", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "143", .inForce, []⟩,
   ⟨"body", "144", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "145", .inForce, []⟩,
   ⟨"body", "146", .inForce, []⟩,
   ⟨"body", "147", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "148", .inForce, []⟩,
   ⟨"body", "149", .inForce, []⟩,
   ⟨"body", "150", .inForce, []⟩,
   ⟨"body", "151", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "152", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "153", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "154", .inForce, []⟩,
   ⟨"body", "155", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "156", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "157", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "158", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "159", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "160", .inForce, []⟩,
   ⟨"body", "161", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "162", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "163", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "164", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "165", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "166", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "167", .inForce, []⟩,
   ⟨"body", "168", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "169", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "170", .inForce, []⟩,
   ⟨"body", "171", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "172", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/xiv", .inForce⟩, ⟨"2/xv", .inForce⟩, ⟨"2/xvi", .inForce⟩, ⟨"2/xvii", .inForce⟩, ⟨"2/xviii", .inForce⟩, ⟨"2/xix", .inForce⟩, ⟨"2/xx", .inForce⟩, ⟨"2/xxi", .inForce⟩]⟩,
   ⟨"body", "173", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "174", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "175", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "176", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "177", .inForce, []⟩,
   ⟨"body", "178", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "179", .inForce, []⟩,
   ⟨"body", "180", .inForce, []⟩,
   ⟨"body", "181", .inForce, []⟩,
   ⟨"body", "182", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "183", .inForce, []⟩]
def instr_927_sections_3 : List Section :=
  [⟨"body", "184", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4/expl", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "partONE", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩]⟩,
   ⟨"sch1", "partONE/1", .inForce, []⟩,
   ⟨"sch1", "partONE/2", .inForce, []⟩,
   ⟨"sch1", "partONE/3", .inForce, []⟩,
   ⟨"sch1", "partONE/4", .inForce, []⟩,
   ⟨"sch1", "partONE/5", .inForce, []⟩,
   ⟨"sch1", "partONE/6", .inForce, []⟩,
   ⟨"sch1", "partONE/7", .inForce, []⟩,
   ⟨"sch1", "partONE/8", .inForce, []⟩,
   ⟨"sch1", "partONE/9", .inForce, []⟩,
   ⟨"sch1", "partONE/10", .inForce, []⟩,
   ⟨"sch1", "partONE/11", .inForce, []⟩,
   ⟨"sch1", "partONE/12", .inForce, []⟩,
   ⟨"sch1", "partONE/13", .inForce, []⟩,
   ⟨"sch1", "partONE/14", .inForce, []⟩,
   ⟨"sch1", "partONE/15", .inForce, []⟩,
   ⟨"sch1", "partONE/16", .inForce, []⟩,
   ⟨"sch1", "partONE/17", .inForce, []⟩,
   ⟨"sch1", "partTWO", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"sch1", "partTWO/1", .inForce, []⟩,
   ⟨"sch1", "partTWO/2", .inForce, []⟩,
   ⟨"sch1", "partTWO/3", .inForce, []⟩,
   ⟨"sch1", "partTWO/4", .inForce, []⟩,
   ⟨"sch1", "partTWO/5", .inForce, []⟩,
   ⟨"sch1", "partTWO/6", .inForce, []⟩,
   ⟨"sch1", "partTWO/7", .inForce, []⟩]
def instr_927_sections : List Section :=
  instr_927_sections_0 ++ (instr_927_sections_1 ++ (instr_927_sections_2 ++ (instr_927_sections_3)))
def instr_927_defs : List String :=
  ["agricultural year", "arrears of land-revenue", "assessment circle", "Board of Revenue", "boundary mark", "commencement", "defaulter", "encumbrance", "estate", "holding", "land-lord", "land-owner", "land-revenue", "legal practitioner", "prescribed", "rates and cesses", "rent", "Revenue Court", "Revenue Officer", "survey mark", "Khasra number", "tenant", "tenancy", "Village Officer"]
def instr_927_internalRefs : List InternalRef :=
  [⟨"body:10", "16", "1", 15, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "2", 13, 1, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:25", "24", "", 23, 7, "body"⟩, ⟨"body:38", "37", "1", 36, 0, "body"⟩, ⟨"body:40", "40", "1", 39, 0, "body"⟩, ⟨"body:41", "39", "2/a", 38, 2, "body"⟩, ⟨"body:42", "42", "1", 41, 0, "body"⟩, ⟨"body:42", "42", "2", 41, 4, "body"⟩, ⟨"body:42", "42", "1", 41, 0, "body"⟩, ⟨"body:42", "42", "2", 41, 4, "body"⟩, ⟨"body:42", "42", "3", 41, 5, "body"⟩, ⟨"body:42", "42", "6", 41, 8, "body"⟩, ⟨"body:42", "42", "6", 41, 8, "body"⟩, ⟨"body:42", "42", "6", 41, 8, "body"⟩, ⟨"body:42", "42", "1", 41, 0, "body"⟩, ⟨"body:42", "42", "2", 41, 4, "body"⟩, ⟨"body:42", "42", "3", 41, 5, "body"⟩, ⟨"body:42", "42", "6", 41, 8, "body"⟩, ⟨"body:42", "42", "6", 41, 8, "body"⟩, ⟨"body:43", "42", "1", 41, 0, "body"⟩, ⟨"body:44", "45", "", 44, 3, "body"⟩, ⟨"body:44", "44", "2/a", 43, 2, "body"⟩, ⟨"body:44", "44", "3", 43, 5, "body"⟩, ⟨"body:45", "43", "a", 42, 0, "body"⟩, ⟨"body:47", "47", "1", 46, 0, "body"⟩, ⟨"body:48", "42", "", 41, 14, "body"⟩, ⟨"body:48", "47", "", 46, 2, "body"⟩, ⟨"body:50", "50", "1", 49, 0, "body"⟩, ⟨"body:51", "49", "", 48, 1, "body"⟩, ⟨"body:51", "50", "", 49, 6, "body"⟩, ⟨"body:56", "59", "", 58, 3, "body"⟩, ⟨"body:61", "60", "", 59, 2, "body"⟩, ⟨"body:61", "59", "2", 58, 1, "body"⟩, ⟨"body:61", "61", "3", 60, 2, "body"⟩, ⟨"body:61", "61", "4", 60, 4, "body"⟩, ⟨"body:61", "61", "4", 60, 4, "body"⟩, ⟨"body:61", "61", "1", 60, 0, "body"⟩, ⟨"body:61", "61", "3", 60, 2, "body"⟩, ⟨"body:61", "61", "3", 60, 2, "body"⟩, ⟨"body:61", "61", "3", 60, 2, "body"⟩, ⟨"body:63", "59", "", 58, 3, "body"⟩, ⟨"body:63", "26", "", 25, 0, "body"⟩, ⟨"body:63", "63", "3", 62, 2, "body"⟩, ⟨"body:63", "63", "2", 62, 1, "body"⟩, ⟨"body:64", "63", "1", 62, 0, "body"⟩, ⟨"body:64", "61", "1", 60, 0, "body"⟩, ⟨"body:64", "64", "1", 63, 0, "body"⟩, ⟨"body:66", "66", "1", 65, 0, "body"⟩, ⟨"body:67", "61", "", 60, 6, "body"⟩, ⟨"body:67", "61", "", 60, 6, "body"⟩, ⟨"body:69", "62", "", 61, 2, "body"⟩, ⟨"body:70", "64", "", 63, 3, "body"⟩, ⟨"body:70", "65", "", 64, 0, "body"⟩, ⟨"body:70", "49", "", 48, 1, "body"⟩, ⟨"body:70", "50", "", 49, 6, "body"⟩, ⟨"body:70", "73", "", 72, 1, "body"⟩, ⟨"body:71", "72", "", 71, 0, "body"⟩, ⟨"body:71", "61", "3", 60, 2, "body"⟩, ⟨"body:72", "71", "", 70, 5, "body"⟩, ⟨"body:80", "81", "", 80, 1, "body"⟩, ⟨"body:80", "82", "", 81, 10, "body"⟩, ⟨"body:80", "83", "", 82, 3, "body"⟩, ⟨"body:80", "88", "", 87, 4, "body"⟩, ⟨"body:80", "90", "", 89, 6, "body"⟩, ⟨"body:82", "81", "", 80, 1, "body"⟩, ⟨"body:82", "24", "1", 23, 0, "body"⟩, ⟨"body:82", "24", "2", 23, 1, "body"⟩, ⟨"body:82", "24", "3", 23, 4, "body"⟩, ⟨"body:82", "82", "1", 81, 0, "body"⟩, ⟨"body:82", "82", "1", 81, 0, "body"⟩, ⟨"body:82", "82", "8/b", 81, 9, "body"⟩, ⟨"body:82", "82", "3", 81, 2, "body"⟩, ⟨"body:82", "82", "5", 81, 4, "body"⟩, ⟨"body:84", "80", "b", 79, 1, "body"⟩, ⟨"body:84", "80", "c", 79, 2, "body"⟩, ⟨"body:85", "84", "", 83, 6, "body"⟩, ⟨"body:86", "85", "", 84, 4, "body"⟩, ⟨"body:86", "86", "1", 85, 0, "body"⟩, ⟨"body:87", "85", "", 84, 4, "body"⟩, ⟨"body:87", "86", "", 85, 10, "body"⟩, ⟨"body:88", "85", "", 84, 4, "body"⟩, ⟨"body:88", "86", "", 85, 10, "body"⟩, ⟨"body:89", "88", "", 87, 4, "body"⟩, ⟨"body:89", "89", "1", 88, 0, "body"⟩, ⟨"body:91", "79", "", 78, 0, "body"⟩, ⟨"body:92", "89", "2/b", 88, 3, "body"⟩, ⟨"body:92", "92", "1/a", 91, 1, "body"⟩, ⟨"body:93", "92", "", 91, 7, "body"⟩, ⟨"body:94", "26", "", 25, 0, "body"⟩, ⟨"body:97", "76", "", 75, 2, "body"⟩, ⟨"body:99", "98", "", 97, 0, "body"⟩, ⟨"body:101", "100", "", 99, 0, "body"⟩, ⟨"body:101", "98", "", 97, 0, "body"⟩, ⟨"body:103", "103", "1", 102, 0, "body"⟩, ⟨"body:104", "103", "", 102, 2, "body"⟩, ⟨"body:106", "96", "", 95, 0, "body"⟩, ⟨"body:106", "101", "", 100, 0, "body"⟩, ⟨"body:106", "104", "", 103, 2, "body"⟩, ⟨"body:106", "94", "", 93, 3, "body"⟩, ⟨"body:107", "89", "2/b", 88, 3, "body"⟩, ⟨"body:108", "92", "", 91, 7, "body"⟩, ⟨"body:108", "93", "", 92, 0, "body"⟩, ⟨"body:108", "94", "", 93, 3, "body"⟩, ⟨"body:108", "95", "", 94, 2, "body"⟩, ⟨"body:108", "96", "", 95, 0, "body"⟩, ⟨"body:108", "97", "", 96, 0, "body"⟩, ⟨"body:108", "103", "", 102, 2, "body"⟩, ⟨"body:108", "104", "", 103, 2, "body"⟩, ⟨"body:108", "105", "", 104, 0, "body"⟩, ⟨"body:108", "103", "", 102, 2, "body"⟩, ⟨"body:108", "104", "", 103, 2, "body"⟩, ⟨"body:108", "95", "", 94, 2, "body"⟩, ⟨"body:111", "111", "1", 110, 0, "body"⟩, ⟨"body:112", "27", "", 26, 2, "body"⟩, ⟨"body:112", "111", "", 110, 3, "body"⟩, ⟨"body:113", "36", "", 35, 0, "body"⟩, ⟨"body:114", "49", "", 48, 1, "body"⟩, ⟨"body:114", "50", "", 49, 6, "body"⟩, ⟨"body:115", "90", "", 89, 6, "body"⟩, ⟨"body:117", "117", "1", 117, 0, "body"⟩, ⟨"body:118", "55", "c", 54, 2, "body"⟩, ⟨"body:118", "116", "", 116, 3, "body"⟩, ⟨"body:120", "30", "", 29, 1, "body"⟩, ⟨"body:123", "121", "", 121, 2, "body"⟩, ⟨"body:123", "124", "", 124, 4, "body"⟩, ⟨"body:123", "125", "", 125, 0, "body"⟩, ⟨"body:123", "126", "", 126, 10, "body"⟩, ⟨"body:123", "123", "1", 123, 0, "body"⟩, ⟨"body:124", "123", "", 123, 5, "body"⟩, ⟨"body:124", "125", "", 125, 0, "body"⟩, ⟨"body:124", "126", "", 126, 10, "body"⟩, ⟨"body:124", "127", "", 127, 0, "body"⟩, ⟨"body:124", "124", "1", 124, 0, "body"⟩, ⟨"body:124", "124", "2", 124, 1, "body"⟩, ⟨"body:124", "124", "2", 124, 1, "body"⟩, ⟨"body:125", "124", "2", 124, 1, "body"⟩, ⟨"body:126", "125", "", 125, 0, "body"⟩, ⟨"body:126", "124", "2", 124, 1, "body"⟩, ⟨"body:126", "124", "2", 124, 1, "body"⟩, ⟨"body:126", "126", "1", 126, 0, "body"⟩, ⟨"body:127", "124", "", 124, 4, "body"⟩, ⟨"body:127", "125", "", 125, 0, "body"⟩, ⟨"body:127", "126", "", 126, 10, "body"⟩, ⟨"body:127", "124", "2", 124, 1, "body"⟩, ⟨"body:128", "124", "", 124, 4, "body"⟩, ⟨"body:128", "125", "", 125, 0, "body"⟩, ⟨"body:128", "126", "", 126, 10, "body"⟩, ⟨"body:128", "127", "", 127, 0, "body"⟩, ⟨"body:130", "129", "", 129, 3, "body"⟩, ⟨"body:133", "133", "1", 133, 0, "body"⟩, ⟨"body:136", "135", "", 135, 3, "body"⟩, ⟨"body:137", "135", "", 135, 3, "body"⟩, ⟨"body:140", "139", "", 139, 0, "body"⟩, ⟨"body:142", "142", "1", 142, 0, "body"⟩, ⟨"body:142", "142", "3", 142, 2, "body"⟩, ⟨"body:143", "136", "b", 136, 1, "body"⟩, ⟨"body:144", "67", "1", 66, 0, "body"⟩, ⟨"body:144", "144", "1", 144, 0, "body"⟩, ⟨"body:146", "145", "", 145, 0, "body"⟩, ⟨"body:147", "143", "", 143, 0, "body"⟩, ⟨"body:147", "144", "", 144, 3, "body"⟩, ⟨"body:147", "145", "", 145, 0, "body"⟩, ⟨"body:147", "146", "", 146, 0, "body"⟩, ⟨"body:151", "67", "", 66, 5, "body"⟩, ⟨"body:153", "153", "2", 153, 1, "body"⟩, ⟨"body:155", "153", "1", 153, 0, "body"⟩, ⟨"body:155", "153", "2", 153, 1, "body"⟩, ⟨"body:155", "154", "", 154, 0, "body"⟩, ⟨"body:156", "156", "1", 156, 0, "body"⟩, ⟨"body:158", "158", "1", 158, 0, "body"⟩, ⟨"body:159", "159", "1", 159, 0, "body"⟩, ⟨"body:162", "161", "", 161, 10, "body"⟩, ⟨"body:163", "163", "1", 163, 0, "body"⟩, ⟨"body:163", "163", "2", 163, 1, "body"⟩, ⟨"body:164", "164", "1", 164, 0, "body"⟩, ⟨"body:164", "164", "2", 164, 1, "body"⟩, ⟨"body:164", "164", "3", 164, 2, "body"⟩, ⟨"body:165", "165", "1", 165, 0, "body"⟩, ⟨"body:172", "172", "1", 172, 0, "body"⟩, ⟨"body:173", "40", "", 39, 3, "body"⟩, ⟨"body:173", "59", "", 58, 3, "body"⟩, ⟨"body:173", "173", "1", 173, 0, "body"⟩, ⟨"body:175", "26", "", 25, 0, "body"⟩, ⟨"body:178", "178", "1", 178, 0, "body"⟩, ⟨"body:179", "164", "", 164, 5, "body"⟩, ⟨"body:184", "184", "2", 184, 1, "body"⟩, ⟨"body:184", "184", "4/b/i", 184, 8, "body"⟩, ⟨"body:184", "184", "4", 184, 5, "body"⟩]
def instr_927_externalRefs_0 : List (String × String × Nat) :=
  [("body:4", "West Pakistan Board of Revenue Act, 1957", 962), ("body:4", "Legal Practitioners Act, 1879", 962), ("body:22", "ACT-V-1908", 165), ("body:22", "ACT-V-1908", 165), ("body:27", "ACT-XLV-1860", 399), ("body:27", "ACT-XLV-1860", 399), ("body:27", "ACT-XLV-1860", 399), ("body:50", "Punjab Land Revenue Act, 1887", 962), ("body:50", "Bombay Land Revenue Code, 1879", 962), ("body:50", "Sind Land Revenue Code, 1879", 962), ("body:51", "ACT-I-1894", 5), ("body:53", "ACT-I-1877", 1), ("body:56", "ACT-V-1958", 172), ("body:72", "West Pakistan General Clauses Act, 1956", 962), ("body:117", "ACT-XVI-1927", 434), ("body:126", "ACT-I-1894", 5), ("body:126", "ACT-I-1894", 5), ("body:134", "ACT-XLV-1860", 399), ("body:137", "West Pakistan Land Reforms Regulation, 1959", 962), ("body:141", "ACT-V-1908", 165), ("body:160", "ACT-X-1940", 265), ("body:173", "Colonization of Government Lands (Punjab) Act, 1912", 962), ("body:173", "ORD-II-1962", 676), ("body:174", "ORD-II-1962", 676), ("body:175", "Punjab Land Revenue Act, 1887", 962), ("body:178", "Companies Act, 1913", 962), ("body:184", "Bombay Land Revenue Code, 1879", 962), ("body:184", "Sind Land Revenue Code, 1879", 962), ("body:184", "Colonization of Government Lands (Punjab) Act, 1912", 962), ("body:184", "Colonization of Government Lands (Punjab) Act, 1912", 962), ("sch1:partONE/1", "Punjab Riverain Boundaries Act, 1899", 962), ("sch1:partONE/2", "Punjab Lands Revenue (Amendment) Act, 1912", 962), ("sch1:partONE/3", "Punjab Land-Revenue (Amendment) Act, 1928", 962), ("sch1:partONE/4", "Punjab Land-Revenue (Amendment) Act, 1929", 962), ("sch1:partONE/5", "Punjab Land-Revenue (Amendment) Act, 1934", 962), ("sch1:partONE/6", "Punjab Land-Revenue (North-West Frontier Province Amendment) Act, 1935", 962), ("sch1:partONE/7", "Punjab Land-Revenue (Amendment) Act, 1950", 962), ("sch1:partONE/8", "Punjab Land-Revenue (Second Amendment) Act, 1950", 962), ("sch1:partONE/9", "Punjab Land-Revenue (North-West Frontier Province Amendment) Act, 1954", 962), ("sch1:partONE/10", "Punjab Land-Revenue (Amendment) Act, 1955", 962), ("sch1:partONE/11", "Punjab Land-Revenue (Amendment) Act 1955", 962), ("sch1:partONE/12", "West Pakistan (Punjab Land-Revenue Act) (Amendment) Act, 1956", 962), ("sch1:partONE/13", "Punjab Land-Revenue (West Pakistan Amendment) Ordinance, 1959", 962), ("sch1:partONE/14", "West Pakistan Determination of Land-Revenue and Water-Rate Ordinance, 1959", 962), ("sch1:partONE/15", "Punjab Land-Revenue (West Pakistan Amendment) Ordinance, 1962", 962), ("sch1:partONE/16", "Punjab Land-Revenue (West Pakistan Amendment) Ordinance, 1962", 962), ("sch1:partONE/17", "Punjab Land-Revenue (West Pakistan Amendment) Ordinance, 1963", 962), ("sch1:partTWO/1", "ACT-X-1876", 258), ("sch1:partTWO/2", "Bombay Land-Revenue Code, 1879", 962), ("sch1:partTWO/3", "Sind Land Revenue Code, 1879", 962), ("sch1:partTWO/4", "Sind Village Officers Act, 1881", 962), ("sch1:partTWO/5", "Punjab Land-Revenue Act, 1887", 962), ("sch1:partTWO/6", "Punjab Land-Revenue Act, 1887", 962)]
def instr_927_externalRefs_1 : List (String × String × Nat) :=
  [("sch1:partTWO/7", "Punjab Land-Revenue Act, 1887", 962)]
def instr_927_externalRefs : List (String × String × Nat) :=
  instr_927_externalRefs_0 ++ (instr_927_externalRefs_1)
def instr_927_defRefs : List (String × String × Nat) :=
  []
def instr_927 : Instr :=
  { code := "ACT-XVII-1967",
    title := "West Pakistan Land-Revenue Act, 1967",
    year := 1967,
    sections := instr_927_sections,
    defs := instr_927_defs,
    internalRefs := instr_927_internalRefs,
    externalRefs := instr_927_externalRefs,
    defRefs := instr_927_defRefs }
theorem instr_927_missing_sec : internalMissingSectionFaults instr_927 = [] := by decide +kernel
theorem instr_927_omitted_sec : internalOmittedSectionFaults instr_927 = [] := by decide +kernel
theorem instr_927_missing_sub : internalMissingSubFaults instr_927 = [("body:44", "44", "3")] := by decide +kernel
theorem instr_927_omitted_sub : internalOmittedSubFaults instr_927 = [] := by decide +kernel
def instr_927_external_expected_0 : List (String × String) :=
  [("body:4", "West Pakistan Board of Revenue Act, 1957"), ("body:4", "Legal Practitioners Act, 1879"), ("body:50", "Punjab Land Revenue Act, 1887"), ("body:50", "Bombay Land Revenue Code, 1879"), ("body:50", "Sind Land Revenue Code, 1879"), ("body:72", "West Pakistan General Clauses Act, 1956"), ("body:137", "West Pakistan Land Reforms Regulation, 1959"), ("body:173", "Colonization of Government Lands (Punjab) Act, 1912"), ("body:175", "Punjab Land Revenue Act, 1887"), ("body:178", "Companies Act, 1913"), ("body:184", "Bombay Land Revenue Code, 1879"), ("body:184", "Sind Land Revenue Code, 1879"), ("body:184", "Colonization of Government Lands (Punjab) Act, 1912"), ("body:184", "Colonization of Government Lands (Punjab) Act, 1912"), ("sch1:partONE/1", "Punjab Riverain Boundaries Act, 1899"), ("sch1:partONE/2", "Punjab Lands Revenue (Amendment) Act, 1912"), ("sch1:partONE/3", "Punjab Land-Revenue (Amendment) Act, 1928"), ("sch1:partONE/4", "Punjab Land-Revenue (Amendment) Act, 1929"), ("sch1:partONE/5", "Punjab Land-Revenue (Amendment) Act, 1934"), ("sch1:partONE/6", "Punjab Land-Revenue (North-West Frontier Province Amendment) Act, 1935"), ("sch1:partONE/7", "Punjab Land-Revenue (Amendment) Act, 1950"), ("sch1:partONE/8", "Punjab Land-Revenue (Second Amendment) Act, 1950"), ("sch1:partONE/9", "Punjab Land-Revenue (North-West Frontier Province Amendment) Act, 1954"), ("sch1:partONE/10", "Punjab Land-Revenue (Amendment) Act, 1955"), ("sch1:partONE/11", "Punjab Land-Revenue (Amendment) Act 1955"), ("sch1:partONE/12", "West Pakistan (Punjab Land-Revenue Act) (Amendment) Act, 1956"), ("sch1:partONE/13", "Punjab Land-Revenue (West Pakistan Amendment) Ordinance, 1959"), ("sch1:partONE/14", "West Pakistan Determination of Land-Revenue and Water-Rate Ordinance, 1959"), ("sch1:partONE/15", "Punjab Land-Revenue (West Pakistan Amendment) Ordinance, 1962"), ("sch1:partONE/16", "Punjab Land-Revenue (West Pakistan Amendment) Ordinance, 1962"), ("sch1:partONE/17", "Punjab Land-Revenue (West Pakistan Amendment) Ordinance, 1963"), ("sch1:partTWO/2", "Bombay Land-Revenue Code, 1879"), ("sch1:partTWO/3", "Sind Land Revenue Code, 1879"), ("sch1:partTWO/4", "Sind Village Officers Act, 1881"), ("sch1:partTWO/5", "Punjab Land-Revenue Act, 1887"), ("sch1:partTWO/6", "Punjab Land-Revenue Act, 1887")]
theorem instr_927_external_0 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_927_externalRefs_0, []⟩ = instr_927_external_expected_0 := by decide +kernel
def instr_927_external_expected_1 : List (String × String) :=
  [("sch1:partTWO/7", "Punjab Land-Revenue Act, 1887")]
theorem instr_927_external_1 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_927_externalRefs_1, []⟩ = instr_927_external_expected_1 := by decide +kernel
theorem instr_927_external : externalFaults statuteIndex statuteIndexTree instr_927 = instr_927_external_expected_0 ++ (instr_927_external_expected_1) :=
  ((splitExternal statuteIndex statuteIndexTree instr_927 instr_927_externalRefs_0 (instr_927_externalRefs_1) rfl).trans
    (appEq instr_927_external_0 instr_927_external_1))
theorem instr_927_defrefs : defRefFaults instr_927 = [] := by decide +kernel
theorem instr_927_dup_secs : duplicateSectionKeys instr_927 = [] := by decide +kernel
def instr_927_dup_subs_expected_0 : List (String × String) := [("body:44", "2")]
theorem instr_927_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_927_sections_0, [], [], [], []⟩ = instr_927_dup_subs_expected_0 := by decide +kernel
def instr_927_dup_subs_expected_1 : List (String × String) := []
theorem instr_927_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_927_sections_1, [], [], [], []⟩ = instr_927_dup_subs_expected_1 := by decide +kernel
def instr_927_dup_subs_expected_2 : List (String × String) := [("body:161", "1")]
theorem instr_927_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_927_sections_2, [], [], [], []⟩ = instr_927_dup_subs_expected_2 := by decide +kernel
def instr_927_dup_subs_expected_3 : List (String × String) := [("body:184", "3/a")]
theorem instr_927_dup_subs_3 : duplicateSubPaths ⟨"", "", 0, instr_927_sections_3, [], [], [], []⟩ = instr_927_dup_subs_expected_3 := by decide +kernel
theorem instr_927_dup_subs : duplicateSubPaths instr_927 = instr_927_dup_subs_expected_0 ++ (instr_927_dup_subs_expected_1 ++ (instr_927_dup_subs_expected_2 ++ (instr_927_dup_subs_expected_3))) := ((splitDupSub instr_927_sections_0 (instr_927_sections_1 ++ (instr_927_sections_2 ++ (instr_927_sections_3)))).trans (appEq instr_927_dup_subs_0 ((splitDupSub instr_927_sections_1 (instr_927_sections_2 ++ (instr_927_sections_3))).trans (appEq instr_927_dup_subs_1 ((splitDupSub instr_927_sections_2 (instr_927_sections_3)).trans (appEq instr_927_dup_subs_2 instr_927_dup_subs_3))))))
theorem instr_927_body_gaps : bodySectionGaps instr_927 = [] := by decide +kernel

-- ORD-XXXI-1960: West Pakistan Maintenance of Public Order Ordinance, 1960
def instr_928_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Government", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/f/i", .inForce⟩, ⟨"1/f/ii", .omitted⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_928_defs : List String :=
  ["Code", "Government"]
def instr_928_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "7", 2, 15, "body"⟩, ⟨"body:3", "3", "7", 2, 15, "body"⟩, ⟨"body:3", "3", "2", 2, 4, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "6", 2, 12, "body"⟩, ⟨"body:3", "3", "2", 2, 4, "body"⟩, ⟨"body:4", "3", "", 2, 21, "body"⟩, ⟨"body:5", "3", "5", 2, 11, "body"⟩, ⟨"body:5", "3", "", 2, 21, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "1/a", 4, 1, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "1/b", 4, 2, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "6", "1/e", 5, 5, "body"⟩, ⟨"body:6", "6", "1/a", 5, 1, "body"⟩, ⟨"body:6", "6", "1/c", 5, 3, "body"⟩, ⟨"body:6", "6", "1/d", 5, 4, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:9", "9", "1/b", 8, 2, "body"⟩, ⟨"body:9", "9", "1/c", 8, 3, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "2", 8, 4, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:12", "12", "2", 11, 1, "body"⟩, ⟨"body:17", "7", "", 6, 4, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:20A", "5", "5", 4, 10, "body"⟩, ⟨"body:20A", "5", "1/a", 4, 1, "body"⟩, ⟨"body:20A", "5", "1/c", 4, 3, "body"⟩, ⟨"body:20A", "5", "1/d", 4, 4, "body"⟩, ⟨"body:20A", "5", "1/e", 4, 5, "body"⟩, ⟨"body:20A", "3", "5", 2, 11, "body"⟩, ⟨"body:20A", "6", "3", 5, 12, "body"⟩, ⟨"body:20A", "7", "2", 6, 2, "body"⟩, ⟨"body:20A", "3", "5", 2, 11, "body"⟩, ⟨"body:21", "21", "1", 21, 0, "body"⟩, ⟨"body:26", "3", "1", 2, 0, "body"⟩]
def instr_928_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:3", "Hoarding and Black-market Act, 1948", 962), ("body:3", "Sea Customs Act, 1878", 962), ("body:3", "Land Customs Act, 1924", 962), ("body:17", "Sea Customs Act, 1878", 962), ("body:20", "ACT-IX-1890", 104), ("body:20", "ACT-XIII-1885", 320), ("body:28", "Baluchistan Public Safety Regulation, 1947", 962), ("body:28", "Baluchistan Public Safety Regulation, 1947", 962), ("body:28", "Baluchistan Public Safety Regulation, 1947", 962), ("body:28", "Baluchistan Public Safety Regulation, 1947", 962), ("body:28", "Baluchistan Public Safety Regulation, 1947", 962), ("body:28", "Baluchistan Public Safety Regulation, 1947", 962), ("body:28", "Baluchistan Public Safety Regulation, 1947", 962), ("body:28", "Baluchistan Public Safety Regulation, 1947", 962), ("body:28", "Baluchistan Public Safety Regulation, 1947", 962), ("body:28", "Baluchistan Public Safety Regulation, 1947", 962), ("body:28", "Baluchistan Public Safety Regulation, 1947", 962), ("body:28", "Bahawalpur State Public Security Act, 1944", 962), ("body:28", "North-West Frontier Province Public Safety Act, 1948", 962), ("body:28", "Punjab Public Safety Act, 1949", 962), ("body:28", "Khairpur Pubic Order and Detention Khairpur Act, 1954", 962), ("body:28", "Sind State Prisoners Regulation, 1827", 962)]
def instr_928_defRefs : List (String × String × Nat) :=
  []
def instr_928 : Instr :=
  { code := "ORD-XXXI-1960",
    title := "West Pakistan Maintenance of Public Order Ordinance, 1960",
    year := 1960,
    sections := instr_928_sections,
    defs := instr_928_defs,
    internalRefs := instr_928_internalRefs,
    externalRefs := instr_928_externalRefs,
    defRefs := instr_928_defRefs }
theorem instr_928_missing_sec : internalMissingSectionFaults instr_928 = [] := by decide +kernel
theorem instr_928_omitted_sec : internalOmittedSectionFaults instr_928 = [] := by decide +kernel
theorem instr_928_missing_sub : internalMissingSubFaults instr_928 = [] := by decide +kernel
theorem instr_928_omitted_sub : internalOmittedSubFaults instr_928 = [] := by decide +kernel
theorem instr_928_external : externalFaults statuteIndex statuteIndexTree instr_928 = [("body:3", "Hoarding and Black-market Act, 1948"), ("body:3", "Sea Customs Act, 1878"), ("body:3", "Land Customs Act, 1924"), ("body:17", "Sea Customs Act, 1878"), ("body:28", "Baluchistan Public Safety Regulation, 1947"), ("body:28", "Baluchistan Public Safety Regulation, 1947"), ("body:28", "Baluchistan Public Safety Regulation, 1947"), ("body:28", "Baluchistan Public Safety Regulation, 1947"), ("body:28", "Baluchistan Public Safety Regulation, 1947"), ("body:28", "Baluchistan Public Safety Regulation, 1947"), ("body:28", "Baluchistan Public Safety Regulation, 1947"), ("body:28", "Baluchistan Public Safety Regulation, 1947"), ("body:28", "Baluchistan Public Safety Regulation, 1947"), ("body:28", "Baluchistan Public Safety Regulation, 1947"), ("body:28", "Baluchistan Public Safety Regulation, 1947"), ("body:28", "Bahawalpur State Public Security Act, 1944"), ("body:28", "North-West Frontier Province Public Safety Act, 1948"), ("body:28", "Punjab Public Safety Act, 1949"), ("body:28", "Khairpur Pubic Order and Detention Khairpur Act, 1954"), ("body:28", "Sind State Prisoners Regulation, 1827")] := by decide +kernel
theorem instr_928_defrefs : defRefFaults instr_928 = [] := by decide +kernel
theorem instr_928_dup_secs : duplicateSectionKeys instr_928 = [] := by decide +kernel
theorem instr_928_dup_subs : duplicateSubPaths instr_928 = [("body:5", "5")] := by decide +kernel
theorem instr_928_body_gaps : bodySectionGaps instr_928 = [] := by decide +kernel

-- ORD-XXXII-1958: West Pakistan Maternity Benefit Ordinance, 1958
def instr_929_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:child", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Director of Labour Welfare", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:employer", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Establishment", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:Inspector of Factories", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:maternity benefit", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:medical practitioner", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:still-born child", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/aa", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_929_defs : List String :=
  ["child", "Director of Labour Welfare", "employer", "Establishment", "Government", "Inspector of Factories", "maternity benefit", "medical practitioner", "still-born child"]
def instr_929_internalRefs : List InternalRef :=
  [⟨"body:5", "6", "", 5, 2, "body"⟩, ⟨"body:5", "5", "1/a", 4, 1, "body"⟩, ⟨"body:5", "5", "1/a", 4, 1, "body"⟩, ⟨"body:5", "5", "3", 4, 4, "body"⟩, ⟨"body:6", "4", "1", 3, 0, "body"⟩, ⟨"body:6", "5", "3/i", 4, 5, "body"⟩, ⟨"body:7", "7", "2/a", 6, 2, "body"⟩, ⟨"body:8", "5", "", 4, 10, "body"⟩, ⟨"body:10", "10", "2", 9, 1, "body"⟩, ⟨"body:13", "5", "1/a", 4, 1, "body"⟩, ⟨"body:13", "5", "1/b", 4, 2, "body"⟩, ⟨"body:13", "7", "2", 6, 1, "body"⟩, ⟨"body:13", "10", "2", 9, 1, "body"⟩, ⟨"body:13", "11", "", 10, 0, "body"⟩]
def instr_929_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXV-1934", 550), ("body:2", "ACT-IV-1936", 84), ("body:2", "ACT-XXV-1934", 550), ("body:13", "ACT-XXV-1934", 550), ("body:15", "Sind Maternity Benefit Act, 1929", 962), ("body:15", "Bombay Maternity Benefit Act, 1929", 962), ("body:15", "Punjab Maternity Benefit Act, 1943", 962)]
def instr_929_defRefs : List (String × String × Nat) :=
  []
def instr_929 : Instr :=
  { code := "ORD-XXXII-1958",
    title := "West Pakistan Maternity Benefit Ordinance, 1958",
    year := 1958,
    sections := instr_929_sections,
    defs := instr_929_defs,
    internalRefs := instr_929_internalRefs,
    externalRefs := instr_929_externalRefs,
    defRefs := instr_929_defRefs }
theorem instr_929_missing_sec : internalMissingSectionFaults instr_929 = [] := by decide +kernel
theorem instr_929_omitted_sec : internalOmittedSectionFaults instr_929 = [] := by decide +kernel
theorem instr_929_missing_sub : internalMissingSubFaults instr_929 = [] := by decide +kernel
theorem instr_929_omitted_sub : internalOmittedSubFaults instr_929 = [] := by decide +kernel
theorem instr_929_external : externalFaults statuteIndex statuteIndexTree instr_929 = [("body:15", "Sind Maternity Benefit Act, 1929"), ("body:15", "Bombay Maternity Benefit Act, 1929"), ("body:15", "Punjab Maternity Benefit Act, 1943")] := by decide +kernel
theorem instr_929_defrefs : defRefFaults instr_929 = [] := by decide +kernel
theorem instr_929_dup_secs : duplicateSectionKeys instr_929 = [] := by decide +kernel
theorem instr_929_dup_subs : duplicateSubPaths instr_929 = [("body:2", "1")] := by decide +kernel
theorem instr_929_body_gaps : bodySectionGaps instr_929 = [] := by decide +kernel

-- ACT-XXXII-1958: West Pakistan Motor Vehicles Taxation Act, 1958
def instr_930_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Licensing officer", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:motor vehicle", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:tax", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:token", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Deputy Director", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, [⟨"prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1", .inForce⟩]⟩]
def instr_930_defs : List String :=
  ["Government", "Licensing officer", "motor vehicle", "prescribed", "tax", "token", "Director", "Deputy Director"]
def instr_930_internalRefs : List InternalRef :=
  [⟨"body:4", "17", "1", 16, 0, "body"⟩, ⟨"body:10", "8", "", 7, 5, "body"⟩, ⟨"body:10", "9", "", 8, 2, "body"⟩, ⟨"body:10", "11", "", 10, 2, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:15", "3", "1", 2, 0, "body"⟩, ⟨"sch1:3", "3", "", 2, 4, "body"⟩]
def instr_930_externalRefs : List (String × String × Nat) :=
  [("body:17", "Punjab Motor Vehicles Taxation Act, 1924", 962), ("body:17", "North-West Frontier Province Motor Vehicles Taxation Act, 1936", 962), ("body:17", "Sind Motor Vehicles Tax Act, 1939", 962), ("body:17", "Punjab Motor Vehicles Taxation Act, 1924", 962), ("body:17", "Sind Motor Vehicles Tax Act, 1939", 962), ("body:17", "Sind Motor Vehicles Tax Act, 1939", 962)]
def instr_930_defRefs : List (String × String × Nat) :=
  []
def instr_930 : Instr :=
  { code := "ACT-XXXII-1958",
    title := "West Pakistan Motor Vehicles Taxation Act, 1958",
    year := 1958,
    sections := instr_930_sections,
    defs := instr_930_defs,
    internalRefs := instr_930_internalRefs,
    externalRefs := instr_930_externalRefs,
    defRefs := instr_930_defRefs }
theorem instr_930_missing_sec : internalMissingSectionFaults instr_930 = [] := by decide +kernel
theorem instr_930_omitted_sec : internalOmittedSectionFaults instr_930 = [] := by decide +kernel
theorem instr_930_missing_sub : internalMissingSubFaults instr_930 = [] := by decide +kernel
theorem instr_930_omitted_sub : internalOmittedSubFaults instr_930 = [] := by decide +kernel
theorem instr_930_external : externalFaults statuteIndex statuteIndexTree instr_930 = [("body:17", "Punjab Motor Vehicles Taxation Act, 1924"), ("body:17", "North-West Frontier Province Motor Vehicles Taxation Act, 1936"), ("body:17", "Sind Motor Vehicles Tax Act, 1939"), ("body:17", "Punjab Motor Vehicles Taxation Act, 1924"), ("body:17", "Sind Motor Vehicles Tax Act, 1939"), ("body:17", "Sind Motor Vehicles Tax Act, 1939")] := by decide +kernel
theorem instr_930_defrefs : defRefFaults instr_930 = [] := by decide +kernel
theorem instr_930_dup_secs : duplicateSectionKeys instr_930 = [] := by decide +kernel
theorem instr_930_dup_subs : duplicateSubPaths instr_930 = [("sch1:3", "1"), ("sch1:3", "1"), ("sch1:3", "1")] := by decide +kernel
theorem instr_930_body_gaps : bodySectionGaps instr_930 = [] := by decide +kernel

-- ACT-V-1962: West Pakistan Muslim Personal Law (Shariat) Application Act, 1962
def instr_931_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .omitted⟩]⟩]
def instr_931_defs : List String :=
  []
def instr_931_internalRefs : List InternalRef :=
  [⟨"body:5", "3", "", 2, 1, "body"⟩, ⟨"body:5", "4", "", 3, 0, "body"⟩, ⟨"body:6", "3", "", 2, 1, "body"⟩, ⟨"body:6", "4", "", 3, 0, "body"⟩, ⟨"body:6", "5", "", 4, 1, "body"⟩]
def instr_931_externalRefs : List (String × String × Nat) :=
  [("body:7", "Punjab Limitation (Custom) Act, 1920", 962), ("body:7", "Punjab Custom (Power to Contest) Act, 1920", 962), ("body:7", "Muslim Personal Law (Shariat) Application Act, 1937", 962), ("body:7", "North-West Frontier Province Muslim Personal Law (Shariat) Application Act, 1935", 962), ("body:7", "Punjab Muslim Personal Law (Shariat) Application Act, 1948", 962), ("body:7", "Muslim Personal Law (Shariat) Application (Sind Amendment) Act, 1950", 962), ("body:7", "Bahawalpur State Shariat (Muslim Personal Law) Application Act, 1951", 962), ("body:7", "Khairpur State Muslim Female Inheritance (Removal of Customs) Act, 1952", 962)]
def instr_931_defRefs : List (String × String × Nat) :=
  []
def instr_931 : Instr :=
  { code := "ACT-V-1962",
    title := "West Pakistan Muslim Personal Law (Shariat) Application Act, 1962",
    year := 1962,
    sections := instr_931_sections,
    defs := instr_931_defs,
    internalRefs := instr_931_internalRefs,
    externalRefs := instr_931_externalRefs,
    defRefs := instr_931_defRefs }
theorem instr_931_missing_sec : internalMissingSectionFaults instr_931 = [] := by decide +kernel
theorem instr_931_omitted_sec : internalOmittedSectionFaults instr_931 = [] := by decide +kernel
theorem instr_931_missing_sub : internalMissingSubFaults instr_931 = [] := by decide +kernel
theorem instr_931_omitted_sub : internalOmittedSubFaults instr_931 = [] := by decide +kernel
theorem instr_931_external : externalFaults statuteIndex statuteIndexTree instr_931 = [("body:7", "Punjab Limitation (Custom) Act, 1920"), ("body:7", "Punjab Custom (Power to Contest) Act, 1920"), ("body:7", "Muslim Personal Law (Shariat) Application Act, 1937"), ("body:7", "North-West Frontier Province Muslim Personal Law (Shariat) Application Act, 1935"), ("body:7", "Punjab Muslim Personal Law (Shariat) Application Act, 1948"), ("body:7", "Muslim Personal Law (Shariat) Application (Sind Amendment) Act, 1950"), ("body:7", "Bahawalpur State Shariat (Muslim Personal Law) Application Act, 1951"), ("body:7", "Khairpur State Muslim Female Inheritance (Removal of Customs) Act, 1952")] := by decide +kernel
theorem instr_931_defrefs : defRefFaults instr_931 = [] := by decide +kernel
theorem instr_931_dup_secs : duplicateSectionKeys instr_931 = [] := by decide +kernel
theorem instr_931_dup_subs : duplicateSubPaths instr_931 = [] := by decide +kernel
theorem instr_931_body_gaps : bodySectionGaps instr_931 = [] := by decide +kernel

-- ACT-XXXIII-1958: West Pakistan National Calamities (Prevention and Relief) Act, 1958
def instr_932_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Relief Commissioner", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "3A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/j/i", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩]
def instr_932_defs : List String :=
  ["Relief Commissioner", "Government", "Prescribed"]
def instr_932_internalRefs : List InternalRef :=
  [⟨"body:2", "3A", "", 3, 4, "body"⟩, ⟨"body:4", "3", "", 2, 0, "body"⟩, ⟨"body:7", "3", "", 2, 0, "body"⟩, ⟨"body:7", "7", "1", 7, 0, "body"⟩, ⟨"body:11", "11", "1", 11, 0, "body"⟩]
def instr_932_externalRefs : List (String × String × Nat) :=
  [("body:3A", "ACT-V-1898", 164), ("body:6", "ACT-XLV-1860", 399), ("body:6", "ACT-V-1898", 164), ("body:7", "ACT-XLV-1860", 399), ("body:12", "Punjab National Calamities (Prevention and Relief) Act, 1951", 962), ("body:12", "Khairpur National Calamities (Prevention and Relief) Act, 1954", 962), ("body:12", "West Pakistan National Calamities (Prevention and Relief) Ordinance, 1956", 962)]
def instr_932_defRefs : List (String × String × Nat) :=
  []
def instr_932 : Instr :=
  { code := "ACT-XXXIII-1958",
    title := "West Pakistan National Calamities (Prevention and Relief) Act, 1958",
    year := 1958,
    sections := instr_932_sections,
    defs := instr_932_defs,
    internalRefs := instr_932_internalRefs,
    externalRefs := instr_932_externalRefs,
    defRefs := instr_932_defRefs }
theorem instr_932_missing_sec : internalMissingSectionFaults instr_932 = [] := by decide +kernel
theorem instr_932_omitted_sec : internalOmittedSectionFaults instr_932 = [] := by decide +kernel
theorem instr_932_missing_sub : internalMissingSubFaults instr_932 = [] := by decide +kernel
theorem instr_932_omitted_sub : internalOmittedSubFaults instr_932 = [] := by decide +kernel
theorem instr_932_external : externalFaults statuteIndex statuteIndexTree instr_932 = [("body:12", "Punjab National Calamities (Prevention and Relief) Act, 1951"), ("body:12", "Khairpur National Calamities (Prevention and Relief) Act, 1954"), ("body:12", "West Pakistan National Calamities (Prevention and Relief) Ordinance, 1956")] := by decide +kernel
theorem instr_932_defrefs : defRefFaults instr_932 = [] := by decide +kernel
theorem instr_932_dup_secs : duplicateSectionKeys instr_932 = [] := by decide +kernel
theorem instr_932_dup_subs : duplicateSubPaths instr_932 = [] := by decide +kernel
theorem instr_932_body_gaps : bodySectionGaps instr_932 = [] := by decide +kernel

-- ORD-XX-1970-2: West Pakistan Private Colleges (Management and Control) Ordinance, 1970
def instr_933_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:affiliated to a University", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:competent authority", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Governing Body", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Private college or college", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"g/ii", .inForce⟩, ⟨"g/iii", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Parent Body", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:registered benefactor", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Teacher", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩]
def instr_933_defs : List String :=
  ["affiliated to a University", "Board", "Chairman", "competent authority", "Governing Body", "Government", "Private college or college", "Member", "prescribed", "Parent Body", "Principal", "registered benefactor", "Teacher"]
def instr_933_internalRefs : List InternalRef :=
  [⟨"body:4", "10", "3", 9, 4, "body"⟩, ⟨"body:6", "4", "", 3, 11, "body"⟩, ⟨"body:10", "10", "3", 9, 4, "body"⟩, ⟨"body:14", "9", "", 8, 0, "body"⟩, ⟨"body:18", "4", "", 3, 11, "body"⟩, ⟨"body:18", "8", "", 7, 10, "body"⟩, ⟨"body:18", "9", "", 8, 0, "body"⟩, ⟨"body:18", "19", "", 18, 2, "body"⟩, ⟨"body:19", "18", "", 17, 0, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩]
def instr_933_externalRefs : List (String × String × Nat) :=
  [("body:2", "West Pakistan Educational and Training Institutions Ordinance, 1960", 962), ("body:17", "ORD-XI-1960", 785)]
def instr_933_defRefs : List (String × String × Nat) :=
  []
def instr_933 : Instr :=
  { code := "ORD-XX-1970-2",
    title := "West Pakistan Private Colleges (Management and Control) Ordinance, 1970",
    year := 1970,
    sections := instr_933_sections,
    defs := instr_933_defs,
    internalRefs := instr_933_internalRefs,
    externalRefs := instr_933_externalRefs,
    defRefs := instr_933_defRefs }
theorem instr_933_missing_sec : internalMissingSectionFaults instr_933 = [] := by decide +kernel
theorem instr_933_omitted_sec : internalOmittedSectionFaults instr_933 = [] := by decide +kernel
theorem instr_933_missing_sub : internalMissingSubFaults instr_933 = [] := by decide +kernel
theorem instr_933_omitted_sub : internalOmittedSubFaults instr_933 = [] := by decide +kernel
theorem instr_933_external : externalFaults statuteIndex statuteIndexTree instr_933 = [("body:2", "West Pakistan Educational and Training Institutions Ordinance, 1960")] := by decide +kernel
theorem instr_933_defrefs : defRefFaults instr_933 = [] := by decide +kernel
theorem instr_933_dup_secs : duplicateSectionKeys instr_933 = [] := by decide +kernel
theorem instr_933_dup_subs : duplicateSubPaths instr_933 = [] := by decide +kernel
theorem instr_933_body_gaps : bodySectionGaps instr_933 = [] := by decide +kernel

-- ORD-II-1960: West Pakistan Prohibition of Opium Smoking Ordinance, 1960
def instr_934_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Collector", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:excise officer", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:opium", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:place", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩]
def instr_934_defs : List String :=
  ["Collector", "excise officer", "Government", "opium", "place"]
def instr_934_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "", 2, 0, "body"⟩, ⟨"body:9", "4", "", 3, 0, "body"⟩, ⟨"body:9", "5", "", 4, 0, "body"⟩, ⟨"body:9", "6", "", 5, 0, "body"⟩, ⟨"body:10", "4", "", 3, 0, "body"⟩, ⟨"body:10", "5", "", 4, 0, "body"⟩, ⟨"body:10", "6", "", 5, 0, "body"⟩, ⟨"body:10", "9", "", 8, 3, "body"⟩, ⟨"body:10", "9", "", 8, 3, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩]
def instr_934_externalRefs : List (String × String × Nat) :=
  [("body:11", "ACT-V-1898", 164), ("body:12", "ACT-V-1898", 164)]
def instr_934_defRefs : List (String × String × Nat) :=
  []
def instr_934 : Instr :=
  { code := "ORD-II-1960",
    title := "West Pakistan Prohibition of Opium Smoking Ordinance, 1960",
    year := 1960,
    sections := instr_934_sections,
    defs := instr_934_defs,
    internalRefs := instr_934_internalRefs,
    externalRefs := instr_934_externalRefs,
    defRefs := instr_934_defRefs }
theorem instr_934_missing_sec : internalMissingSectionFaults instr_934 = [] := by decide +kernel
theorem instr_934_omitted_sec : internalOmittedSectionFaults instr_934 = [] := by decide +kernel
theorem instr_934_missing_sub : internalMissingSubFaults instr_934 = [] := by decide +kernel
theorem instr_934_omitted_sub : internalOmittedSubFaults instr_934 = [] := by decide +kernel
theorem instr_934_external : externalFaults statuteIndex statuteIndexTree instr_934 = [] := by decide +kernel
theorem instr_934_defrefs : defRefFaults instr_934 = [] := by decide +kernel
theorem instr_934_dup_secs : duplicateSectionKeys instr_934 = [] := by decide +kernel
theorem instr_934_dup_subs : duplicateSubPaths instr_934 = [] := by decide +kernel
theorem instr_934_body_gaps : bodySectionGaps instr_934 = [] := by decide +kernel

-- ACT-I-2019: West Pakistan Prohibition of Smoking in Cinema Houses (Repeal)Act, 2019
def instr_935_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩]
def instr_935_defs : List String :=
  []
def instr_935_internalRefs : List InternalRef :=
  []
def instr_935_externalRefs : List (String × String × Nat) :=
  []
def instr_935_defRefs : List (String × String × Nat) :=
  []
def instr_935 : Instr :=
  { code := "ACT-I-2019",
    title := "West Pakistan Prohibition of Smoking in Cinema Houses (Repeal)Act, 2019",
    year := 2019,
    sections := instr_935_sections,
    defs := instr_935_defs,
    internalRefs := instr_935_internalRefs,
    externalRefs := instr_935_externalRefs,
    defRefs := instr_935_defRefs }
theorem instr_935_missing_sec : internalMissingSectionFaults instr_935 = [] := by decide +kernel
theorem instr_935_omitted_sec : internalOmittedSectionFaults instr_935 = [] := by decide +kernel
theorem instr_935_missing_sub : internalMissingSubFaults instr_935 = [] := by decide +kernel
theorem instr_935_omitted_sub : internalOmittedSubFaults instr_935 = [] := by decide +kernel
theorem instr_935_external : externalFaults statuteIndex statuteIndexTree instr_935 = [] := by decide +kernel
theorem instr_935_defrefs : defRefFaults instr_935 = [] := by decide +kernel
theorem instr_935_dup_secs : duplicateSectionKeys instr_935 = [] := by decide +kernel
theorem instr_935_dup_subs : duplicateSubPaths instr_935 = [] := by decide +kernel
theorem instr_935_body_gaps : bodySectionGaps instr_935 = [] := by decide +kernel

-- ACT-XIX-1964: West Pakistan Redemption and Restitution of Mortgaged Lands Act, 1964
def instr_936_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board of Revenue", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Collector", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Commissioner", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:land", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"e/iii", .inForce⟩, ⟨"e/iv", .inForce⟩, ⟨"e/v", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:mortgagee", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"expl", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_936_defs : List String :=
  ["Board of Revenue", "Collector", "Commissioner", "Government", "land", "mortgagee", "prescribed"]
def instr_936_internalRefs : List InternalRef :=
  [⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "5", "", 4, 0, "body"⟩, ⟨"body:7", "6", "", 5, 6, "body"⟩, ⟨"body:13", "12", "b", 11, 1, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:15", "15", "2", 14, 1, "body"⟩, ⟨"body:16", "14", "", 13, 5, "body"⟩]
def instr_936_externalRefs : List (String × String × Nat) :=
  [("body:2", "West Pakistan Board of Revenue Act, 1957", 962), ("body:16", "ACT-IX-1908", 106), ("body:18", "ACT-V-1908", 165), ("body:19", "ACT-V-1908", 165), ("body:20", "ACT-V-1908", 165), ("body:24", "Redemption of Mortgages (Punjab) Act, 1913", 962), ("body:24", "Redemption of Mortgages (Punjab) Act, 1913", 962), ("body:24", "North-West Frontier Province Redemption of Mortgages Act, 1935", 962), ("body:24", "Punjab Restitution of Mortgaged Lands Act, 1938", 962), ("body:24", "Punjab Restitution of Mortgaged Lands Act, 1938", 962), ("body:24", "North-West Frontier Province Restitution of Mortgaged Lands Act, 1950", 962)]
def instr_936_defRefs : List (String × String × Nat) :=
  []
def instr_936 : Instr :=
  { code := "ACT-XIX-1964",
    title := "West Pakistan Redemption and Restitution of Mortgaged Lands Act, 1964",
    year := 1964,
    sections := instr_936_sections,
    defs := instr_936_defs,
    internalRefs := instr_936_internalRefs,
    externalRefs := instr_936_externalRefs,
    defRefs := instr_936_defRefs }
theorem instr_936_missing_sec : internalMissingSectionFaults instr_936 = [] := by decide +kernel
theorem instr_936_omitted_sec : internalOmittedSectionFaults instr_936 = [] := by decide +kernel
theorem instr_936_missing_sub : internalMissingSubFaults instr_936 = [] := by decide +kernel
theorem instr_936_omitted_sub : internalOmittedSubFaults instr_936 = [] := by decide +kernel
theorem instr_936_external : externalFaults statuteIndex statuteIndexTree instr_936 = [("body:2", "West Pakistan Board of Revenue Act, 1957"), ("body:24", "Redemption of Mortgages (Punjab) Act, 1913"), ("body:24", "Redemption of Mortgages (Punjab) Act, 1913"), ("body:24", "North-West Frontier Province Redemption of Mortgages Act, 1935"), ("body:24", "Punjab Restitution of Mortgaged Lands Act, 1938"), ("body:24", "Punjab Restitution of Mortgaged Lands Act, 1938"), ("body:24", "North-West Frontier Province Restitution of Mortgaged Lands Act, 1950")] := by decide +kernel
theorem instr_936_defrefs : defRefFaults instr_936 = [] := by decide +kernel
theorem instr_936_dup_secs : duplicateSectionKeys instr_936 = [] := by decide +kernel
theorem instr_936_dup_subs : duplicateSubPaths instr_936 = [] := by decide +kernel
theorem instr_936_body_gaps : bodySectionGaps instr_936 = [] := by decide +kernel

-- ORD-XI-1962: West Pakistan Registration of Unrecognized Educational Institutions Ordinance, 1962
def instr_937_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Registering Authority", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"e/iii", .inForce⟩, ⟨"e/iv", .inForce⟩, ⟨"e/v", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:unrecognized private educational institution", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"sch1", "partA", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"sch1", "partA/i", .inForce, []⟩,
   ⟨"sch1", "partA/ii", .inForce, []⟩,
   ⟨"sch1", "partA/iii", .inForce, []⟩,
   ⟨"sch1", "partA/iv", .inForce, []⟩,
   ⟨"sch1", "partA/v", .inForce, []⟩,
   ⟨"sch1", "partA/vi", .inForce, []⟩,
   ⟨"sch1", "partB", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩]⟩,
   ⟨"sch1", "partB/i", .inForce, []⟩,
   ⟨"sch1", "partB/ii", .inForce, []⟩,
   ⟨"sch1", "partB/iii", .inForce, []⟩,
   ⟨"sch1", "partB/iv", .inForce, []⟩,
   ⟨"sch1", "partB/v", .inForce, []⟩,
   ⟨"sch1", "partB/vi", .inForce, []⟩,
   ⟨"sch1", "partB/vii", .inForce, []⟩,
   ⟨"sch1", "partB/viii", .inForce, []⟩]
def instr_937_defs : List String :=
  ["Department", "Director", "Government", "prescribed", "Registering Authority", "unrecognized private educational institution"]
def instr_937_internalRefs : List InternalRef :=
  [⟨"body:5", "4", "3", 3, 4, "body"⟩, ⟨"body:5", "7", "", 6, 2, "body"⟩, ⟨"body:6", "4", "", 3, 7, "body"⟩, ⟨"body:6", "5", "", 4, 6, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩]
def instr_937_externalRefs : List (String × String × Nat) :=
  [("body:11", "Punjab Education (Control of Unrecognized Private Institution) Act, 1953", 962), ("body:11", "Registration of Private Schools (Federal Capital) Ordinance, 1958", 962)]
def instr_937_defRefs : List (String × String × Nat) :=
  []
def instr_937 : Instr :=
  { code := "ORD-XI-1962",
    title := "West Pakistan Registration of Unrecognized Educational Institutions Ordinance, 1962",
    year := 1962,
    sections := instr_937_sections,
    defs := instr_937_defs,
    internalRefs := instr_937_internalRefs,
    externalRefs := instr_937_externalRefs,
    defRefs := instr_937_defRefs }
theorem instr_937_missing_sec : internalMissingSectionFaults instr_937 = [] := by decide +kernel
theorem instr_937_omitted_sec : internalOmittedSectionFaults instr_937 = [] := by decide +kernel
theorem instr_937_missing_sub : internalMissingSubFaults instr_937 = [] := by decide +kernel
theorem instr_937_omitted_sub : internalOmittedSubFaults instr_937 = [] := by decide +kernel
theorem instr_937_external : externalFaults statuteIndex statuteIndexTree instr_937 = [("body:11", "Punjab Education (Control of Unrecognized Private Institution) Act, 1953"), ("body:11", "Registration of Private Schools (Federal Capital) Ordinance, 1958")] := by decide +kernel
theorem instr_937_defrefs : defRefFaults instr_937 = [] := by decide +kernel
theorem instr_937_dup_secs : duplicateSectionKeys instr_937 = [] := by decide +kernel
theorem instr_937_dup_subs : duplicateSubPaths instr_937 = [] := by decide +kernel
theorem instr_937_body_gaps : bodySectionGaps instr_937 = [] := by decide +kernel

-- ORD-XV-1960: West Pakistan Relief of Indebtedness Ordinance, 1960
def instr_938_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Civil Court", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:debt", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:debtor", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:interest", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩]
def instr_938_defs : List String :=
  ["Civil Court", "debt", "debtor", "interest"]
def instr_938_internalRefs : List InternalRef :=
  [⟨"body:9", "7", "", 6, 1, "body"⟩, ⟨"body:9", "8", "", 7, 0, "body"⟩, ⟨"body:13", "4", "", 3, 3, "body"⟩]
def instr_938_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1920", 169), ("body:2", "Companies Act, 1913", 962), ("body:2", "ACT-XXXIII-1956", 617), ("body:6", "ACT-V-1908", 165), ("body:7", "ACT-V-1908", 165), ("body:8", "ACT-V-1908", 165)]
def instr_938_defRefs : List (String × String × Nat) :=
  []
def instr_938 : Instr :=
  { code := "ORD-XV-1960",
    title := "West Pakistan Relief of Indebtedness Ordinance, 1960",
    year := 1960,
    sections := instr_938_sections,
    defs := instr_938_defs,
    internalRefs := instr_938_internalRefs,
    externalRefs := instr_938_externalRefs,
    defRefs := instr_938_defRefs }
theorem instr_938_missing_sec : internalMissingSectionFaults instr_938 = [] := by decide +kernel
theorem instr_938_omitted_sec : internalOmittedSectionFaults instr_938 = [] := by decide +kernel
theorem instr_938_missing_sub : internalMissingSubFaults instr_938 = [] := by decide +kernel
theorem instr_938_omitted_sub : internalOmittedSubFaults instr_938 = [] := by decide +kernel
theorem instr_938_external : externalFaults statuteIndex statuteIndexTree instr_938 = [("body:2", "Companies Act, 1913")] := by decide +kernel
theorem instr_938_defrefs : defRefFaults instr_938 = [] := by decide +kernel
theorem instr_938_dup_secs : duplicateSectionKeys instr_938 = [] := by decide +kernel
theorem instr_938_dup_subs : duplicateSubPaths instr_938 = [("body:2", "c/i"), ("body:2", "c/ii"), ("body:2", "c/iii")] := by decide +kernel
theorem instr_938_body_gaps : bodySectionGaps instr_938 = [] := by decide +kernel

-- ORD-XIII-1970: West Pakistan Requisitioning of Stage Carriages (Temporary) Ordinance, 1970
def instr_939_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩]
def instr_939_defs : List String :=
  []
def instr_939_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "3", "1", 2, 0, "body"⟩, ⟨"body:8", "3", "1", 2, 0, "body"⟩, ⟨"body:9", "3", "1", 2, 0, "body"⟩, ⟨"body:9", "8", "", 7, 0, "body"⟩, ⟨"body:10", "3", "", 2, 3, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:12", "3", "", 2, 3, "body"⟩, ⟨"body:12", "12", "2", 11, 1, "body"⟩]
def instr_939_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XIX-1965", 807), ("body:7", "ORD-XIX-1965", 807)]
def instr_939_defRefs : List (String × String × Nat) :=
  []
def instr_939 : Instr :=
  { code := "ORD-XIII-1970",
    title := "West Pakistan Requisitioning of Stage Carriages (Temporary) Ordinance, 1970",
    year := 1970,
    sections := instr_939_sections,
    defs := instr_939_defs,
    internalRefs := instr_939_internalRefs,
    externalRefs := instr_939_externalRefs,
    defRefs := instr_939_defRefs }
theorem instr_939_missing_sec : internalMissingSectionFaults instr_939 = [] := by decide +kernel
theorem instr_939_omitted_sec : internalOmittedSectionFaults instr_939 = [] := by decide +kernel
theorem instr_939_missing_sub : internalMissingSubFaults instr_939 = [] := by decide +kernel
theorem instr_939_omitted_sub : internalOmittedSubFaults instr_939 = [] := by decide +kernel
theorem instr_939_external : externalFaults statuteIndex statuteIndexTree instr_939 = [] := by decide +kernel
theorem instr_939_defrefs : defRefFaults instr_939 = [] := by decide +kernel
theorem instr_939_dup_secs : duplicateSectionKeys instr_939 = [] := by decide +kernel
theorem instr_939_dup_subs : duplicateSubPaths instr_939 = [] := by decide +kernel
theorem instr_939_body_gaps : bodySectionGaps instr_939 = [] := by decide +kernel

-- ACT-XXX-1958: West Pakistan Requistioned Land (Continuance) Act, 1958
def instr_940_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Requisitioned land", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:State", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_940_defs : List String :=
  ["Government", "Requisitioned land", "State"]
def instr_940_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "3", 3, 2, "body"⟩, ⟨"body:5", "3", "", 2, 1, "body"⟩, ⟨"body:5", "5", "3", 4, 2, "body"⟩, ⟨"body:5", "5", "3", 4, 2, "body"⟩, ⟨"body:7", "3", "", 2, 1, "body"⟩, ⟨"body:7", "6", "", 5, 4, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩]
def instr_940_externalRefs : List (String × String × Nat) :=
  [("body:2", "Defence of India Act, 1939", 962), ("body:3", "Defence of India Act, 1939", 962), ("body:3", "Requisitioned Land (Continuance of Powers) Ordinance, 1946", 962), ("body:3", "Requisitioned Land (Continuance of Powers) Act, 1947", 962), ("body:3", "Requisitioned Land (Continuance of Powers) Ordinance, 1955", 962), ("body:3", "West Pakistan Requisitioned Land (Continuance of Powers) Act, 1957", 962), ("body:6", "Defence of India Act, 1939", 962), ("body:6", "ACT-I-1894", 5), ("body:7", "ACT-XLV-1860", 399), ("body:7", "ACT-XLV-1860", 399), ("body:10", "West Pakistan Requisitioned Land (Continuance) Ordinance, 1958", 962), ("body:10", "West Pakistan Requisitioned Land (Continuance of Powers) Act, 1957", 962)]
def instr_940_defRefs : List (String × String × Nat) :=
  []
def instr_940 : Instr :=
  { code := "ACT-XXX-1958",
    title := "West Pakistan Requistioned Land (Continuance) Act, 1958",
    year := 1958,
    sections := instr_940_sections,
    defs := instr_940_defs,
    internalRefs := instr_940_internalRefs,
    externalRefs := instr_940_externalRefs,
    defRefs := instr_940_defRefs }
theorem instr_940_missing_sec : internalMissingSectionFaults instr_940 = [] := by decide +kernel
theorem instr_940_omitted_sec : internalOmittedSectionFaults instr_940 = [] := by decide +kernel
theorem instr_940_missing_sub : internalMissingSubFaults instr_940 = [] := by decide +kernel
theorem instr_940_omitted_sub : internalOmittedSubFaults instr_940 = [] := by decide +kernel
theorem instr_940_external : externalFaults statuteIndex statuteIndexTree instr_940 = [("body:2", "Defence of India Act, 1939"), ("body:3", "Defence of India Act, 1939"), ("body:3", "Requisitioned Land (Continuance of Powers) Ordinance, 1946"), ("body:3", "Requisitioned Land (Continuance of Powers) Act, 1947"), ("body:3", "Requisitioned Land (Continuance of Powers) Ordinance, 1955"), ("body:3", "West Pakistan Requisitioned Land (Continuance of Powers) Act, 1957"), ("body:6", "Defence of India Act, 1939"), ("body:10", "West Pakistan Requisitioned Land (Continuance) Ordinance, 1958"), ("body:10", "West Pakistan Requisitioned Land (Continuance of Powers) Act, 1957")] := by decide +kernel
theorem instr_940_defrefs : defRefFaults instr_940 = [] := by decide +kernel
theorem instr_940_dup_secs : duplicateSectionKeys instr_940 = [] := by decide +kernel
theorem instr_940_dup_subs : duplicateSubPaths instr_940 = [] := by decide +kernel
theorem instr_940_body_gaps : bodySectionGaps instr_940 = [] := by decide +kernel

-- ORD-LVIII-1959: West Pakistan Rice (Restrictions on Cultivation) Ordinance, 1959
def instr_941_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Board of Revenue", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Government", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩]
def instr_941_defs : List String :=
  ["Board of Revenue", "Government"]
def instr_941_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩]
def instr_941_externalRefs : List (String × String × Nat) :=
  [("body:2", "West Pakistan Board of Revenue Act, 1957", 962), ("body:3", "ACT-XVII-1967", 452)]
def instr_941_defRefs : List (String × String × Nat) :=
  []
def instr_941 : Instr :=
  { code := "ORD-LVIII-1959",
    title := "West Pakistan Rice (Restrictions on Cultivation) Ordinance, 1959",
    year := 1959,
    sections := instr_941_sections,
    defs := instr_941_defs,
    internalRefs := instr_941_internalRefs,
    externalRefs := instr_941_externalRefs,
    defRefs := instr_941_defRefs }
theorem instr_941_missing_sec : internalMissingSectionFaults instr_941 = [] := by decide +kernel
theorem instr_941_omitted_sec : internalOmittedSectionFaults instr_941 = [] := by decide +kernel
theorem instr_941_missing_sub : internalMissingSubFaults instr_941 = [] := by decide +kernel
theorem instr_941_omitted_sub : internalOmittedSubFaults instr_941 = [] := by decide +kernel
theorem instr_941_external : externalFaults statuteIndex statuteIndexTree instr_941 = [("body:2", "West Pakistan Board of Revenue Act, 1957")] := by decide +kernel
theorem instr_941_defrefs : defRefFaults instr_941 = [] := by decide +kernel
theorem instr_941_dup_secs : duplicateSectionKeys instr_941 = [] := by decide +kernel
theorem instr_941_dup_subs : duplicateSubPaths instr_941 = [] := by decide +kernel
theorem instr_941_body_gaps : bodySectionGaps instr_941 = [] := by decide +kernel

-- PK-1969-WEST-PAKISTAN-SHOPS-AND-ESTABLISHMENTS-ORDINANCE-1969: West Pakistan Shops and Establishments Ordinance, 1969
def instr_942_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:adult", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:apprentice", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:child", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:closed", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:commercial establishment", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"e/iii", .inForce⟩, ⟨"e/iv", .inForce⟩, ⟨"e/v", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:day", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:employee", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:employer", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:employer's family", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:establishment", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:factory", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:form", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:industrial establishment", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:permanent employee", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:residential hotel", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:eating house", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:retail trade", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:shop", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:temporary employee", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:wages", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:week", .inForce⟩, ⟨"y", .inForce⟩, ⟨"def:young person", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .omitted⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "partI", .inForce, []⟩,
   ⟨"sch1", "partII", .inForce, []⟩,
   ⟨"sch1", "partIII", .inForce, []⟩,
   ⟨"sch1", "partIV", .inForce, []⟩,
   ⟨"sch1", "partV", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "partV/1", .inForce, []⟩,
   ⟨"sch1", "partV/2", .inForce, []⟩,
   ⟨"sch1", "partV/3", .inForce, []⟩]
def instr_942_defs : List String :=
  ["adult", "apprentice", "child", "closed", "commercial establishment", "day", "employee", "employer", "employer's family", "establishment", "factory", "form", "Government", "industrial establishment", "permanent employee", "prescribed", "residential hotel", "eating house", "retail trade", "shop", "temporary employee", "wages", "week", "young person"]
def instr_942_internalRefs : List InternalRef :=
  [⟨"body:5", "6", "1/a", 5, 8, "body"⟩, ⟨"body:5", "7", "", 6, 5, "body"⟩, ⟨"body:5", "5", "1/i", 4, 1, "body"⟩, ⟨"body:5", "5", "1/viii", 4, 8, "body"⟩, ⟨"body:5", "5", "2", 4, 11, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "2", 4, 11, "body"⟩, ⟨"body:6", "14", "", 13, 6, "body"⟩, ⟨"body:6", "15", "", 14, 2, "body"⟩, ⟨"body:6", "16", "", 15, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "5", 5, 4, "body"⟩, ⟨"body:9", "8", "", 7, 2, "body"⟩, ⟨"body:10", "7", "", 6, 5, "body"⟩, ⟨"body:12", "11", "", 10, 5, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:12", "12", "2", 11, 1, "body"⟩, ⟨"body:12", "12", "3", 11, 3, "body"⟩, ⟨"body:12", "12", "4", 11, 8, "body"⟩, ⟨"body:12", "12", "4", 11, 8, "body"⟩, ⟨"body:12", "12", "3", 11, 3, "body"⟩, ⟨"body:12", "12", "4", 11, 8, "body"⟩, ⟨"body:12", "12", "6", 11, 12, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:12", "12", "3", 11, 3, "body"⟩, ⟨"body:12", "12", "4", 11, 8, "body"⟩, ⟨"body:13", "12", "2", 11, 1, "body"⟩, ⟨"body:13", "12", "3", 11, 3, "body"⟩, ⟨"body:13", "12", "", 11, 20, "body"⟩, ⟨"body:13", "12", "", 11, 20, "body"⟩, ⟨"body:14", "15", "", 14, 2, "body"⟩, ⟨"body:14", "16", "", 15, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:17", "14", "", 13, 6, "body"⟩, ⟨"body:17", "15", "", 14, 2, "body"⟩, ⟨"body:17", "16", "", 15, 0, "body"⟩, ⟨"body:17", "14", "", 13, 6, "body"⟩, ⟨"body:18", "14", "", 13, 6, "body"⟩, ⟨"body:18", "15", "", 14, 2, "body"⟩, ⟨"body:18", "16", "", 15, 0, "body"⟩, ⟨"body:18", "17", "", 16, 2, "body"⟩, ⟨"body:24", "24", "2", 23, 1, "body"⟩, ⟨"body:24", "24", "2", 23, 1, "body"⟩, ⟨"body:25", "25", "1/c", 24, 3, "body"⟩, ⟨"body:25", "25", "1", 24, 0, "body"⟩, ⟨"body:26", "25", "", 24, 8, "body"⟩, ⟨"body:27", "6", "", 5, 8, "body"⟩, ⟨"body:27", "7", "", 6, 5, "body"⟩, ⟨"body:27", "19", "", 18, 2, "body"⟩, ⟨"body:27", "20", "", 19, 0, "body"⟩]
def instr_942_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXI-1860", 494), ("body:2", "ACT-XXV-1934", 550), ("body:2", "ACT-IV-1936", 84), ("body:12", "ACT-V-1908", 165), ("body:12", "ACT-V-1898", 164), ("body:18", "ORD-VI-1968", 755), ("body:25", "ACT-XLV-1860", 399), ("body:34", "Sindh Shops and Establishments Act, 1940", 962), ("body:34", "Punjab Trade Employees Act, 1940", 962), ("body:34", "North-West Frontier Trade Employees Act, 1947", 962), ("body:34", "Weekly Holidays Act, 1942", 962)]
def instr_942_defRefs : List (String × String × Nat) :=
  []
def instr_942 : Instr :=
  { code := "PK-1969-WEST-PAKISTAN-SHOPS-AND-ESTABLISHMENTS-ORDINANCE-1969",
    title := "West Pakistan Shops and Establishments Ordinance, 1969",
    year := 1969,
    sections := instr_942_sections,
    defs := instr_942_defs,
    internalRefs := instr_942_internalRefs,
    externalRefs := instr_942_externalRefs,
    defRefs := instr_942_defRefs }
theorem instr_942_missing_sec : internalMissingSectionFaults instr_942 = [] := by decide +kernel
theorem instr_942_omitted_sec : internalOmittedSectionFaults instr_942 = [] := by decide +kernel
theorem instr_942_missing_sub : internalMissingSubFaults instr_942 = [("body:5", "6", "1/a")] := by decide +kernel
theorem instr_942_omitted_sub : internalOmittedSubFaults instr_942 = [] := by decide +kernel
theorem instr_942_external : externalFaults statuteIndex statuteIndexTree instr_942 = [("body:34", "Sindh Shops and Establishments Act, 1940"), ("body:34", "Punjab Trade Employees Act, 1940"), ("body:34", "North-West Frontier Trade Employees Act, 1947"), ("body:34", "Weekly Holidays Act, 1942")] := by decide +kernel
theorem instr_942_defrefs : defRefFaults instr_942 = [] := by decide +kernel
theorem instr_942_dup_secs : duplicateSectionKeys instr_942 = [] := by decide +kernel
theorem instr_942_dup_subs : duplicateSubPaths instr_942 = [] := by decide +kernel
theorem instr_942_body_gaps : bodySectionGaps instr_942 = [] := by decide +kernel

-- ACT-III-1972: West Pakistan Small Industries Corporation (Dissolution) Act, 1972
def instr_943_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:appointed day", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Corporation", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Provinces", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩]
def instr_943_defs : List String :=
  ["appointed day", "Corporation", "Provinces"]
def instr_943_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1", 3, 0, "body"⟩]
def instr_943_externalRefs : List (String × String × Nat) :=
  [("body:2", "West Pakistan Small Industries Corporation Ordinance, 1965", 962), ("body:2", "Province of West Pakistan (Dissolution) Order, 1970", 962), ("body:3", "West Pakistan Small Industries Corporation Ordinance, 1965", 962), ("body:3", "Province of West Pakistan (Dissolution) Order, 1970", 962), ("body:4", "Industries Corporation Ordinance, 1965", 962), ("body:4", "Dissolution of West Pakistan Province (Rights, Properties, Assets and Liabilities) Order, 1971", 962), ("body:7", "West Pakistan Small Industries Corporation (Dissolution) Ordinance, 1972", 962)]
def instr_943_defRefs : List (String × String × Nat) :=
  []
def instr_943 : Instr :=
  { code := "ACT-III-1972",
    title := "West Pakistan Small Industries Corporation (Dissolution) Act, 1972",
    year := 1972,
    sections := instr_943_sections,
    defs := instr_943_defs,
    internalRefs := instr_943_internalRefs,
    externalRefs := instr_943_externalRefs,
    defRefs := instr_943_defRefs }
theorem instr_943_missing_sec : internalMissingSectionFaults instr_943 = [] := by decide +kernel
theorem instr_943_omitted_sec : internalOmittedSectionFaults instr_943 = [] := by decide +kernel
theorem instr_943_missing_sub : internalMissingSubFaults instr_943 = [] := by decide +kernel
theorem instr_943_omitted_sub : internalOmittedSubFaults instr_943 = [] := by decide +kernel
theorem instr_943_external : externalFaults statuteIndex statuteIndexTree instr_943 = [("body:2", "West Pakistan Small Industries Corporation Ordinance, 1965"), ("body:2", "Province of West Pakistan (Dissolution) Order, 1970"), ("body:3", "West Pakistan Small Industries Corporation Ordinance, 1965"), ("body:3", "Province of West Pakistan (Dissolution) Order, 1970"), ("body:4", "Industries Corporation Ordinance, 1965"), ("body:4", "Dissolution of West Pakistan Province (Rights, Properties, Assets and Liabilities) Order, 1971"), ("body:7", "West Pakistan Small Industries Corporation (Dissolution) Ordinance, 1972")] := by decide +kernel
theorem instr_943_defrefs : defRefFaults instr_943 = [] := by decide +kernel
theorem instr_943_dup_secs : duplicateSectionKeys instr_943 = [] := by decide +kernel
theorem instr_943_dup_subs : duplicateSubPaths instr_943 = [] := by decide +kernel
theorem instr_943_body_gaps : bodySectionGaps instr_943 = [] := by decide +kernel

-- ORD-XXXIV-1959: West Pakistan Survey and Rectangulation of Lands Ordinance, 1959
def instr_944_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩]
def instr_944_defs : List String :=
  []
def instr_944_internalRefs : List InternalRef :=
  []
def instr_944_externalRefs : List (String × String × Nat) :=
  []
def instr_944_defRefs : List (String × String × Nat) :=
  []
def instr_944 : Instr :=
  { code := "ORD-XXXIV-1959",
    title := "West Pakistan Survey and Rectangulation of Lands Ordinance, 1959",
    year := 1959,
    sections := instr_944_sections,
    defs := instr_944_defs,
    internalRefs := instr_944_internalRefs,
    externalRefs := instr_944_externalRefs,
    defRefs := instr_944_defRefs }
theorem instr_944_missing_sec : internalMissingSectionFaults instr_944 = [] := by decide +kernel
theorem instr_944_omitted_sec : internalOmittedSectionFaults instr_944 = [] := by decide +kernel
theorem instr_944_missing_sub : internalMissingSubFaults instr_944 = [] := by decide +kernel
theorem instr_944_omitted_sub : internalOmittedSubFaults instr_944 = [] := by decide +kernel
theorem instr_944_external : externalFaults statuteIndex statuteIndexTree instr_944 = [] := by decide +kernel
theorem instr_944_defrefs : defRefFaults instr_944 = [] := by decide +kernel
theorem instr_944_dup_secs : duplicateSectionKeys instr_944 = [] := by decide +kernel
theorem instr_944_dup_subs : duplicateSubPaths instr_944 = [] := by decide +kernel
theorem instr_944_body_gaps : bodySectionGaps instr_944 = [] := by decide +kernel

-- ACT-XXXVIII-1958: West Pakistan Tobacco Vend Act, 1958
def instr_945_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Collector", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Commissioner", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:dealer's licence", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:manufactured tobacco", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:tobacco", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:urban area", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/aa", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_945_defs : List String :=
  ["Collector", "Commissioner", "dealer's licence", "Government", "manufactured tobacco", "prescribed", "tobacco", "urban area"]
def instr_945_internalRefs : List InternalRef :=
  [⟨"body:5", "3", "", 2, 0, "body"⟩, ⟨"body:6", "5", "1", 4, 0, "body"⟩, ⟨"body:12", "8", "", 7, 0, "body"⟩, ⟨"body:12", "11", "", 10, 2, "body"⟩]
def instr_945_externalRefs : List (String × String × Nat) :=
  [("body:13", "Bombay (District) Tobacco Act, 1933", 962), ("body:13", "Bombay (District) Tobacco Act, 1933", 962), ("body:13", "Punjab Tobacco Vend Fees Act, 1934", 962), ("body:13", "North-West Frontier Province Tobacco Vend Fees Act, 1938", 962), ("body:13", "Punjab Tobacco Vend Fees Act, 1934", 962), ("body:13", "Baluchistan Tobacco Vend Fees Regulation, 1942", 962), ("body:13", "PunjabTobacco Vend Fees Act, 1934", 962)]
def instr_945_defRefs : List (String × String × Nat) :=
  []
def instr_945 : Instr :=
  { code := "ACT-XXXVIII-1958",
    title := "West Pakistan Tobacco Vend Act, 1958",
    year := 1958,
    sections := instr_945_sections,
    defs := instr_945_defs,
    internalRefs := instr_945_internalRefs,
    externalRefs := instr_945_externalRefs,
    defRefs := instr_945_defRefs }
theorem instr_945_missing_sec : internalMissingSectionFaults instr_945 = [] := by decide +kernel
theorem instr_945_omitted_sec : internalOmittedSectionFaults instr_945 = [] := by decide +kernel
theorem instr_945_missing_sub : internalMissingSubFaults instr_945 = [] := by decide +kernel
theorem instr_945_omitted_sub : internalOmittedSubFaults instr_945 = [] := by decide +kernel
theorem instr_945_external : externalFaults statuteIndex statuteIndexTree instr_945 = [("body:13", "Bombay (District) Tobacco Act, 1933"), ("body:13", "Bombay (District) Tobacco Act, 1933"), ("body:13", "Punjab Tobacco Vend Fees Act, 1934"), ("body:13", "North-West Frontier Province Tobacco Vend Fees Act, 1938"), ("body:13", "Punjab Tobacco Vend Fees Act, 1934"), ("body:13", "Baluchistan Tobacco Vend Fees Regulation, 1942"), ("body:13", "PunjabTobacco Vend Fees Act, 1934")] := by decide +kernel
theorem instr_945_defrefs : defRefFaults instr_945 = [] := by decide +kernel
theorem instr_945_dup_secs : duplicateSectionKeys instr_945 = [] := by decide +kernel
theorem instr_945_dup_subs : duplicateSubPaths instr_945 = [] := by decide +kernel
theorem instr_945_body_gaps : bodySectionGaps instr_945 = [] := by decide +kernel

-- ORD-VIII-1962: West Pakistan Tolls on Roads and Bridges Ordinance, 1962
def instr_946_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:toll", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_946_defs : List String :=
  ["Government", "toll"]
def instr_946_internalRefs : List InternalRef :=
  [⟨"body:5", "4", "", 3, 0, "body"⟩, ⟨"body:7", "7", "2", 6, 1, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "2", 7, 1, "body"⟩, ⟨"body:10", "7", "", 6, 4, "body"⟩, ⟨"body:12", "7", "", 6, 4, "body"⟩, ⟨"body:17", "8", "", 7, 3, "body"⟩, ⟨"body:17", "9", "", 8, 0, "body"⟩]
def instr_946_externalRefs : List (String × String × Nat) :=
  [("body:20", "Tolls on Roads and Bridges Act, 1875", 962)]
def instr_946_defRefs : List (String × String × Nat) :=
  []
def instr_946 : Instr :=
  { code := "ORD-VIII-1962",
    title := "West Pakistan Tolls on Roads and Bridges Ordinance, 1962",
    year := 1962,
    sections := instr_946_sections,
    defs := instr_946_defs,
    internalRefs := instr_946_internalRefs,
    externalRefs := instr_946_externalRefs,
    defRefs := instr_946_defRefs }
theorem instr_946_missing_sec : internalMissingSectionFaults instr_946 = [] := by decide +kernel
theorem instr_946_omitted_sec : internalOmittedSectionFaults instr_946 = [] := by decide +kernel
theorem instr_946_missing_sub : internalMissingSubFaults instr_946 = [] := by decide +kernel
theorem instr_946_omitted_sub : internalOmittedSubFaults instr_946 = [] := by decide +kernel
theorem instr_946_external : externalFaults statuteIndex statuteIndexTree instr_946 = [("body:20", "Tolls on Roads and Bridges Act, 1875")] := by decide +kernel
theorem instr_946_defrefs : defRefFaults instr_946 = [] := by decide +kernel
theorem instr_946_dup_secs : duplicateSectionKeys instr_946 = [] := by decide +kernel
theorem instr_946_dup_subs : duplicateSubPaths instr_946 = [] := by decide +kernel
theorem instr_946_body_gaps : bodySectionGaps instr_946 = [] := by decide +kernel

-- ORD-XXII-1959: West Pakistan Undesirable Companies Ordinance, 1959
def instr_947_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:registrar", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:specified purpose", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:undesirable company", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩]
def instr_947_defs : List String :=
  ["registrar", "specified purpose", "undesirable company"]
def instr_947_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "3", 2, 2, "body"⟩, ⟨"body:5", "7", "", 6, 2, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "6", "1", 5, 0, "body"⟩, ⟨"body:9", "4", "", 3, 3, "body"⟩, ⟨"body:9", "4", "", 3, 3, "body"⟩, ⟨"body:9", "9", "2", 8, 4, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "2", 8, 4, "body"⟩]
def instr_947_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Act, 1913", 962), ("body:2", "Insurance Act, 1938", 962), ("body:2", "Companies Act, 1913", 962), ("body:2", "Companies Act, 1913", 962), ("body:3", "Companies Act, 1913", 962), ("body:3", "Companies Act, 1913", 962), ("body:4", "Companies Act, 1913", 962), ("body:7", "Companies Act, 1913", 962), ("body:8", "Companies Act, 1913", 962), ("body:10", "ACT-V-1898", 164)]
def instr_947_defRefs : List (String × String × Nat) :=
  []
def instr_947 : Instr :=
  { code := "ORD-XXII-1959",
    title := "West Pakistan Undesirable Companies Ordinance, 1959",
    year := 1959,
    sections := instr_947_sections,
    defs := instr_947_defs,
    internalRefs := instr_947_internalRefs,
    externalRefs := instr_947_externalRefs,
    defRefs := instr_947_defRefs }
theorem instr_947_missing_sec : internalMissingSectionFaults instr_947 = [] := by decide +kernel
theorem instr_947_omitted_sec : internalOmittedSectionFaults instr_947 = [] := by decide +kernel
theorem instr_947_missing_sub : internalMissingSubFaults instr_947 = [] := by decide +kernel
theorem instr_947_omitted_sub : internalOmittedSubFaults instr_947 = [] := by decide +kernel
theorem instr_947_external : externalFaults statuteIndex statuteIndexTree instr_947 = [("body:2", "Companies Act, 1913"), ("body:2", "Insurance Act, 1938"), ("body:2", "Companies Act, 1913"), ("body:2", "Companies Act, 1913"), ("body:3", "Companies Act, 1913"), ("body:3", "Companies Act, 1913"), ("body:4", "Companies Act, 1913"), ("body:7", "Companies Act, 1913"), ("body:8", "Companies Act, 1913")] := by decide +kernel
theorem instr_947_defrefs : defRefFaults instr_947 = [] := by decide +kernel
theorem instr_947_dup_secs : duplicateSectionKeys instr_947 = [] := by decide +kernel
theorem instr_947_dup_subs : duplicateSubPaths instr_947 = [] := by decide +kernel
theorem instr_947_body_gaps : bodySectionGaps instr_947 = [] := by decide +kernel

-- ACT-V-1958: West Pakistan Urban Immovable Property Tax Act, 1958
def instr_948_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:assessing authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Collector", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Commissioner", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"dd", .inForce⟩, ⟨"def:member of the family of the owner", .inForce⟩, ⟨"dd/i", .inForce⟩, ⟨"dd/ii", .inForce⟩, ⟨"dd/iii", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:owner", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:rating area", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:tax", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:urban area", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/f/i", .inForce⟩, ⟨"2/f/ii", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"prov", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/d/i", .inForce⟩, ⟨"2/d/ii", .inForce⟩, ⟨"2/d/iii", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_948_defs : List String :=
  ["assessing authority", "Collector", "Commissioner", "Government", "member of the family of the owner", "owner", "prescribed", "rating area", "tax", "urban area"]
def instr_948_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 6, "body"⟩, ⟨"body:5", "5", "a", 4, 0, "body"⟩, ⟨"body:10", "8", "", 7, 3, "body"⟩, ⟨"body:10", "9", "", 8, 7, "body"⟩, ⟨"body:10", "7", "", 6, 5, "body"⟩, ⟨"body:16", "3", "", 2, 6, "body"⟩, ⟨"body:16", "3", "", 2, 6, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:23", "23", "1", 22, 0, "body"⟩, ⟨"body:23", "23", "2", 22, 1, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩]
def instr_948_externalRefs : List (String × String × Nat) :=
  [("body:2", "Displaced Persons (Rehabilitation and Compensation) Act, 1958", 962), ("body:21", "ACT-XLV-1860", 399), ("body:24", "Punjab Urban Immovable Property Tax Act, 1940", 962), ("body:24", "Sind Urban Immovable Property Tax Act, 1948", 962), ("body:24", "Sind Urban Immovable Property Tax Act, 1948", 962), ("body:24", "North-West Frontier Province Urban Immovable Property Tax Act, 1948", 962)]
def instr_948_defRefs : List (String × String × Nat) :=
  []
def instr_948 : Instr :=
  { code := "ACT-V-1958",
    title := "West Pakistan Urban Immovable Property Tax Act, 1958",
    year := 1958,
    sections := instr_948_sections,
    defs := instr_948_defs,
    internalRefs := instr_948_internalRefs,
    externalRefs := instr_948_externalRefs,
    defRefs := instr_948_defRefs }
theorem instr_948_missing_sec : internalMissingSectionFaults instr_948 = [] := by decide +kernel
theorem instr_948_omitted_sec : internalOmittedSectionFaults instr_948 = [] := by decide +kernel
theorem instr_948_missing_sub : internalMissingSubFaults instr_948 = [] := by decide +kernel
theorem instr_948_omitted_sub : internalOmittedSubFaults instr_948 = [] := by decide +kernel
theorem instr_948_external : externalFaults statuteIndex statuteIndexTree instr_948 = [("body:2", "Displaced Persons (Rehabilitation and Compensation) Act, 1958"), ("body:24", "Punjab Urban Immovable Property Tax Act, 1940"), ("body:24", "Sind Urban Immovable Property Tax Act, 1948"), ("body:24", "Sind Urban Immovable Property Tax Act, 1948"), ("body:24", "North-West Frontier Province Urban Immovable Property Tax Act, 1948")] := by decide +kernel
theorem instr_948_defrefs : defRefFaults instr_948 = [] := by decide +kernel
theorem instr_948_dup_secs : duplicateSectionKeys instr_948 = [] := by decide +kernel
theorem instr_948_dup_subs : duplicateSubPaths instr_948 = [("body:23", "2/e")] := by decide +kernel
theorem instr_948_body_gaps : bodySectionGaps instr_948 = [] := by decide +kernel

-- ORD-XVIII-1959: West Pakistan Usurious Loans Ordinance, 1959
def instr_949_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:interest", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:loan", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩]
def instr_949_defs : List String :=
  ["interest", "loan"]
def instr_949_internalRefs : List InternalRef :=
  [⟨"body:5", "3", "", 2, 3, "body"⟩]
def instr_949_externalRefs : List (String × String × Nat) :=
  [("body:4", "Usury Laws Repeal Act, 1855", 962), ("body:4", "ACT-XXXIII-1956", 617), ("body:4", "Companies Act, 1913", 962), ("body:4", "ACT-IV-1882", 76)]
def instr_949_defRefs : List (String × String × Nat) :=
  []
def instr_949 : Instr :=
  { code := "ORD-XVIII-1959",
    title := "West Pakistan Usurious Loans Ordinance, 1959",
    year := 1959,
    sections := instr_949_sections,
    defs := instr_949_defs,
    internalRefs := instr_949_internalRefs,
    externalRefs := instr_949_externalRefs,
    defRefs := instr_949_defRefs }
theorem instr_949_missing_sec : internalMissingSectionFaults instr_949 = [] := by decide +kernel
theorem instr_949_omitted_sec : internalOmittedSectionFaults instr_949 = [] := by decide +kernel
theorem instr_949_missing_sub : internalMissingSubFaults instr_949 = [] := by decide +kernel
theorem instr_949_omitted_sub : internalOmittedSubFaults instr_949 = [] := by decide +kernel
theorem instr_949_external : externalFaults statuteIndex statuteIndexTree instr_949 = [("body:4", "Usury Laws Repeal Act, 1855"), ("body:4", "Companies Act, 1913")] := by decide +kernel
theorem instr_949_defrefs : defRefFaults instr_949 = [] := by decide +kernel
theorem instr_949_dup_secs : duplicateSectionKeys instr_949 = [] := by decide +kernel
theorem instr_949_dup_subs : duplicateSubPaths instr_949 = [("body:4", "1/b/i"), ("body:4", "1/b/ii")] := by decide +kernel
theorem instr_949_body_gaps : bodySectionGaps instr_949 = [] := by decide +kernel

-- ORD-XXVII-1958: West Pakistan Vaccination Ordinance, 1958
def instr_950_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:child", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:guardian", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:parent", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"dd", .inForce⟩, ⟨"def:Smallpox Eradication Officer", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Superintendent of Vaccination", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:unprotected person", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:vaccination", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:vaccinator", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "9A", .inForce, []⟩,
   ⟨"body", "9B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/aa", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .omitted⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩]
def instr_950_defs : List String :=
  ["child", "Government", "guardian", "parent", "prescribed", "Smallpox Eradication Officer", "Superintendent of Vaccination", "unprotected person", "vaccination", "vaccinator"]
def instr_950_internalRefs : List InternalRef :=
  [⟨"body:5", "4", "", 3, 2, "body"⟩, ⟨"body:6", "5", "", 4, 0, "body"⟩, ⟨"body:8", "4", "", 3, 2, "body"⟩, ⟨"body:8", "4", "", 3, 2, "body"⟩, ⟨"body:9B", "9", "", 8, 0, "body"⟩, ⟨"body:9B", "9B", "1", 10, 0, "body"⟩, ⟨"body:9B", "9B", "1", 10, 0, "body"⟩, ⟨"body:13", "12", "", 13, 0, "body"⟩, ⟨"body:13", "13", "1", 14, 0, "body"⟩]
def instr_950_externalRefs : List (String × String × Nat) :=
  [("body:9A", "West Pakistan Vaccination (Amendment) Ordinance, 1969", 962), ("body:16", "ACT-XIII-1880", 319), ("body:16", "Sind Vaccination Act, 1892", 962), ("body:16", "Bombay District Vaccination Act, 1892", 962), ("body:16", "North-West Frontier Province Vaccination Law (Amendment) Act, 1947", 962)]
def instr_950_defRefs : List (String × String × Nat) :=
  []
def instr_950 : Instr :=
  { code := "ORD-XXVII-1958",
    title := "West Pakistan Vaccination Ordinance, 1958",
    year := 1958,
    sections := instr_950_sections,
    defs := instr_950_defs,
    internalRefs := instr_950_internalRefs,
    externalRefs := instr_950_externalRefs,
    defRefs := instr_950_defRefs }
theorem instr_950_missing_sec : internalMissingSectionFaults instr_950 = [] := by decide +kernel
theorem instr_950_omitted_sec : internalOmittedSectionFaults instr_950 = [] := by decide +kernel
theorem instr_950_missing_sub : internalMissingSubFaults instr_950 = [] := by decide +kernel
theorem instr_950_omitted_sub : internalOmittedSubFaults instr_950 = [] := by decide +kernel
theorem instr_950_external : externalFaults statuteIndex statuteIndexTree instr_950 = [("body:9A", "West Pakistan Vaccination (Amendment) Ordinance, 1969"), ("body:16", "Sind Vaccination Act, 1892"), ("body:16", "Bombay District Vaccination Act, 1892"), ("body:16", "North-West Frontier Province Vaccination Law (Amendment) Act, 1947")] := by decide +kernel
theorem instr_950_defrefs : defRefFaults instr_950 = [] := by decide +kernel
theorem instr_950_dup_secs : duplicateSectionKeys instr_950 = [] := by decide +kernel
theorem instr_950_dup_subs : duplicateSubPaths instr_950 = [] := by decide +kernel
theorem instr_950_body_gaps : bodySectionGaps instr_950 = [] := by decide +kernel

-- ORD-XX-1958: West Pakistan Vagrancy Ordinance, 1958
def instr_951_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:child", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Controller", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:public place", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:vagrant", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"g/ii", .inForce⟩, ⟨"g/iii", .inForce⟩, ⟨"g/iv", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:welfare home", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩]
def instr_951_defs : List String :=
  ["child", "Controller", "Government", "prescribed", "public place", "vagrant", "welfare home"]
def instr_951_internalRefs : List InternalRef :=
  [⟨"body:12", "9", "", 8, 1, "body"⟩, ⟨"body:16", "9", "", 8, 1, "body"⟩, ⟨"body:25", "2", "g", 1, 11, "body"⟩]
def instr_951_externalRefs : List (String × String × Nat) :=
  [("body:8", "ACT-V-1898", 164), ("body:22", "ACT-XLV-1860", 399), ("body:26", "Sind Vagrancy Act, 1947", 962)]
def instr_951_defRefs : List (String × String × Nat) :=
  []
def instr_951 : Instr :=
  { code := "ORD-XX-1958",
    title := "West Pakistan Vagrancy Ordinance, 1958",
    year := 1958,
    sections := instr_951_sections,
    defs := instr_951_defs,
    internalRefs := instr_951_internalRefs,
    externalRefs := instr_951_externalRefs,
    defRefs := instr_951_defRefs }
theorem instr_951_missing_sec : internalMissingSectionFaults instr_951 = [] := by decide +kernel
theorem instr_951_omitted_sec : internalOmittedSectionFaults instr_951 = [] := by decide +kernel
theorem instr_951_missing_sub : internalMissingSubFaults instr_951 = [] := by decide +kernel
theorem instr_951_omitted_sub : internalOmittedSubFaults instr_951 = [] := by decide +kernel
theorem instr_951_external : externalFaults statuteIndex statuteIndexTree instr_951 = [("body:26", "Sind Vagrancy Act, 1947")] := by decide +kernel
theorem instr_951_defrefs : defRefFaults instr_951 = [] := by decide +kernel
theorem instr_951_dup_secs : duplicateSectionKeys instr_951 = [] := by decide +kernel
theorem instr_951_dup_subs : duplicateSubPaths instr_951 = [] := by decide +kernel
theorem instr_951_body_gaps : bodySectionGaps instr_951 = [] := by decide +kernel

-- ACT-V-1913: White Phosphorous Matches Prohibition Act, 1913
def instr_952_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:white phosphorus", .inForce⟩]⟩,
   ⟨"body", "3", .repealed, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_952_defs : List String :=
  ["white phosphorus"]
def instr_952_internalRefs : List InternalRef :=
  [⟨"body:1", "6", "", 5, 2, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩]
def instr_952_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-XXV-1934", 550)]
def instr_952_defRefs : List (String × String × Nat) :=
  []
def instr_952 : Instr :=
  { code := "ACT-V-1913",
    title := "White Phosphorous Matches Prohibition Act, 1913",
    year := 1913,
    sections := instr_952_sections,
    defs := instr_952_defs,
    internalRefs := instr_952_internalRefs,
    externalRefs := instr_952_externalRefs,
    defRefs := instr_952_defRefs }
theorem instr_952_missing_sec : internalMissingSectionFaults instr_952 = [] := by decide +kernel
theorem instr_952_omitted_sec : internalOmittedSectionFaults instr_952 = [] := by decide +kernel
theorem instr_952_missing_sub : internalMissingSubFaults instr_952 = [] := by decide +kernel
theorem instr_952_omitted_sub : internalOmittedSubFaults instr_952 = [] := by decide +kernel
theorem instr_952_external : externalFaults statuteIndex statuteIndexTree instr_952 = [] := by decide +kernel
theorem instr_952_defrefs : defRefFaults instr_952 = [] := by decide +kernel
theorem instr_952_dup_secs : duplicateSectionKeys instr_952 = [] := by decide +kernel
theorem instr_952_dup_subs : duplicateSubPaths instr_952 = [] := by decide +kernel
theorem instr_952_body_gaps : bodySectionGaps instr_952 = [] := by decide +kernel

-- ACT-VIII-1912: Wild Birds and Animals Protection Act, 1912
def instr_953_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .repealed, []⟩]
def instr_953_defs : List String :=
  []
def instr_953_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "", 2, 3, "body"⟩, ⟨"body:5", "4", "", 3, 2, "body"⟩, ⟨"body:7", "3", "", 2, 3, "body"⟩]
def instr_953_externalRefs : List (String × String × Nat) :=
  []
def instr_953_defRefs : List (String × String × Nat) :=
  []
def instr_953 : Instr :=
  { code := "ACT-VIII-1912",
    title := "Wild Birds and Animals Protection Act, 1912",
    year := 1912,
    sections := instr_953_sections,
    defs := instr_953_defs,
    internalRefs := instr_953_internalRefs,
    externalRefs := instr_953_externalRefs,
    defRefs := instr_953_defRefs }
theorem instr_953_missing_sec : internalMissingSectionFaults instr_953 = [] := by decide +kernel
theorem instr_953_omitted_sec : internalOmittedSectionFaults instr_953 = [] := by decide +kernel
theorem instr_953_missing_sub : internalMissingSubFaults instr_953 = [] := by decide +kernel
theorem instr_953_omitted_sub : internalOmittedSubFaults instr_953 = [] := by decide +kernel
theorem instr_953_external : externalFaults statuteIndex statuteIndexTree instr_953 = [] := by decide +kernel
theorem instr_953_defrefs : defRefFaults instr_953 = [] := by decide +kernel
theorem instr_953_dup_secs : duplicateSectionKeys instr_953 = [] := by decide +kernel
theorem instr_953_dup_subs : duplicateSubPaths instr_953 = [] := by decide +kernel
theorem instr_953_body_gaps : bodySectionGaps instr_953 = [] := by decide +kernel

-- ACT-XVII-1933: Wireless Telegraphy Act, 1933
def instr_954_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:wireless communication", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:wireless telegraphy apparatus", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .repealed, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩]
def instr_954_defs : List String :=
  ["wireless communication", "wireless telegraphy apparatus", "prescribed"]
def instr_954_internalRefs : List InternalRef :=
  [⟨"body:2", "10", "", 9, 8, "body"⟩, ⟨"body:2", "10", "", 9, 8, "body"⟩, ⟨"body:2", "10", "", 9, 8, "body"⟩, ⟨"body:3", "4", "", 3, 0, "body"⟩, ⟨"body:6", "3", "", 2, 0, "body"⟩, ⟨"body:7", "6", "", 5, 3, "body"⟩, ⟨"body:7", "6", "", 5, 3, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:8", "6", "3", 5, 2, "body"⟩, ⟨"body:10", "4", "", 3, 0, "body"⟩]
def instr_954_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-XIII-1885", 320), ("body:11", "ACT-XIII-1885", 320), ("body:11", "ACT-XIII-1885", 320)]
def instr_954_defRefs : List (String × String × Nat) :=
  []
def instr_954 : Instr :=
  { code := "ACT-XVII-1933",
    title := "Wireless Telegraphy Act, 1933",
    year := 1933,
    sections := instr_954_sections,
    defs := instr_954_defs,
    internalRefs := instr_954_internalRefs,
    externalRefs := instr_954_externalRefs,
    defRefs := instr_954_defRefs }
theorem instr_954_missing_sec : internalMissingSectionFaults instr_954 = [] := by decide +kernel
theorem instr_954_omitted_sec : internalOmittedSectionFaults instr_954 = [] := by decide +kernel
theorem instr_954_missing_sub : internalMissingSubFaults instr_954 = [] := by decide +kernel
theorem instr_954_omitted_sub : internalOmittedSubFaults instr_954 = [] := by decide +kernel
theorem instr_954_external : externalFaults statuteIndex statuteIndexTree instr_954 = [] := by decide +kernel
theorem instr_954_defrefs : defRefFaults instr_954 = [] := by decide +kernel
theorem instr_954_dup_secs : duplicateSectionKeys instr_954 = [] := by decide +kernel
theorem instr_954_dup_subs : duplicateSubPaths instr_954 = [] := by decide +kernel
theorem instr_954_body_gaps : bodySectionGaps instr_954 = [] := by decide +kernel

-- ACT-XXI-2017: Witness Protection, Security and Benefit Act, 2017
def instr_955_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:criminal proceedings", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:law enforcement agency", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:programme", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:protected person", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:related person", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:serious offence", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:unit", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:witness", .inForce⟩, ⟨"m/i", .inForce⟩, ⟨"m/ii", .inForce⟩, ⟨"m/iii", .inForce⟩, ⟨"m/iv", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a/iv", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "9", .inForce, []⟩,
   ⟨"sch1", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "11", .inForce, []⟩,
   ⟨"sch1", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩]⟩,
   ⟨"sch1", "14", .inForce, []⟩,
   ⟨"sch1", "15", .inForce, []⟩,
   ⟨"sch1", "16", .inForce, []⟩,
   ⟨"sch1", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩]
def instr_955_defs : List String :=
  ["Board", "criminal proceedings", "Government", "law enforcement agency", "prescribed", "programme", "protected person", "related person", "rules", "Schedule", "serious offence", "unit", "witness"]
def instr_955_internalRefs : List InternalRef :=
  [⟨"body:2", "5", "", 4, 12, "body"⟩, ⟨"body:2", "2", "m/i", 1, 26, "body"⟩]
def instr_955_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:3", "ACT-V-1898", 164), ("sch1:11", "ACT-XXVII-1997", 571)]
def instr_955_defRefs : List (String × String × Nat) :=
  []
def instr_955 : Instr :=
  { code := "ACT-XXI-2017",
    title := "Witness Protection, Security and Benefit Act, 2017",
    year := 2017,
    sections := instr_955_sections,
    defs := instr_955_defs,
    internalRefs := instr_955_internalRefs,
    externalRefs := instr_955_externalRefs,
    defRefs := instr_955_defRefs }
theorem instr_955_missing_sec : internalMissingSectionFaults instr_955 = [] := by decide +kernel
theorem instr_955_omitted_sec : internalOmittedSectionFaults instr_955 = [] := by decide +kernel
theorem instr_955_missing_sub : internalMissingSubFaults instr_955 = [] := by decide +kernel
theorem instr_955_omitted_sub : internalOmittedSubFaults instr_955 = [] := by decide +kernel
theorem instr_955_external : externalFaults statuteIndex statuteIndexTree instr_955 = [] := by decide +kernel
theorem instr_955_defrefs : defRefFaults instr_955 = [] := by decide +kernel
theorem instr_955_dup_secs : duplicateSectionKeys instr_955 = [] := by decide +kernel
theorem instr_955_dup_subs : duplicateSubPaths instr_955 = [] := by decide +kernel
theorem instr_955_body_gaps : bodySectionGaps instr_955 = [] := by decide +kernel

-- ORD-XXIX-1985: Women's University Ordinance, 1985
def instr_956_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Affiliated College", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Dean of University College", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Officer", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Pro-Chancellor", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:Teachers", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:Teaching Unit", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:University College", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"1/v", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩, ⟨"4/iv", .inForce⟩, ⟨"4/v", .inForce⟩, ⟨"4/vi", .inForce⟩, ⟨"4/vii", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩, ⟨"2/x", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_956_sections_1 : List Section :=
  [⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/xiv", .inForce⟩, ⟨"2/xv", .inForce⟩, ⟨"2/xvi", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch1", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def instr_956_sections : List Section :=
  instr_956_sections_0 ++ (instr_956_sections_1)
def instr_956_defs : List String :=
  ["Academic Council", "Affiliated College", "Authority", "Chancellor", "Dean of University College", "Director", "Institute", "Officer", "Prescribed", "Principal", "Pro-Chancellor", "Syndicate", "Teachers", "Teaching Unit", "University", "University College", "Vice-Chancellor"]
def instr_956_internalRefs : List InternalRef :=
  [⟨"body:2", "16", "", 15, 8, "body"⟩, ⟨"body:2", "8", "", 7, 8, "body"⟩, ⟨"body:7", "7", "4", 6, 3, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "3", 9, 2, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:23", "23", "2", 22, 13, "body"⟩, ⟨"body:28", "26", "1", 25, 0, "body"⟩, ⟨"body:29", "29", "1", 28, 0, "body"⟩, ⟨"body:35", "35", "i", 34, 0, "body"⟩]
def instr_956_externalRefs : List (String × String × Nat) :=
  [("body:18", "Trusts Act, 1982", 962), ("body:38", "ACT-XIX-1925", 359)]
def instr_956_defRefs : List (String × String × Nat) :=
  []
def instr_956 : Instr :=
  { code := "ORD-XXIX-1985",
    title := "Women's University Ordinance, 1985",
    year := 1985,
    sections := instr_956_sections,
    defs := instr_956_defs,
    internalRefs := instr_956_internalRefs,
    externalRefs := instr_956_externalRefs,
    defRefs := instr_956_defRefs }
theorem instr_956_missing_sec : internalMissingSectionFaults instr_956 = [] := by decide +kernel
theorem instr_956_omitted_sec : internalOmittedSectionFaults instr_956 = [] := by decide +kernel
theorem instr_956_missing_sub : internalMissingSubFaults instr_956 = [] := by decide +kernel
theorem instr_956_omitted_sub : internalOmittedSubFaults instr_956 = [] := by decide +kernel
theorem instr_956_external : externalFaults statuteIndex statuteIndexTree instr_956 = [("body:18", "Trusts Act, 1982")] := by decide +kernel
theorem instr_956_defrefs : defRefFaults instr_956 = [] := by decide +kernel
theorem instr_956_dup_secs : duplicateSectionKeys instr_956 = [] := by decide +kernel
def instr_956_dup_subs_expected_0 : List (String × String) := [("body:10", "3"), ("body:10", "3")]
theorem instr_956_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_956_sections_0, [], [], [], []⟩ = instr_956_dup_subs_expected_0 := by decide +kernel
def instr_956_dup_subs_expected_1 : List (String × String) := []
theorem instr_956_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_956_sections_1, [], [], [], []⟩ = instr_956_dup_subs_expected_1 := by decide +kernel
theorem instr_956_dup_subs : duplicateSubPaths instr_956 = instr_956_dup_subs_expected_0 ++ (instr_956_dup_subs_expected_1) := ((splitDupSub instr_956_sections_0 (instr_956_sections_1)).trans (appEq instr_956_dup_subs_0 instr_956_dup_subs_1))
theorem instr_956_body_gaps : bodySectionGaps instr_956 = [] := by decide +kernel

-- ORD-XI-1972: Workers' Children (Education) Ordinance, 1972
def instr_957_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:establishment", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:worker", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5A", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩]
def instr_957_defs : List String :=
  ["establishment", "worker"]
def instr_957_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "2", 2, 1, "body"⟩, ⟨"body:4", "3", "", 2, 3, "body"⟩, ⟨"body:5", "3", "", 2, 3, "body"⟩, ⟨"body:5A", "3", "", 2, 3, "body"⟩]
def instr_957_externalRefs : List (String × String × Nat) :=
  [("body:3", "Workers' Children (Amendment) Act, 1973", 962)]
def instr_957_defRefs : List (String × String × Nat) :=
  []
def instr_957 : Instr :=
  { code := "ORD-XI-1972",
    title := "Workers' Children (Education) Ordinance, 1972",
    year := 1972,
    sections := instr_957_sections,
    defs := instr_957_defs,
    internalRefs := instr_957_internalRefs,
    externalRefs := instr_957_externalRefs,
    defRefs := instr_957_defRefs }
theorem instr_957_missing_sec : internalMissingSectionFaults instr_957 = [] := by decide +kernel
theorem instr_957_omitted_sec : internalOmittedSectionFaults instr_957 = [] := by decide +kernel
theorem instr_957_missing_sub : internalMissingSubFaults instr_957 = [] := by decide +kernel
theorem instr_957_omitted_sub : internalOmittedSubFaults instr_957 = [] := by decide +kernel
theorem instr_957_external : externalFaults statuteIndex statuteIndexTree instr_957 = [("body:3", "Workers' Children (Amendment) Act, 1973")] := by decide +kernel
theorem instr_957_defrefs : defRefFaults instr_957 = [] := by decide +kernel
theorem instr_957_dup_secs : duplicateSectionKeys instr_957 = [] := by decide +kernel
theorem instr_957_dup_subs : duplicateSubPaths instr_957 = [] := by decide +kernel
theorem instr_957_body_gaps : bodySectionGaps instr_957 = [] := by decide +kernel

-- ORD-XXXVI-1971: Workers' Welfare Fund Ordinance, 1971
def instr_958_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Governing Body", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:industrial establishment", .inForce⟩, ⟨"f/i", .inForce⟩, ⟨"f/ii", .inForce⟩, ⟨"f/iii", .inForce⟩, ⟨"f/iv", .inForce⟩, ⟨"f/iva", .inForce⟩, ⟨"f/v", .inForce⟩, ⟨"f/vi", .inForce⟩, ⟨"ff", .inForce⟩, ⟨"def:Ordinance", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Secretary", .inForce⟩, ⟨"ha", .inForce⟩, ⟨"def:Taxation Officer", .inForce⟩, ⟨"ha/i", .inForce⟩, ⟨"ha/i", .inForce⟩, ⟨"ha/ii", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/bb", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "4A", .inForce, [⟨"1", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"ca", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "10A", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "11A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "11C", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "11D", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11E", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "11F", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩]
def instr_958_defs : List String :=
  ["Fund", "Governing Body", "industrial establishment", "Ordinance", "prescribed", "Secretary", "Taxation Officer"]
def instr_958_internalRefs : List InternalRef :=
  [⟨"body:2", "7", "", 7, 7, "body"⟩, ⟨"body:2", "2", "13", 1, 26, "body"⟩, ⟨"body:3", "4", "", 3, 10, "body"⟩, ⟨"body:3", "4A", "", 4, 11, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "3", 3, 2, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "3", 3, 2, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4A", "4", "1", 3, 0, "body"⟩, ⟨"body:4A", "4", "1", 3, 0, "body"⟩, ⟨"body:4A", "4", "", 3, 10, "body"⟩, ⟨"body:4A", "4A", "2", 4, 2, "body"⟩, ⟨"body:4A", "4A", "1", 4, 0, "body"⟩, ⟨"body:4A", "4A", "2", 4, 2, "body"⟩, ⟨"body:4A", "4A", "4", 4, 6, "body"⟩, ⟨"body:4A", "4A", "6", 4, 8, "body"⟩, ⟨"body:4A", "4A", "4", 4, 6, "body"⟩, ⟨"body:4A", "4A", "1", 4, 0, "body"⟩, ⟨"body:10", "9", "", 9, 0, "body"⟩, ⟨"body:10", "6", "a", 6, 0, "body"⟩, ⟨"body:10", "6", "b", 6, 1, "body"⟩, ⟨"body:10A", "10", "a", 10, 0, "body"⟩, ⟨"body:11", "11", "b", 12, 1, "body"⟩, ⟨"body:11A", "10", "a", 10, 0, "body"⟩, ⟨"body:11B", "11C", "a", 15, 0, "body"⟩, ⟨"body:11B", "11B", "3", 14, 2, "body"⟩, ⟨"body:11C", "11D", "", 16, 6, "body"⟩, ⟨"body:11C", "11E", "", 17, 7, "body"⟩, ⟨"body:11D", "11E", "", 17, 7, "body"⟩, ⟨"body:11D", "11D", "1", 16, 0, "body"⟩, ⟨"body:11E", "11E", "3", 17, 2, "body"⟩, ⟨"body:11E", "11E", "4", 17, 3, "body"⟩, ⟨"body:11F", "11D", "", 16, 6, "body"⟩, ⟨"body:11F", "1", "", 0, 3, "body"⟩, ⟨"body:12", "10", "e", 10, 5, "body"⟩, ⟨"body:12", "10", "f", 10, 6, "body"⟩, ⟨"body:13", "4", "", 3, 10, "body"⟩]
def instr_958_externalRefs : List (String × String × Nat) :=
  [("body:2", "PK-1969-WEST-PAKISTAN-SHOPS-AND-ESTABLISHMENTS-ORDINANCE-1969", 947), ("body:3", "ACT-XII-1968", 309), ("body:8", "ACT-XLV-1860", 399), ("body:11", "ORD-X-1961", 775), ("body:11D", "ACT-IV-1936", 84), ("body:11E", "West Pakistan Urban Rent Restriction Ordinance, 1959", 962), ("body:11E", "ACT-VIII-1953", 246)]
def instr_958_defRefs : List (String × String × Nat) :=
  []
def instr_958 : Instr :=
  { code := "ORD-XXXVI-1971",
    title := "Workers' Welfare Fund Ordinance, 1971",
    year := 1971,
    sections := instr_958_sections,
    defs := instr_958_defs,
    internalRefs := instr_958_internalRefs,
    externalRefs := instr_958_externalRefs,
    defRefs := instr_958_defRefs }
theorem instr_958_missing_sec : internalMissingSectionFaults instr_958 = [] := by decide +kernel
theorem instr_958_omitted_sec : internalOmittedSectionFaults instr_958 = [] := by decide +kernel
theorem instr_958_missing_sub : internalMissingSubFaults instr_958 = [("body:2", "2", "13")] := by decide +kernel
theorem instr_958_omitted_sub : internalOmittedSubFaults instr_958 = [] := by decide +kernel
theorem instr_958_external : externalFaults statuteIndex statuteIndexTree instr_958 = [("body:11E", "West Pakistan Urban Rent Restriction Ordinance, 1959")] := by decide +kernel
theorem instr_958_defrefs : defRefFaults instr_958 = [] := by decide +kernel
theorem instr_958_dup_secs : duplicateSectionKeys instr_958 = [] := by decide +kernel
theorem instr_958_dup_subs : duplicateSubPaths instr_958 = [("body:2", "ha/i")] := by decide +kernel
theorem instr_958_body_gaps : bodySectionGaps instr_958 = [] := by decide +kernel

-- ACT-VIII-1923: Workmen's Compensation Act, 1923
def instr_959_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:minor", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Commissioner", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:compensation", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:dependent", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:employer", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:managing agent", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:partial disablement", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:qualified medical practitioner", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:seaman", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:total disablement", .inForce⟩, ⟨"1/ll", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:wages", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:workman", .inForce⟩, ⟨"1/n/i", .inForce⟩, ⟨"1/n/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/i/a", .inForce⟩, ⟨"1/i/b", .inForce⟩, ⟨"1/i/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10B", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10C", .inForce, []⟩,
   ⟨"body", "10D", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "18A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "30A", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/ee", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩]⟩,
   ⟨"body", "33", .repealed, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩]
def instr_959_sections_1 : List Section :=
  [⟨"sch1", "6", .inForce, []⟩,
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
   ⟨"sch2", "19", .inForce, []⟩,
   ⟨"sch2", "20", .inForce, []⟩,
   ⟨"sch2", "21", .inForce, []⟩,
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
   ⟨"sch2", "42", .inForce, []⟩,
   ⟨"sch2", "43", .inForce, []⟩,
   ⟨"sch2", "44", .inForce, []⟩,
   ⟨"sch2", "45", .inForce, []⟩,
   ⟨"sch2", "46", .inForce, []⟩,
   ⟨"sch2", "47", .inForce, []⟩,
   ⟨"sch2", "48", .inForce, []⟩]
def instr_959_sections : List Section :=
  instr_959_sections_0 ++ (instr_959_sections_1)
def instr_959_defs : List String :=
  ["minor", "Commissioner", "compensation", "dependent", "employer", "managing agent", "partial disablement", "prescribed", "qualified medical practitioner", "seaman", "total disablement", "wages", "workman"]
def instr_959_internalRefs : List InternalRef :=
  [⟨"body:2", "20", "", 24, 4, "body"⟩, ⟨"body:3", "3", "2", 2, 7, "body"⟩, ⟨"body:3", "3", "2", 2, 7, "body"⟩, ⟨"body:3", "3", "3", 2, 9, "body"⟩, ⟨"body:8", "31", "", 37, 2, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "4", 7, 4, "body"⟩, ⟨"body:8", "8", "8", 7, 8, "body"⟩, ⟨"body:10", "3", "2", 2, 7, "body"⟩, ⟨"body:10B", "10B", "1", 11, 0, "body"⟩, ⟨"body:11", "4", "1", 3, 0, "body"⟩, ⟨"body:11", "11", "1", 14, 0, "body"⟩, ⟨"body:11", "11", "1", 14, 0, "body"⟩, ⟨"body:11", "11", "2", 14, 2, "body"⟩, ⟨"body:11", "11", "3", 14, 3, "body"⟩, ⟨"body:11", "11", "2", 14, 2, "body"⟩, ⟨"body:11", "11", "3", 14, 3, "body"⟩, ⟨"body:13", "12", "", 15, 4, "body"⟩, ⟨"body:14", "14", "1", 17, 0, "body"⟩, ⟨"body:14", "14", "4", 17, 4, "body"⟩, ⟨"body:14", "14", "3", 17, 2, "body"⟩, ⟨"body:14", "14", "1", 17, 0, "body"⟩, ⟨"body:18A", "10", "3", 9, 5, "body"⟩, ⟨"body:18A", "10A", "1", 10, 0, "body"⟩, ⟨"body:18A", "10B", "", 11, 3, "body"⟩, ⟨"body:18A", "16", "", 19, 0, "body"⟩, ⟨"body:18A", "10D", "", 13, 0, "body"⟩, ⟨"body:21", "21", "2", 25, 2, "body"⟩, ⟨"body:28", "28", "1", 33, 0, "body"⟩, ⟨"body:29", "28", "", 33, 6, "body"⟩, ⟨"body:29", "4", "1", 3, 0, "body"⟩, ⟨"body:30", "12", "2", 15, 1, "body"⟩, ⟨"body:30", "30", "1/b", 35, 2, "body"⟩, ⟨"body:30", "30", "1/a", 35, 1, "body"⟩, ⟨"body:30A", "30", "1/a", 35, 1, "body"⟩, ⟨"body:32", "6", "", 5, 2, "body"⟩, ⟨"body:32", "11", "1", 14, 0, "body"⟩, ⟨"body:32", "8", "4", 7, 4, "body"⟩, ⟨"body:32", "10", "3", 9, 5, "body"⟩, ⟨"body:32", "10A", "", 10, 4, "body"⟩, ⟨"body:32", "10B", "", 11, 3, "body"⟩, ⟨"body:34", "32", "", 38, 18, "body"⟩, ⟨"body:35", "8", "4", 7, 4, "body"⟩, ⟨"body:35", "8", "5", 7, 5, "body"⟩]
def instr_959_externalRefs : List (String × String × Nat) :=
  [("body:2", "Industrial Relations Ordinance, 1969", 962), ("body:2", "ACT-IX-1890", 104), ("body:14", "ACT-V-1920", 169), ("body:14", "Companies Act, 1913", 962), ("body:15", "Pensions (Navy, Army, Air Force and Mercantile Marine) Act, 1939", 962), ("body:18", "ACT-XXV-1934", 550), ("body:18", "ACT-XXV-1934", 550), ("body:20", "ACT-XLV-1860", 399), ("body:23", "ACT-V-1908", 165), ("body:23", "ACT-V-1898", 164), ("body:28", "ACT-IX-1872", 102), ("body:30", "ACT-IX-1908", 106), ("body:30", "Labour Laws (Amendment) Act, 1975", 962), ("body:31", "ACT-I-1890", 4), ("body:34", "ACT-X-1897", 260)]
def instr_959_defRefs : List (String × String × Nat) :=
  []
def instr_959 : Instr :=
  { code := "ACT-VIII-1923",
    title := "Workmen's Compensation Act, 1923",
    year := 1923,
    sections := instr_959_sections,
    defs := instr_959_defs,
    internalRefs := instr_959_internalRefs,
    externalRefs := instr_959_externalRefs,
    defRefs := instr_959_defRefs }
theorem instr_959_missing_sec : internalMissingSectionFaults instr_959 = [] := by decide +kernel
theorem instr_959_omitted_sec : internalOmittedSectionFaults instr_959 = [] := by decide +kernel
theorem instr_959_missing_sub : internalMissingSubFaults instr_959 = [] := by decide +kernel
theorem instr_959_omitted_sub : internalOmittedSubFaults instr_959 = [] := by decide +kernel
theorem instr_959_external : externalFaults statuteIndex statuteIndexTree instr_959 = [("body:2", "Industrial Relations Ordinance, 1969"), ("body:14", "Companies Act, 1913"), ("body:15", "Pensions (Navy, Army, Air Force and Mercantile Marine) Act, 1939"), ("body:30", "Labour Laws (Amendment) Act, 1975")] := by decide +kernel
theorem instr_959_defrefs : defRefFaults instr_959 = [] := by decide +kernel
theorem instr_959_dup_secs : duplicateSectionKeys instr_959 = ["sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:5", "sch1:6"] := by decide +kernel
def instr_959_dup_subs_expected_0 : List (String × String) := [("body:4", "1/i")]
theorem instr_959_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_959_sections_0, [], [], [], []⟩ = instr_959_dup_subs_expected_0 := by decide +kernel
def instr_959_dup_subs_expected_1 : List (String × String) := []
theorem instr_959_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_959_sections_1, [], [], [], []⟩ = instr_959_dup_subs_expected_1 := by decide +kernel
theorem instr_959_dup_subs : duplicateSubPaths instr_959 = instr_959_dup_subs_expected_0 ++ (instr_959_dup_subs_expected_1) := ((splitDupSub instr_959_sections_0 (instr_959_sections_1)).trans (appEq instr_959_dup_subs_0 instr_959_dup_subs_1))
theorem instr_959_body_gaps : bodySectionGaps instr_959 = [] := by decide +kernel

-- ACT-VII-1903: Works of Defence Act, 1903
def instr_960_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:land", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:person interested", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Division", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:General Officer Commanding the Division", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Commanding Officer", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Collector", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"i/i", .inForce⟩, ⟨"i/ii", .inForce⟩, ⟨"i/iii", .inForce⟩, ⟨"i/iv", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:work of defence", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Clearance Area", .inForce⟩, ⟨"k/i", .inForce⟩, ⟨"k/ii", .inForce⟩, ⟨"k/iii", .inForce⟩, ⟨"k/iv", .inForce⟩, ⟨"k/v", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Funnel Area", .inForce⟩, ⟨"v", .inForce⟩, ⟨"v", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Area of Restricted Height", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Inner Horizontal Surface", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Inner Conical Surface", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Outer Horizontal Surface", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Transition Surface", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "7A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_960_defs : List String :=
  ["land", "person interested", "Division", "General Officer Commanding the Division", "Commanding Officer", "Collector", "Court", "work of defence", "Clearance Area", "Funnel Area", "Area of Restricted Height", "Inner Horizontal Surface", "Inner Conical Surface", "Outer Horizontal Surface", "Transition Surface"]
def instr_960_internalRefs : List InternalRef :=
  [⟨"body:2", "12", "", 12, 3, "body"⟩, ⟨"body:2", "6", "1", 5, 0, "body"⟩, ⟨"body:2", "6", "3", 5, 4, "body"⟩, ⟨"body:2", "3", "2", 2, 1, "body"⟩, ⟨"body:2", "2", "k", 1, 23, "body"⟩, ⟨"body:2", "2", "k", 1, 23, "body"⟩, ⟨"body:3", "7", "", 6, 10, "body"⟩, ⟨"body:4", "3", "2", 2, 1, "body"⟩, ⟨"body:6", "3", "", 2, 3, "body"⟩, ⟨"body:6", "12", "", 12, 3, "body"⟩, ⟨"body:6", "3", "2", 2, 1, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:6", "6", "3", 5, 4, "body"⟩, ⟨"body:6", "6", "4", 5, 5, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "3", 5, 4, "body"⟩, ⟨"body:6", "6", "4", 5, 5, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:7", "3", "2", 2, 1, "body"⟩, ⟨"body:7", "39", "4", 39, 4, "body"⟩, ⟨"body:7", "7", "a", 6, 0, "body"⟩, ⟨"body:7", "7", "a", 6, 0, "body"⟩, ⟨"body:7", "7", "b", 6, 6, "body"⟩, ⟨"body:7A", "3", "2", 2, 1, "body"⟩, ⟨"body:9", "3", "", 2, 3, "body"⟩, ⟨"body:9", "6", "3", 5, 4, "body"⟩, ⟨"body:9", "6", "3", 5, 4, "body"⟩, ⟨"body:9", "7", "", 6, 10, "body"⟩, ⟨"body:9", "8", "", 8, 0, "body"⟩, ⟨"body:11", "9", "", 9, 7, "body"⟩, ⟨"body:11", "10", "", 10, 0, "body"⟩, ⟨"body:12", "9", "", 9, 7, "body"⟩, ⟨"body:12", "8", "", 8, 0, "body"⟩, ⟨"body:12", "6", "", 5, 6, "body"⟩, ⟨"body:12", "7", "", 6, 10, "body"⟩, ⟨"body:13", "6", "", 5, 6, "body"⟩, ⟨"body:13", "7", "", 6, 10, "body"⟩, ⟨"body:16", "23", "", 23, 7, "body"⟩, ⟨"body:16", "24", "", 24, 5, "body"⟩, ⟨"body:17", "6", "", 5, 6, "body"⟩, ⟨"body:17", "9", "", 9, 7, "body"⟩, ⟨"body:17", "12", "", 12, 3, "body"⟩, ⟨"body:17", "9", "", 9, 7, "body"⟩, ⟨"body:17", "10", "", 10, 0, "body"⟩, ⟨"body:17", "16", "", 16, 0, "body"⟩, ⟨"body:18", "13", "2", 13, 1, "body"⟩, ⟨"body:19", "6", "", 5, 6, "body"⟩, ⟨"body:19", "7", "", 6, 10, "body"⟩, ⟨"body:19", "12", "", 12, 3, "body"⟩, ⟨"body:23", "3", "", 2, 3, "body"⟩, ⟨"body:23", "6", "", 5, 6, "body"⟩, ⟨"body:23", "6", "", 5, 6, "body"⟩, ⟨"body:23", "6", "", 5, 6, "body"⟩, ⟨"body:23", "7", "", 6, 10, "body"⟩, ⟨"body:24", "3", "", 2, 3, "body"⟩, ⟨"body:25", "9", "", 9, 7, "body"⟩, ⟨"body:25", "12", "", 12, 3, "body"⟩, ⟨"body:26", "23", "1/a", 23, 1, "body"⟩, ⟨"body:30", "12", "", 12, 3, "body"⟩, ⟨"body:31", "12", "", 12, 3, "body"⟩, ⟨"body:31", "18", "", 18, 5, "body"⟩, ⟨"body:31", "18", "", 18, 5, "body"⟩, ⟨"body:31", "31", "2", 31, 1, "body"⟩, ⟨"body:31", "31", "3", 31, 2, "body"⟩, ⟨"body:32", "31", "2", 31, 1, "body"⟩, ⟨"body:33", "32", "", 32, 8, "body"⟩, ⟨"body:35", "3", "2", 2, 1, "body"⟩, ⟨"body:36", "4", "", 3, 1, "body"⟩, ⟨"body:36", "6", "", 5, 6, "body"⟩, ⟨"body:36", "8", "", 8, 0, "body"⟩, ⟨"body:36", "6", "", 5, 6, "body"⟩, ⟨"body:36", "7", "", 6, 10, "body"⟩, ⟨"body:36", "7A", "", 7, 2, "body"⟩, ⟨"body:37", "6", "", 5, 6, "body"⟩, ⟨"body:38", "6", "", 5, 6, "body"⟩, ⟨"body:39", "12", "", 12, 3, "body"⟩, ⟨"body:39", "23", "1/c", 23, 3, "body"⟩, ⟨"body:39", "3", "", 2, 3, "body"⟩, ⟨"body:39", "10", "", 10, 0, "body"⟩, ⟨"body:39", "12", "", 12, 3, "body"⟩, ⟨"body:39", "7", "a", 6, 0, "body"⟩, ⟨"body:39", "39", "2", 39, 2, "body"⟩, ⟨"body:44", "44", "1", 44, 0, "body"⟩, ⟨"body:44", "44", "1", 44, 0, "body"⟩]
def instr_960_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1908", 165), ("body:11", "ACT-XLV-1860", 399), ("body:11", "ACT-XLV-1860", 399), ("body:15", "ACT-V-1908", 165), ("body:42", "ACT-V-1908", 165), ("body:43", "ACT-V-1908", 165)]
def instr_960_defRefs : List (String × String × Nat) :=
  []
def instr_960 : Instr :=
  { code := "ACT-VII-1903",
    title := "Works of Defence Act, 1903",
    year := 1903,
    sections := instr_960_sections,
    defs := instr_960_defs,
    internalRefs := instr_960_internalRefs,
    externalRefs := instr_960_externalRefs,
    defRefs := instr_960_defRefs }
theorem instr_960_missing_sec : internalMissingSectionFaults instr_960 = [] := by decide +kernel
theorem instr_960_omitted_sec : internalOmittedSectionFaults instr_960 = [] := by decide +kernel
theorem instr_960_missing_sub : internalMissingSubFaults instr_960 = [] := by decide +kernel
theorem instr_960_omitted_sub : internalOmittedSubFaults instr_960 = [] := by decide +kernel
theorem instr_960_external : externalFaults statuteIndex statuteIndexTree instr_960 = [] := by decide +kernel
theorem instr_960_defrefs : defRefFaults instr_960 = [] := by decide +kernel
theorem instr_960_dup_secs : duplicateSectionKeys instr_960 = [] := by decide +kernel
theorem instr_960_dup_subs : duplicateSubPaths instr_960 = [("body:2", "v")] := by decide +kernel
theorem instr_960_body_gaps : bodySectionGaps instr_960 = [] := by decide +kernel

-- ACT-XV-2020: Zainab Alert, Response and Recovery Act, 2020
def instr_961_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Act", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Alert", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Alert system", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Abduction", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Abductor", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Child", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:missing child", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:organization", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:rape", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:recovery", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:response", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:ZARRA", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"a/v", .inForce⟩, ⟨"a/vi", .inForce⟩, ⟨"a/vii", .inForce⟩, ⟨"a/viii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩, ⟨"b/v", .inForce⟩, ⟨"b/vi", .inForce⟩, ⟨"b/vii", .inForce⟩, ⟨"b/viii", .inForce⟩, ⟨"b/ix", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"c/iv", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩, ⟨"d/iv", .inForce⟩, ⟨"d/v", .inForce⟩, ⟨"d/vi", .inForce⟩, ⟨"e", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"e/iii", .inForce⟩, ⟨"e/iv", .inForce⟩, ⟨"e/v", .inForce⟩, ⟨"f", .inForce⟩, ⟨"f/i", .inForce⟩, ⟨"f/ii", .inForce⟩, ⟨"f/iii", .inForce⟩, ⟨"f/iv", .inForce⟩, ⟨"f/v", .inForce⟩, ⟨"f/vi", .inForce⟩, ⟨"g", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"g/ii", .inForce⟩, ⟨"g/iii", .inForce⟩, ⟨"g/iv", .inForce⟩, ⟨"g/v", .inForce⟩, ⟨"g/vi", .inForce⟩, ⟨"g/vii", .inForce⟩, ⟨"g/viii", .inForce⟩, ⟨"g/ix", .inForce⟩, ⟨"g/x", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"i/ii", .inForce⟩, ⟨"i/iii", .inForce⟩]⟩]
def instr_961_defs : List String :=
  ["Act", "Alert", "Alert system", "Abduction", "Abductor", "Board", "Child", "Code", "Government", "missing child", "organization", "rape", "recovery", "response", "ZARRA"]
def instr_961_internalRefs : List InternalRef :=
  [⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:9", "8", "", 7, 3, "body"⟩, ⟨"body:16", "15", "", 14, 1, "body"⟩, ⟨"body:17", "7", "1", 6, 0, "body"⟩]
def instr_961_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-XXI-2018", 505), ("body:2", "ACT-V-1898", 164), ("body:8", "ACT-V-1898", 164), ("body:8", "ACT-V-1898", 164), ("body:13", "ACT-XLV-1860", 399), ("body:14", "ACT-XXII-2018", 516), ("body:15", "ACT-XLV-1860", 399), ("body:15", "ACT-XLV-1860", 399), ("body:15", "ACT-XLV-1860", 399), ("body:15", "ACT-XLV-1860", 399), ("body:15", "ACT-XLV-1860", 399), ("body:15", "ACT-XLV-1860", 399), ("body:15", "ACT-XLV-1860", 399), ("body:15", "ACT-XLV-1860", 399), ("body:15", "ACT-XLV-1860", 399), ("body:15", "ACT-XLV-1860", 399), ("body:15", "ACT-XLV-1860", 399), ("body:15", "ACT-XLV-1860", 399), ("body:15", "ACT-XLV-1860", 399), ("body:15", "ACT-XLV-1860", 399), ("body:15", "ACT-XLV-1860", 399), ("body:15", "ACT-XLV-1860", 399)]
def instr_961_defRefs : List (String × String × Nat) :=
  []
def instr_961 : Instr :=
  { code := "ACT-XV-2020",
    title := "Zainab Alert, Response and Recovery Act, 2020",
    year := 2020,
    sections := instr_961_sections,
    defs := instr_961_defs,
    internalRefs := instr_961_internalRefs,
    externalRefs := instr_961_externalRefs,
    defRefs := instr_961_defRefs }
theorem instr_961_missing_sec : internalMissingSectionFaults instr_961 = [] := by decide +kernel
theorem instr_961_omitted_sec : internalOmittedSectionFaults instr_961 = [] := by decide +kernel
theorem instr_961_missing_sub : internalMissingSubFaults instr_961 = [] := by decide +kernel
theorem instr_961_omitted_sub : internalOmittedSubFaults instr_961 = [] := by decide +kernel
theorem instr_961_external : externalFaults statuteIndex statuteIndexTree instr_961 = [] := by decide +kernel
theorem instr_961_defrefs : defRefFaults instr_961 = [] := by decide +kernel
theorem instr_961_dup_secs : duplicateSectionKeys instr_961 = [] := by decide +kernel
theorem instr_961_dup_subs : duplicateSubPaths instr_961 = [] := by decide +kernel
theorem instr_961_body_gaps : bodySectionGaps instr_961 = [] := by decide +kernel

-- ORD-XVIII-1980: Zakat and Ushr Ordinance, 1980
def instr_962_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Administrator-General", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:annuity", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:assets", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:atiyyat", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Central Council", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Chief Administrator", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:company", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Deducting Agency", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:Deduction Date", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:District Committee", .inForce⟩, ⟨"xa", .inForce⟩, ⟨"def:Division concerned", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xia", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:insurer", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:Local Committee", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:locality", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:maturity value", .inForce⟩, ⟨"xva", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:produce", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:Provincial Council", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:recognised Provident Fund", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:return", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:sahib-e-nisab", .inForce⟩, ⟨"xxiii/a", .inForce⟩, ⟨"xxiii/b", .inForce⟩, ⟨"xxiii/c", .inForce⟩, ⟨"xxiii/d", .inForce⟩, ⟨"xxiii/e", .inForce⟩, ⟨"xxiii/f", .inForce⟩, ⟨"xxiii/g", .inForce⟩, ⟨"xxiii/h", .inForce⟩, ⟨"xxiii/i", .inForce⟩, ⟨"xxiii/a", .inForce⟩, ⟨"xxiii/b", .inForce⟩, ⟨"xxiii/j", .inForce⟩, ⟨"xxiii/k", .inForce⟩, ⟨"xxiii/l", .inForce⟩, ⟨"xxiii/m", .inForce⟩, ⟨"xxiii/n", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:security", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:share", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:sub-division", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:surrender value", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:survival benefit", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"xxixa", .inForce⟩, ⟨"def:Tehsil Committee", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"def:Valuation Date", .inForce⟩, ⟨"xxx/a", .inForce⟩, ⟨"xxx/b", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"def:Zakat Fund", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"def:Zakat year", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/a/i", .inForce⟩, ⟨"3/a/ii", .inForce⟩, ⟨"3/a/iii", .inForce⟩, ⟨"3/a/iv", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩, ⟨"b/v", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"c/iv", .inForce⟩, ⟨"c/v", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩, ⟨"d/iv", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_962_sections_1 : List Section :=
  [⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/a/iv", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/prov", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "19A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/a/i", .inForce⟩, ⟨"3/a/ii", .inForce⟩, ⟨"3/a/iii", .inForce⟩, ⟨"3/a/iv", .inForce⟩, ⟨"3/a/v", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩, ⟨"3/b/iii", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"3A/expl", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "21A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "29A", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "9", .inForce, []⟩,
   ⟨"sch1", "10", .inForce, []⟩,
   ⟨"sch1", "11", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "1A", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch2", "1", .inForce, []⟩,
   ⟨"sch2", "2", .inForce, []⟩,
   ⟨"sch2", "3", .inForce, []⟩,
   ⟨"sch2", "4", .inForce, []⟩,
   ⟨"sch2", "5", .inForce, []⟩,
   ⟨"sch2", "6", .inForce, []⟩,
   ⟨"sch2", "7", .inForce, [⟨"c", .inForce⟩]⟩]
def instr_962_sections : List Section :=
  instr_962_sections_0 ++ (instr_962_sections_1)
def instr_962_defs : List String :=
  ["Administrator-General", "annuity", "assets", "atiyyat", "Central Council", "Chief Administrator", "company", "Deducting Agency", "Deduction Date", "District Committee", "Division concerned", "insurer", "Local Committee", "locality", "maturity value", "prescribed", "produce", "Provincial Council", "recognised Provident Fund", "return", "rules", "sahib-e-nisab", "security", "share", "sub-division", "surrender value", "survival benefit", "Tehsil Committee", "Valuation Date", "Zakat Fund", "Zakat year"]
def instr_962_internalRefs : List InternalRef :=
  [⟨"body:1", "1", "3", 0, 3, "body"⟩, ⟨"body:2", "13", "", 12, 2, "body"⟩, ⟨"body:2", "12", "", 11, 18, "body"⟩, ⟨"body:2", "15", "", 14, 3, "body"⟩, ⟨"body:2", "16", "", 15, 24, "body"⟩, ⟨"body:2", "18", "", 17, 35, "body"⟩, ⟨"body:2", "14", "", 13, 16, "body"⟩, ⟨"body:2", "17", "", 16, 18, "body"⟩, ⟨"body:2", "17", "", 16, 18, "body"⟩, ⟨"body:2", "7", "", 6, 22, "body"⟩, ⟨"body:2", "2", "b", 1, 86, "body"⟩, ⟨"body:3", "2", "xxiii/a", 1, 48, "body"⟩, ⟨"body:3", "2", "xxiii/b", 1, 49, "body"⟩, ⟨"body:3", "2", "xxiii/c", 1, 50, "body"⟩, ⟨"body:3", "2", "xxiii/d", 1, 51, "body"⟩, ⟨"body:3", "2", "xxiii/e", 1, 52, "body"⟩, ⟨"body:3", "2", "xxiii/f", 1, 53, "body"⟩, ⟨"body:3", "2", "xxiii/g", 1, 54, "body"⟩, ⟨"body:3", "2", "xxiii/h", 1, 55, "body"⟩, ⟨"body:3", "2", "xxiii/i", 1, 56, "body"⟩, ⟨"body:3", "2", "xxiii/j", 1, 59, "body"⟩, ⟨"body:3", "2", "xxiii/k", 1, 60, "body"⟩, ⟨"body:3", "2", "xxiii/l", 1, 61, "body"⟩, ⟨"body:3", "2", "xxiii/m", 1, 62, "body"⟩, ⟨"body:3", "2", "xxiii/n", 1, 63, "body"⟩, ⟨"body:3", "1", "3", 0, 3, "body"⟩, ⟨"body:3", "1", "3", 0, 3, "body"⟩, ⟨"body:3", "3", "2/b", 2, 6, "body"⟩, ⟨"body:3", "3", "2", 2, 4, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:5", "6", "", 5, 9, "body"⟩, ⟨"body:5", "6", "", 5, 9, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:6", "6", "3", 5, 2, "body"⟩, ⟨"body:6", "6", "4", 5, 4, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "4", 5, 4, "body"⟩, ⟨"body:6", "6", "5", 5, 6, "body"⟩, ⟨"body:8", "8", "iii", 7, 9, "body"⟩, ⟨"body:8", "8", "iii", 7, 9, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩, ⟨"body:11", "11", "3", 10, 2, "body"⟩, ⟨"body:12", "12", "6", 11, 16, "body"⟩, ⟨"body:14", "14", "5", 13, 11, "body"⟩, ⟨"body:14", "14", "7", 13, 13, "body"⟩, ⟨"body:16", "16", "2/a", 15, 2, "body"⟩, ⟨"body:16", "16", "7", 15, 19, "body"⟩, ⟨"body:16", "16", "3", 15, 9, "body"⟩, ⟨"body:16", "16", "7", 15, 19, "body"⟩, ⟨"body:16", "16", "9", 15, 21, "body"⟩, ⟨"body:17", "17", "2/a", 16, 5, "body"⟩, ⟨"body:17", "17", "7", 16, 14, "body"⟩, ⟨"body:17", "17", "3", 16, 9, "body"⟩, ⟨"body:17", "17", "9", 16, 16, "body"⟩, ⟨"body:18", "18", "4", 17, 21, "body"⟩, ⟨"body:18", "18", "9", 17, 28, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:18", "18", "4", 17, 21, "body"⟩, ⟨"body:18", "18", "7", 17, 25, "body"⟩, ⟨"body:18", "18", "12", 17, 32, "body"⟩, ⟨"body:19A", "18", "", 17, 35, "body"⟩, ⟨"body:21", "21", "1", 21, 0, "body"⟩, ⟨"body:21", "21", "3/a/i", 21, 12, "body"⟩, ⟨"body:21", "21", "3/a/iii", 21, 14, "body"⟩, ⟨"body:21", "21", "3/a/iv", 21, 15, "body"⟩, ⟨"body:21", "21", "3/a/v", 21, 16, "body"⟩, ⟨"body:21", "21", "3/a/vi", 21, 31, "body"⟩, ⟨"body:21", "21", "3/b/i", 21, 18, "body"⟩, ⟨"body:21", "21", "3/b/ii", 21, 19, "body"⟩, ⟨"body:21", "21", "3/b/iii", 21, 20, "body"⟩, ⟨"body:21", "21", "3/e", 21, 23, "body"⟩, ⟨"body:21", "21", "3A", 21, 25, "body"⟩, ⟨"body:21", "21", "4", 21, 27, "body"⟩, ⟨"body:21", "21", "1", 21, 0, "body"⟩, ⟨"body:21", "21", "3", 21, 10, "body"⟩, ⟨"body:29A", "16", "", 15, 24, "body"⟩, ⟨"body:29A", "17", "", 16, 18, "body"⟩, ⟨"body:29A", "18", "", 17, 35, "body"⟩]
def instr_962_externalRefs : List (String × String × Nat) :=
  [("body:1", "Zakat and Ushr (Third Amendment) Ordinance, 1983", 962), ("body:2", "Companies Act, 1913", 962), ("body:2", "ACT-X-1920", 263), ("body:2", "ACT-XIX-1925", 359), ("body:2", "Income Tax Ordinance, 1979", 962), ("body:2", "ACT-XXI-1860", 494), ("body:2", "Companies Act, 1913", 962), ("body:2", "Income Tax Ordinance, 1979", 962), ("body:2", "ACT-XII-1968", 309), ("body:6", "Finance Act, 1990", 962), ("body:21", "ACT-V-1898", 164), ("body:21", "ACT-V-1898", 164), ("body:21", "ACT-V-1898", 164), ("body:23", "ACT-XLV-1860", 399), ("body:25", "Income-tax Ordinance, 1979", 962), ("body:25", "Wealth-tax Act, 1963", 962), ("body:29A", "Zakat and Ushr (Amendment) Ordinance, 2000", 962), ("body:30", "Zakat and Ushr (Organisation) Ordinance, 1979", 962), ("sch1:3", "ACT-XXVI-1881", 561)]
def instr_962_defRefs : List (String × String × Nat) :=
  []
def instr_962 : Instr :=
  { code := "ORD-XVIII-1980",
    title := "Zakat and Ushr Ordinance, 1980",
    year := 1980,
    sections := instr_962_sections,
    defs := instr_962_defs,
    internalRefs := instr_962_internalRefs,
    externalRefs := instr_962_externalRefs,
    defRefs := instr_962_defRefs }
theorem instr_962_missing_sec : internalMissingSectionFaults instr_962 = [] := by decide +kernel
theorem instr_962_omitted_sec : internalOmittedSectionFaults instr_962 = [] := by decide +kernel
theorem instr_962_missing_sub : internalMissingSubFaults instr_962 = [("body:2", "2", "b"), ("body:8", "8", "iii"), ("body:8", "8", "iii"), ("body:21", "21", "3/a/vi")] := by decide +kernel
theorem instr_962_omitted_sub : internalOmittedSubFaults instr_962 = [] := by decide +kernel
theorem instr_962_external : externalFaults statuteIndex statuteIndexTree instr_962 = [("body:1", "Zakat and Ushr (Third Amendment) Ordinance, 1983"), ("body:2", "Companies Act, 1913"), ("body:2", "Income Tax Ordinance, 1979"), ("body:2", "Companies Act, 1913"), ("body:2", "Income Tax Ordinance, 1979"), ("body:6", "Finance Act, 1990"), ("body:25", "Income-tax Ordinance, 1979"), ("body:25", "Wealth-tax Act, 1963"), ("body:29A", "Zakat and Ushr (Amendment) Ordinance, 2000"), ("body:30", "Zakat and Ushr (Organisation) Ordinance, 1979")] := by decide +kernel
theorem instr_962_defrefs : defRefFaults instr_962 = [] := by decide +kernel
theorem instr_962_dup_secs : duplicateSectionKeys instr_962 = ["sch1:2", "sch1:2", "sch1:2", "sch1:2", "sch1:2", "sch1:2", "sch1:2", "sch1:3", "sch1:4", "sch1:5", "sch1:6", "sch1:7", "sch1:8"] := by decide +kernel
def instr_962_dup_subs_expected_0 : List (String × String) := [("body:2", "xxiii/a"), ("body:2", "xxiii/b")]
theorem instr_962_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_962_sections_0, [], [], [], []⟩ = instr_962_dup_subs_expected_0 := by decide +kernel
def instr_962_dup_subs_expected_1 : List (String × String) := [("body:18", "1/a"), ("body:18", "1/b"), ("body:18", "1/c")]
theorem instr_962_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_962_sections_1, [], [], [], []⟩ = instr_962_dup_subs_expected_1 := by decide +kernel
theorem instr_962_dup_subs : duplicateSubPaths instr_962 = instr_962_dup_subs_expected_0 ++ (instr_962_dup_subs_expected_1) := ((splitDupSub instr_962_sections_0 (instr_962_sections_1)).trans (appEq instr_962_dup_subs_0 instr_962_dup_subs_1))
theorem instr_962_body_gaps : bodySectionGaps instr_962 = [] := by decide +kernel

end PkLaw.Gen
