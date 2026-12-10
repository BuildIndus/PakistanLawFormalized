-- shard-weight: 73058 heavy=false
-- Generated shard pk-acts-13 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-XVI-1927, ORD-LXXXVIII-2002, ORD-XXVI-1959, ACT-LX-1973, ACT-XIV-2016, ACT-XI-2016, ACT-IV-2015, ACT-X-1897, ACT-XIV-2011, ACT-XIV-1936, ACT-XVIII-2020, ACT-XVI-2026, ACT-XIII-1899, ACT-XVII-2013, ACT-IV-1899, ACT-XV-1895, PK-1892-GOVERNMENT-MANAGEMENT-OF-PRIVATE-ESTATES-ACT-1892, ACT-X-1892, ACT-V-1873, ACT-III-1893, ACT-III-1926, ACT-VIII-1890, ACT-LI-2023, ORD-LXXVII-2002, ORD-XXXVII-1960, ACT-XIV-1879, ACT-XVII-2024, ACT-XXIV-2018, ORD-LXII-2002, ACT-XII-1997, ACT-LXVIII-1973, ORD-LIII-2002, ACT-XV-1916, ACT-XXX-1930, ACT-XII-1928, ACT-VII-2017, ACT-XXVIII-1946, ACT-XIX-1946, ACT-XV-1856, ACT-XVIII-1937, ACT-XXV-2018, ACT-XXXI-2021, ACT-I-2006, ACT-LXV-1973, ACT-XVIII-2021, ORD-XLII-2001, ACT-XXXV-2020, PK-2020-ICT-RIGHTS-OF-PERSONS-WITH-DISABILITY-ACT-2020, ACT-XXXIII-1920, ACT-XI-2005, ORD-VII-1984, ACT-III-1967, ACT-XXXIX-1950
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

-- ACT-XVI-1927: Forest Act, 1927
def instr_281_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:cattle", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:Forest-officer", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:forest-offence", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:forest-produce", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"4/b/iii", .inForce⟩, ⟨"4/b/iv", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"def:owner", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:river", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:timber", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:tree", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"c", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/c/iv", .inForce⟩, ⟨"1/c/v", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "41A", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, []⟩,
   ⟨"body", "63", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_281_sections_1 : List Section :=
  [⟨"body", "65", .inForce, []⟩,
   ⟨"body", "66", .inForce, []⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, []⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, []⟩,
   ⟨"body", "74", .inForce, []⟩,
   ⟨"body", "75", .inForce, []⟩,
   ⟨"body", "76", .inForce, [⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, []⟩,
   ⟨"body", "78", .inForce, []⟩,
   ⟨"body", "79", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "81", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "82", .inForce, []⟩,
   ⟨"body", "83", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, []⟩,
   ⟨"body", "85", .inForce, []⟩,
   ⟨"body", "85A", .inForce, []⟩,
   ⟨"body", "86", .omitted, []⟩]
def instr_281_sections : List Section :=
  instr_281_sections_0 ++ (instr_281_sections_1)
def instr_281_defs : List String :=
  ["cattle", "Forest-officer", "forest-offence", "forest-produce", "owner", "river", "timber", "tree"]
def instr_281_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1/b", 3, 2, "body"⟩, ⟨"body:4", "4", "1/c", 3, 3, "body"⟩, ⟨"body:5", "4", "", 3, 7, "body"⟩, ⟨"body:6", "4", "", 3, 7, "body"⟩, ⟨"body:6", "4", "", 3, 7, "body"⟩, ⟨"body:7", "6", "", 5, 3, "body"⟩, ⟨"body:7", "4", "", 3, 7, "body"⟩, ⟨"body:7", "5", "", 4, 0, "body"⟩, ⟨"body:7", "6", "", 5, 3, "body"⟩, ⟨"body:9", "7", "", 6, 0, "body"⟩, ⟨"body:9", "20", "", 19, 5, "body"⟩, ⟨"body:9", "6", "", 5, 3, "body"⟩, ⟨"body:10", "10", "3", 9, 2, "body"⟩, ⟨"body:13", "12", "", 11, 0, "body"⟩, ⟨"body:14", "12", "", 11, 0, "body"⟩, ⟨"body:16", "15", "", 14, 5, "body"⟩, ⟨"body:17", "11", "", 10, 10, "body"⟩, ⟨"body:17", "12", "", 11, 0, "body"⟩, ⟨"body:17", "15", "", 14, 5, "body"⟩, ⟨"body:17", "16", "", 15, 0, "body"⟩, ⟨"body:18", "17", "", 16, 1, "body"⟩, ⟨"body:18", "17", "", 16, 1, "body"⟩, ⟨"body:20", "6", "", 5, 3, "body"⟩, ⟨"body:20", "9", "", 8, 0, "body"⟩, ⟨"body:20", "17", "", 16, 1, "body"⟩, ⟨"body:20", "11", "", 10, 10, "body"⟩, ⟨"body:22", "20", "", 19, 5, "body"⟩, ⟨"body:22", "15", "", 14, 5, "body"⟩, ⟨"body:22", "18", "", 17, 4, "body"⟩, ⟨"body:22", "15", "", 14, 5, "body"⟩, ⟨"body:22", "18", "", 17, 4, "body"⟩, ⟨"body:22", "15", "", 14, 5, "body"⟩, ⟨"body:22", "12", "", 11, 0, "body"⟩, ⟨"body:22", "16", "", 15, 0, "body"⟩, ⟨"body:23", "20", "", 19, 5, "body"⟩, ⟨"body:24", "23", "", 22, 0, "body"⟩, ⟨"body:24", "15", "2/c", 14, 4, "body"⟩, ⟨"body:24", "14", "", 13, 0, "body"⟩, ⟨"body:26", "5", "", 4, 0, "body"⟩, ⟨"body:26", "15", "2/c", 14, 4, "body"⟩, ⟨"body:26", "23", "", 22, 0, "body"⟩, ⟨"body:31", "30", "", 29, 3, "body"⟩, ⟨"body:32", "30", "", 29, 3, "body"⟩, ⟨"body:32", "30", "", 29, 3, "body"⟩, ⟨"body:32", "29", "", 28, 4, "body"⟩, ⟨"body:32", "32", "b", 31, 1, "body"⟩, ⟨"body:32", "32", "c", 31, 2, "body"⟩, ⟨"body:33", "30", "", 29, 3, "body"⟩, ⟨"body:33", "30", "", 29, 3, "body"⟩, ⟨"body:33", "30", "", 29, 3, "body"⟩, ⟨"body:33", "30", "", 29, 3, "body"⟩, ⟨"body:33", "32", "", 31, 13, "body"⟩, ⟨"body:34", "32", "", 31, 13, "body"⟩, ⟨"body:34", "30", "", 29, 3, "body"⟩, ⟨"body:34", "33", "", 32, 10, "body"⟩, ⟨"body:34", "29", "", 28, 4, "body"⟩, ⟨"body:35", "35", "1", 34, 0, "body"⟩, ⟨"body:35", "35", "2", 34, 9, "body"⟩, ⟨"body:36", "35", "", 34, 11, "body"⟩, ⟨"body:41A", "41", "", 40, 12, "body"⟩, ⟨"body:41A", "41", "", 40, 12, "body"⟩, ⟨"body:42", "42", "1", 42, 0, "body"⟩, ⟨"body:43", "41", "", 40, 12, "body"⟩, ⟨"body:45", "41", "", 40, 12, "body"⟩, ⟨"body:45", "51", "", 51, 6, "body"⟩, ⟨"body:46", "45", "", 45, 3, "body"⟩, ⟨"body:48", "46", "", 46, 0, "body"⟩, ⟨"body:48", "47", "", 47, 4, "body"⟩, ⟨"body:48", "47", "", 47, 4, "body"⟩, ⟨"body:49", "45", "", 45, 3, "body"⟩, ⟨"body:50", "51", "", 51, 6, "body"⟩, ⟨"body:51", "45", "", 45, 3, "body"⟩, ⟨"body:53", "52", "", 52, 3, "body"⟩, ⟨"body:58", "52", "", 52, 3, "body"⟩, ⟨"body:59", "52", "", 52, 3, "body"⟩, ⟨"body:59", "55", "", 55, 2, "body"⟩, ⟨"body:59", "56", "", 56, 0, "body"⟩, ⟨"body:59", "57", "", 57, 1, "body"⟩, ⟨"body:60", "55", "", 55, 2, "body"⟩, ⟨"body:60", "57", "", 57, 1, "body"⟩, ⟨"body:60", "59", "", 59, 0, "body"⟩, ⟨"body:61", "52", "", 52, 3, "body"⟩, ⟨"body:64", "30", "c", 29, 2, "body"⟩, ⟨"body:65", "64", "", 64, 3, "body"⟩, ⟨"body:68", "62", "", 62, 0, "body"⟩, ⟨"body:68", "63", "", 63, 3, "body"⟩, ⟨"body:68", "68", "1/a", 68, 1, "body"⟩, ⟨"body:71", "70", "", 70, 0, "body"⟩, ⟨"body:72", "72", "1/d", 72, 4, "body"⟩, ⟨"body:79", "79", "1", 79, 0, "body"⟩, ⟨"body:79", "79", "1", 79, 0, "body"⟩, ⟨"body:79", "79", "1", 79, 0, "body"⟩, ⟨"body:80", "80", "1/a", 80, 1, "body"⟩]
def instr_281_externalRefs : List (String × String × Nat) :=
  [("body:11", "ACT-I-1894", 5), ("body:11", "ACT-I-1894", 5), ("body:20", "ACT-I-1894", 5), ("body:37", "ACT-I-1894", 5), ("body:63", "ACT-XLV-1860", 399), ("body:67", "ACT-V-1898", 164), ("body:70", "ACT-I-1871", 0), ("body:71", "ACT-I-1871", 0), ("body:72", "ACT-V-1898", 164), ("body:73", "ACT-XLV-1860", 399), ("body:84", "ACT-I-1894", 5), ("body:85", "ACT-IX-1872", 102)]
def instr_281_defRefs : List (String × String × Nat) :=
  []
def instr_281 : Instr :=
  { code := "ACT-XVI-1927",
    title := "Forest Act, 1927",
    year := 1927,
    sections := instr_281_sections,
    defs := instr_281_defs,
    internalRefs := instr_281_internalRefs,
    externalRefs := instr_281_externalRefs,
    defRefs := instr_281_defRefs }
theorem instr_281_missing_sec : internalMissingSectionFaults instr_281 = [] := by decide +kernel
theorem instr_281_omitted_sec : internalOmittedSectionFaults instr_281 = [] := by decide +kernel
theorem instr_281_missing_sub : internalMissingSubFaults instr_281 = [] := by decide +kernel
theorem instr_281_omitted_sub : internalOmittedSubFaults instr_281 = [] := by decide +kernel
theorem instr_281_external : externalFaults statuteIndex statuteIndexTree instr_281 = [] := by decide +kernel
theorem instr_281_defrefs : defRefFaults instr_281 = [] := by decide +kernel
theorem instr_281_dup_secs : duplicateSectionKeys instr_281 = [] := by decide +kernel
def instr_281_dup_subs_expected_0 : List (String × String) := [("body:32", "c")]
theorem instr_281_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_281_sections_0, [], [], [], []⟩ = instr_281_dup_subs_expected_0 := by decide +kernel
def instr_281_dup_subs_expected_1 : List (String × String) := []
theorem instr_281_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_281_sections_1, [], [], [], []⟩ = instr_281_dup_subs_expected_1 := by decide +kernel
theorem instr_281_dup_subs : duplicateSubPaths instr_281 = instr_281_dup_subs_expected_0 ++ (instr_281_dup_subs_expected_1) := ((splitDupSub instr_281_sections_0 (instr_281_sections_1)).trans (appEq instr_281_dup_subs_0 instr_281_dup_subs_1))
theorem instr_281_body_gaps : bodySectionGaps instr_281 = [] := by decide +kernel

-- ORD-LXXXVIII-2002: Foundation University Ordinance, 2002
def instr_282_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Affiliate Institution", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Board of Governor", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:College", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:President", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Deans", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Head", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Patron", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:Rector", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Teaching Department", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:HEC", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:University Teacher", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"5/g", .inForce⟩, ⟨"5/h", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/j", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩]
def instr_282_sections_1 : List Section :=
  [⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"sch1", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch1", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/e", .inForce⟩]⟩,
   ⟨"sch1", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩]
def instr_282_sections : List Section :=
  instr_282_sections_0 ++ (instr_282_sections_1)
def instr_282_defs : List String :=
  ["Academic Council", "Affiliate Institution", "Authority", "Board of Governor", "Chairman", "Chancellor", "College", "President", "Committee", "Deans", "Director", "Faculty", "Head", "Patron", "Prescribed", "Principal", "Registrar", "Rector", "Rules", "Teaching Department", "HEC", "University", "University Teacher"]
def instr_282_internalRefs : List InternalRef :=
  [⟨"body:2", "7", "", 6, 9, "body"⟩, ⟨"body:26", "26", "1", 25, 0, "body"⟩]
def instr_282_externalRefs : List (String × String × Nat) :=
  [("body:6", "ORD-LIII-2002", 717)]
def instr_282_defRefs : List (String × String × Nat) :=
  []
def instr_282 : Instr :=
  { code := "ORD-LXXXVIII-2002",
    title := "Foundation University Ordinance, 2002",
    year := 2002,
    sections := instr_282_sections,
    defs := instr_282_defs,
    internalRefs := instr_282_internalRefs,
    externalRefs := instr_282_externalRefs,
    defRefs := instr_282_defRefs }
theorem instr_282_missing_sec : internalMissingSectionFaults instr_282 = [] := by decide +kernel
theorem instr_282_omitted_sec : internalOmittedSectionFaults instr_282 = [] := by decide +kernel
theorem instr_282_missing_sub : internalMissingSubFaults instr_282 = [] := by decide +kernel
theorem instr_282_omitted_sub : internalOmittedSubFaults instr_282 = [] := by decide +kernel
theorem instr_282_external : externalFaults statuteIndex statuteIndexTree instr_282 = [] := by decide +kernel
theorem instr_282_defrefs : defRefFaults instr_282 = [] := by decide +kernel
theorem instr_282_dup_secs : duplicateSectionKeys instr_282 = [] := by decide +kernel
def instr_282_dup_subs_expected_0 : List (String × String) := [("body:16", "1/a"), ("body:16", "1/b"), ("body:16", "1/c")]
theorem instr_282_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_282_sections_0, [], [], [], []⟩ = instr_282_dup_subs_expected_0 := by decide +kernel
def instr_282_dup_subs_expected_1 : List (String × String) := [("sch1:8", "4")]
theorem instr_282_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_282_sections_1, [], [], [], []⟩ = instr_282_dup_subs_expected_1 := by decide +kernel
theorem instr_282_dup_subs : duplicateSubPaths instr_282 = instr_282_dup_subs_expected_0 ++ (instr_282_dup_subs_expected_1) := ((splitDupSub instr_282_sections_0 (instr_282_sections_1)).trans (appEq instr_282_dup_subs_0 instr_282_dup_subs_1))
theorem instr_282_body_gaps : bodySectionGaps instr_282 = [] := by decide +kernel

-- ORD-XXVI-1959: Frontier Corps Ordinance, 1959
def instr_283_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:active service", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Commandant", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:custody", .inForce⟩, ⟨"cc", .inForce⟩, ⟨"def:Deputy Inspector General", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Frontier Corps", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Inspector General", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Junior Commissioned Officer", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:member of the Frontier Corps", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:officer", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Political Officer", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/dd", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/e/i", .inForce⟩, ⟨"1/e/iii", .inForce⟩, ⟨"1/e/iv", .inForce⟩, ⟨"1/e/v", .inForce⟩, ⟨"1/e/vi", .inForce⟩, ⟨"1/e/vii", .inForce⟩, ⟨"1/e/viii", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .omitted, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "27", .omitted, []⟩]
def instr_283_defs : List String :=
  ["active service", "Commandant", "custody", "Deputy Inspector General", "Frontier Corps", "Inspector General", "Junior Commissioned Officer", "member of the Frontier Corps", "officer", "Political Officer", "prescribed"]
def instr_283_internalRefs : List InternalRef :=
  [⟨"body:2", "5", "", 4, 3, "body"⟩, ⟨"body:2", "5", "", 4, 3, "body"⟩, ⟨"body:2", "3", "", 2, 1, "body"⟩, ⟨"body:2", "5", "", 4, 3, "body"⟩, ⟨"body:2", "5", "", 4, 3, "body"⟩, ⟨"body:6", "5", "", 4, 3, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:8", "5", "", 4, 3, "body"⟩, ⟨"body:8", "5", "", 4, 3, "body"⟩, ⟨"body:8", "8", "1/a", 7, 1, "body"⟩, ⟨"body:8", "8", "1/c", 7, 3, "body"⟩, ⟨"body:8", "8", "1/d", 7, 4, "body"⟩, ⟨"body:8", "8", "1/dd", 7, 5, "body"⟩, ⟨"body:8", "8", "1/a", 7, 1, "body"⟩, ⟨"body:8", "8", "2", 7, 15, "body"⟩, ⟨"body:8", "8", "2", 7, 15, "body"⟩, ⟨"body:9", "8", "1/e", 7, 6, "body"⟩, ⟨"body:10", "5", "", 4, 3, "body"⟩, ⟨"body:10", "10", "1/c", 9, 3, "body"⟩, ⟨"body:10", "10", "1/d", 9, 4, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "2", 9, 11, "body"⟩, ⟨"body:12", "10", "", 9, 14, "body"⟩, ⟨"body:12", "10", "", 9, 14, "body"⟩, ⟨"body:16", "5", "", 4, 3, "body"⟩, ⟨"body:23", "23", "1", 22, 0, "body"⟩, ⟨"body:26", "5", "", 4, 3, "body"⟩, ⟨"body:26", "10", "", 9, 14, "body"⟩, ⟨"body:26", "12", "", 11, 5, "body"⟩]
def instr_283_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 399), ("body:17", "ACT-V-1898", 164), ("body:17", "ACT-V-1898", 164)]
def instr_283_defRefs : List (String × String × Nat) :=
  []
def instr_283 : Instr :=
  { code := "ORD-XXVI-1959",
    title := "Frontier Corps Ordinance, 1959",
    year := 1959,
    sections := instr_283_sections,
    defs := instr_283_defs,
    internalRefs := instr_283_internalRefs,
    externalRefs := instr_283_externalRefs,
    defRefs := instr_283_defRefs }
theorem instr_283_missing_sec : internalMissingSectionFaults instr_283 = [] := by decide +kernel
theorem instr_283_omitted_sec : internalOmittedSectionFaults instr_283 = [] := by decide +kernel
theorem instr_283_missing_sub : internalMissingSubFaults instr_283 = [] := by decide +kernel
theorem instr_283_omitted_sub : internalOmittedSubFaults instr_283 = [] := by decide +kernel
theorem instr_283_external : externalFaults statuteIndex statuteIndexTree instr_283 = [] := by decide +kernel
theorem instr_283_defrefs : defRefFaults instr_283 = [] := by decide +kernel
theorem instr_283_dup_secs : duplicateSectionKeys instr_283 = [] := by decide +kernel
theorem instr_283_dup_subs : duplicateSubPaths instr_283 = [] := by decide +kernel
theorem instr_283_body_gaps : bodySectionGaps instr_283 = [] := by decide +kernel

-- ACT-LX-1973: Funds Vesting in the President (Transfer) Act, 1973
def instr_284_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩]
def instr_284_defs : List String :=
  []
def instr_284_internalRefs : List InternalRef :=
  []
def instr_284_externalRefs : List (String × String × Nat) :=
  []
def instr_284_defRefs : List (String × String × Nat) :=
  []
def instr_284 : Instr :=
  { code := "ACT-LX-1973",
    title := "Funds Vesting in the President (Transfer) Act, 1973",
    year := 1973,
    sections := instr_284_sections,
    defs := instr_284_defs,
    internalRefs := instr_284_internalRefs,
    externalRefs := instr_284_externalRefs,
    defRefs := instr_284_defRefs }
theorem instr_284_missing_sec : internalMissingSectionFaults instr_284 = [] := by decide +kernel
theorem instr_284_omitted_sec : internalOmittedSectionFaults instr_284 = [] := by decide +kernel
theorem instr_284_missing_sub : internalMissingSubFaults instr_284 = [] := by decide +kernel
theorem instr_284_omitted_sub : internalOmittedSubFaults instr_284 = [] := by decide +kernel
theorem instr_284_external : externalFaults statuteIndex statuteIndexTree instr_284 = [] := by decide +kernel
theorem instr_284_defrefs : defRefFaults instr_284 = [] := by decide +kernel
theorem instr_284_dup_secs : duplicateSectionKeys instr_284 = [] := by decide +kernel
theorem instr_284_dup_subs : duplicateSubPaths instr_284 = [] := by decide +kernel
theorem instr_284_body_gaps : bodySectionGaps instr_284 = [] := by decide +kernel

-- ACT-XIV-2016: Futures Market Act, 2016
def instr_285_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:accredited", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/a/iv", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:bank", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:clearing facility", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:clearing house", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:clearing member", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/a", .inForce⟩, ⟨"10/b", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/expl", .inForce⟩, ⟨"12", .inForce⟩, ⟨"def:control", .inForce⟩, ⟨"13", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"14", .inForce⟩, ⟨"def:customer", .inForce⟩, ⟨"15", .inForce⟩, ⟨"def:customer assets", .inForce⟩, ⟨"16", .inForce⟩, ⟨"def:customer money", .inForce⟩, ⟨"17", .inForce⟩, ⟨"def:default proceedings", .inForce⟩, ⟨"18", .inForce⟩, ⟨"def:default regulations", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩, ⟨"def:derivative contract", .inForce⟩, ⟨"20/a", .inForce⟩, ⟨"20/b", .inForce⟩, ⟨"20/c", .inForce⟩, ⟨"20/d", .inForce⟩, ⟨"21", .inForce⟩, ⟨"def:family", .inForce⟩, ⟨"22", .inForce⟩, ⟨"def:financial instrument", .inForce⟩, ⟨"23", .inForce⟩, ⟨"def:futures adviser", .inForce⟩, ⟨"23/a", .inForce⟩, ⟨"23/b", .inForce⟩, ⟨"23/b/i", .inForce⟩, ⟨"23/b/ii", .inForce⟩, ⟨"24", .inForce⟩, ⟨"def:futures broker", .inForce⟩, ⟨"24/a", .inForce⟩, ⟨"24/b", .inForce⟩, ⟨"25", .inForce⟩, ⟨"def:futures contract", .inForce⟩, ⟨"25/i", .inForce⟩, ⟨"25/ii", .inForce⟩, ⟨"25/iii", .inForce⟩, ⟨"26", .inForce⟩, ⟨"def:futures exchange", .inForce⟩, ⟨"27", .inForce⟩, ⟨"def:futures market", .inForce⟩, ⟨"28", .inForce⟩, ⟨"29", .inForce⟩, ⟨"def:licensed person", .inForce⟩, ⟨"30", .inForce⟩, ⟨"def:majority shareholder", .inForce⟩, ⟨"31", .inForce⟩, ⟨"def:margin", .inForce⟩, ⟨"32", .inForce⟩, ⟨"def:market contract", .inForce⟩, ⟨"32/a", .inForce⟩, ⟨"32/b", .inForce⟩, ⟨"33", .inForce⟩, ⟨"def:money", .inForce⟩, ⟨"34", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"35", .inForce⟩, ⟨"36", .inForce⟩, ⟨"37", .inForce⟩, ⟨"38", .inForce⟩, ⟨"def:quotation and trade reporting system", .inForce⟩, ⟨"39", .inForce⟩, ⟨"def:record", .inForce⟩, ⟨"40", .inForce⟩, ⟨"def:regulated activity", .inForce⟩, ⟨"41", .inForce⟩, ⟨"def:regulated person", .inForce⟩, ⟨"42", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"43", .inForce⟩, ⟨"def:representative", .inForce⟩, ⟨"44", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"45", .inForce⟩, ⟨"45/a", .inForce⟩, ⟨"45/shares", .inForce⟩, ⟨"45/b", .inForce⟩, ⟨"45/c", .inForce⟩, ⟨"45/d", .inForce⟩, ⟨"45/e", .inForce⟩, ⟨"45/f", .inForce⟩, ⟨"45/g", .inForce⟩, ⟨"45/h", .inForce⟩, ⟨"46", .inForce⟩, ⟨"def:securities broker", .inForce⟩, ⟨"47", .inForce⟩, ⟨"def:senior management officers", .inForce⟩, ⟨"48", .inForce⟩, ⟨"def:securities exchange", .inForce⟩, ⟨"49", .inForce⟩, ⟨"50", .inForce⟩, ⟨"50/a", .inForce⟩, ⟨"50/b", .inForce⟩, ⟨"51", .inForce⟩, ⟨"def:trading in futures contracts", .inForce⟩, ⟨"51/a", .inForce⟩, ⟨"51/b", .inForce⟩, ⟨"52", .inForce⟩, ⟨"def:TRE certificate", .inForce⟩, ⟨"53", .inForce⟩, ⟨"def:TRE certificate holder", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/a/i", .inForce⟩, ⟨"6/a/ii", .inForce⟩, ⟨"6/a/iii", .inForce⟩, ⟨"6/a/iv", .inForce⟩, ⟨"6/a/v", .inForce⟩, ⟨"6/a/vi", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/b/i", .inForce⟩, ⟨"6/b/ii", .inForce⟩, ⟨"6/b/iii", .inForce⟩, ⟨"6/b/iv", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/c/i", .inForce⟩, ⟨"6/c/ii", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"9/c", .inForce⟩, ⟨"9/d", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/a", .inForce⟩, ⟨"11/b", .inForce⟩, ⟨"11/c", .inForce⟩, ⟨"12", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"1/xii", .inForce⟩, ⟨"1/xiii", .inForce⟩, ⟨"1/xiv", .inForce⟩, ⟨"1/xv", .inForce⟩, ⟨"1/xvi", .inForce⟩, ⟨"1/xvii", .inForce⟩, ⟨"1/xviii", .inForce⟩, ⟨"1/xix", .inForce⟩, ⟨"1/xx", .inForce⟩, ⟨"1/xxi", .inForce⟩, ⟨"1/xxii", .inForce⟩, ⟨"1/xxiii", .inForce⟩, ⟨"1/xxiv", .inForce⟩, ⟨"1/xxv", .inForce⟩, ⟨"1/xxvi", .inForce⟩, ⟨"1/xxvii", .inForce⟩, ⟨"1/xviii", .inForce⟩, ⟨"1/xxix", .inForce⟩, ⟨"1/xxix/a", .inForce⟩, ⟨"1/xxix/b", .inForce⟩, ⟨"1/xxix/c", .inForce⟩, ⟨"1/xxix/xxx", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def instr_285_sections_1 : List Section :=
  [⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/d/iii", .inForce⟩, ⟨"1/d/iv", .inForce⟩, ⟨"1/d/v", .inForce⟩, ⟨"1/d/vi", .inForce⟩, ⟨"1/d/vii", .inForce⟩, ⟨"1/d/viii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:central depository", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:defaulter", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:market charge", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:market collateral", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/a/i", .inForce⟩, ⟨"5/a/ii", .inForce⟩, ⟨"5/a/iii", .inForce⟩, ⟨"5/a/iv", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/b/i", .inForce⟩, ⟨"5/b/ii", .inForce⟩, ⟨"5/b/iii", .inForce⟩, ⟨"5/b/iv", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"9/c", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩]
def instr_285_sections_2 : List Section :=
  [⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/expl", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/e/i", .inForce⟩, ⟨"2/e/ii", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_285_sections_3 : List Section :=
  [⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, []⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, []⟩,
   ⟨"body", "78", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "79", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "81", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "82", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, []⟩,
   ⟨"body", "85", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "86", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "87", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "88", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "89", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "90", .inForce, []⟩,
   ⟨"body", "91", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "92", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩]⟩,
   ⟨"body", "93", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "94", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "95", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/d/i", .inForce⟩, ⟨"2/d/ii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/a/i", .inForce⟩, ⟨"3/a/ii", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩]
def instr_285_sections_4 : List Section :=
  [⟨"body", "96", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/a/v", .inForce⟩, ⟨"1/a/vi", .inForce⟩, ⟨"1/a/vii", .inForce⟩, ⟨"1/a/viii", .inForce⟩, ⟨"1/a/ix", .inForce⟩, ⟨"1/a/x", .inForce⟩, ⟨"1/a/xi", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"1/b/viii", .inForce⟩, ⟨"1/b/ix", .inForce⟩, ⟨"1/b/x", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "97", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩]⟩,
   ⟨"body", "98", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩]⟩,
   ⟨"body", "99", .inForce, []⟩,
   ⟨"body", "100", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "101", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "102", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "103", .inForce, []⟩,
   ⟨"body", "104", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/c/i", .inForce⟩, ⟨"4/c/ii", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "105", .inForce, []⟩,
   ⟨"body", "106", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "107", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "108", .inForce, []⟩,
   ⟨"body", "109", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "110", .inForce, []⟩,
   ⟨"body", "111", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "112", .inForce, []⟩,
   ⟨"body", "113", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "114", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/xiv", .inForce⟩, ⟨"2/xv", .inForce⟩, ⟨"2/xvi", .inForce⟩, ⟨"2/xvii", .inForce⟩, ⟨"2/xviii", .inForce⟩, ⟨"2/xix", .inForce⟩, ⟨"2/xx", .inForce⟩, ⟨"2/xxi", .inForce⟩, ⟨"2/xxii", .inForce⟩, ⟨"2/xxiii", .inForce⟩, ⟨"2/xxiv", .inForce⟩, ⟨"2/xxv", .inForce⟩, ⟨"2/xxvi", .inForce⟩, ⟨"2/xxvii", .inForce⟩, ⟨"2/xxviii", .inForce⟩, ⟨"2/xxix", .inForce⟩, ⟨"2/xxx", .inForce⟩, ⟨"2/xxxi", .inForce⟩, ⟨"2/xxxii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "115", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "116", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "117", .inForce, []⟩,
   ⟨"body", "118", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "119", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "120", .inForce, []⟩,
   ⟨"body", "121", .inForce, []⟩,
   ⟨"body", "122", .inForce, []⟩,
   ⟨"body", "123", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩]⟩,
   ⟨"body", "124", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩]
def instr_285_sections : List Section :=
  instr_285_sections_0 ++ (instr_285_sections_1 ++ (instr_285_sections_2 ++ (instr_285_sections_3 ++ (instr_285_sections_4))))
def instr_285_defs : List String :=
  ["accredited", "bank", "clearing facility", "clearing house", "clearing member", "control", "Court", "customer", "customer assets", "customer money", "default proceedings", "default regulations", "derivative contract", "family", "financial instrument", "futures adviser", "futures broker", "futures contract", "futures exchange", "futures market", "licensed person", "majority shareholder", "margin", "market contract", "money", "prescribed", "quotation and trade reporting system", "record", "regulated activity", "regulated person", "regulations", "representative", "rules", "securities broker", "senior management officers", "securities exchange", "trading in futures contracts", "TRE certificate", "TRE certificate holder", "central depository", "defaulter", "market charge", "market collateral"]
def instr_285_internalRefs : List InternalRef :=
  [⟨"body:2", "50", "", 49, 9, "body"⟩, ⟨"body:2", "24", "", 23, 17, "body"⟩, ⟨"body:2", "5", "", 4, 27, "body"⟩, ⟨"body:2", "46", "", 45, 4, "body"⟩, ⟨"body:2", "2", "32/a", 1, 78, "body"⟩, ⟨"body:3", "5", "", 4, 27, "body"⟩, ⟨"body:4", "4", "2", 3, 10, "body"⟩, ⟨"body:4", "4", "1/a", 3, 1, "body"⟩, ⟨"body:4", "4", "1/b", 3, 3, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "4", 4, 3, "body"⟩, ⟨"body:5", "5", "6/c/ii", 4, 22, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "5", "", 4, 27, "body"⟩, ⟨"body:7", "7", "4", 6, 39, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "3", 7, 2, "body"⟩, ⟨"body:8", "8", "3", 7, 2, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:13", "16", "1/b", 15, 2, "body"⟩, ⟨"body:13", "13", "1/c", 12, 3, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "2", 13, 1, "body"⟩, ⟨"body:14", "14", "3", 13, 7, "body"⟩, ⟨"body:16", "4", "", 3, 14, "body"⟩, ⟨"body:16", "5", "", 4, 27, "body"⟩, ⟨"body:16", "12", "", 11, 11, "body"⟩, ⟨"body:16", "13", "", 12, 19, "body"⟩, ⟨"body:16", "16", "1/d", 15, 4, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:16", "16", "1/d/viii", 15, 12, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:16", "16", "1/b", 15, 2, "body"⟩, ⟨"body:17", "16", "", 15, 22, "body"⟩, ⟨"body:21", "21", "1/b", 20, 3, "body"⟩, ⟨"body:21", "21", "1/c", 20, 5, "body"⟩, ⟨"body:22", "24", "", 23, 17, "body"⟩, ⟨"body:23", "23", "2", 22, 8, "body"⟩, ⟨"body:23", "23", "1/b", 22, 2, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:24", "24", "4", 23, 3, "body"⟩, ⟨"body:25", "26", "", 25, 30, "body"⟩, ⟨"body:25", "27", "", 26, 5, "body"⟩, ⟨"body:25", "25", "1", 24, 0, "body"⟩, ⟨"body:26", "24", "", 23, 17, "body"⟩, ⟨"body:26", "26", "1", 25, 0, "body"⟩, ⟨"body:26", "26", "6", 25, 26, "body"⟩, ⟨"body:27", "27", "1", 26, 0, "body"⟩, ⟨"body:27", "27", "3", 26, 2, "body"⟩, ⟨"body:27", "27", "3", 26, 2, "body"⟩, ⟨"body:30", "30", "1", 29, 0, "body"⟩, ⟨"body:30", "30", "1", 29, 0, "body"⟩, ⟨"body:31", "31", "1", 30, 0, "body"⟩, ⟨"body:32", "13", "", 12, 19, "body"⟩, ⟨"body:32", "32", "1", 31, 0, "body"⟩, ⟨"body:33", "24", "", 23, 17, "body"⟩, ⟨"body:33", "23", "", 22, 12, "body"⟩, ⟨"body:33", "31", "", 30, 9, "body"⟩, ⟨"body:33", "32", "", 31, 11, "body"⟩, ⟨"body:33", "33", "1", 32, 0, "body"⟩, ⟨"body:33", "33", "1", 32, 0, "body"⟩, ⟨"body:33", "33", "1/h", 32, 8, "body"⟩, ⟨"body:33", "33", "1", 32, 0, "body"⟩, ⟨"body:34", "33", "", 32, 18, "body"⟩, ⟨"body:37", "37", "4", 36, 7, "body"⟩, ⟨"body:39", "39", "1", 38, 0, "body"⟩, ⟨"body:39", "39", "2", 38, 4, "body"⟩, ⟨"body:39", "39", "1", 38, 0, "body"⟩, ⟨"body:39", "39", "2", 38, 4, "body"⟩, ⟨"body:39", "39", "1", 38, 0, "body"⟩, ⟨"body:39", "39", "2", 38, 4, "body"⟩, ⟨"body:39", "39", "3", 38, 8, "body"⟩, ⟨"body:39", "39", "4", 38, 9, "body"⟩, ⟨"body:40", "38", "1/b", 37, 2, "body"⟩, ⟨"body:40", "40", "2", 39, 1, "body"⟩, ⟨"body:44", "44", "2", 43, 1, "body"⟩, ⟨"body:44", "44", "1", 43, 0, "body"⟩, ⟨"body:47", "47", "1", 46, 0, "body"⟩, ⟨"body:48", "48", "1", 47, 0, "body"⟩, ⟨"body:50", "55", "", 54, 18, "body"⟩, ⟨"body:51", "95", "", 94, 15, "body"⟩, ⟨"body:52", "51", "", 50, 8, "body"⟩, ⟨"body:52", "95", "", 94, 15, "body"⟩, ⟨"body:52", "51", "1/b", 50, 5, "body"⟩, ⟨"body:52", "52", "2", 51, 1, "body"⟩, ⟨"body:55", "55", "1", 54, 0, "body"⟩, ⟨"body:55", "55", "1", 54, 0, "body"⟩, ⟨"body:55", "55", "1", 54, 0, "body"⟩, ⟨"body:56", "55", "", 54, 18, "body"⟩, ⟨"body:58", "114", "", 113, 37, "body"⟩, ⟨"body:58", "58", "1", 57, 0, "body"⟩, ⟨"body:61", "61", "1", 60, 0, "body"⟩, ⟨"body:62", "114", "", 113, 37, "body"⟩, ⟨"body:62", "62", "1/a", 61, 1, "body"⟩, ⟨"body:62", "62", "2", 61, 4, "body"⟩, ⟨"body:63", "63", "1", 62, 0, "body"⟩, ⟨"body:64", "114", "", 113, 37, "body"⟩, ⟨"body:64", "64", "1", 63, 0, "body"⟩, ⟨"body:65", "65", "1", 64, 0, "body"⟩, ⟨"body:65", "65", "1", 64, 0, "body"⟩, ⟨"body:65", "65", "4", 64, 6, "body"⟩, ⟨"body:66", "70", "", 69, 3, "body"⟩, ⟨"body:66", "66", "1", 65, 0, "body"⟩, ⟨"body:67", "67", "1", 66, 0, "body"⟩, ⟨"body:69", "62", "", 61, 11, "body"⟩, ⟨"body:69", "63", "", 62, 4, "body"⟩, ⟨"body:70", "68", "", 67, 2, "body"⟩, ⟨"body:70", "69", "", 68, 2, "body"⟩, ⟨"body:70", "62", "", 61, 11, "body"⟩, ⟨"body:70", "63", "", 62, 4, "body"⟩, ⟨"body:71", "73", "", 72, 3, "body"⟩, ⟨"body:72", "72", "2/a", 71, 2, "body"⟩, ⟨"body:72", "72", "2/b", 71, 3, "body"⟩, ⟨"body:74", "74", "1", 73, 0, "body"⟩, ⟨"body:76", "76", "1", 75, 0, "body"⟩, ⟨"body:81", "81", "1", 80, 0, "body"⟩, ⟨"body:81", "81", "2", 80, 1, "body"⟩, ⟨"body:82", "82", "1", 81, 0, "body"⟩, ⟨"body:82", "82", "1", 81, 0, "body"⟩, ⟨"body:82", "82", "3", 81, 2, "body"⟩, ⟨"body:83", "83", "1/a", 82, 1, "body"⟩, ⟨"body:83", "83", "1/b", 82, 2, "body"⟩, ⟨"body:83", "83", "1/c", 82, 3, "body"⟩, ⟨"body:83", "83", "2/a", 82, 5, "body"⟩, ⟨"body:83", "83", "2/a", 82, 5, "body"⟩, ⟨"body:83", "83", "2/b", 82, 6, "body"⟩, ⟨"body:83", "83", "2/c", 82, 7, "body"⟩, ⟨"body:83", "83", "2/c", 82, 7, "body"⟩, ⟨"body:83", "83", "2/d", 82, 8, "body"⟩, ⟨"body:84", "82", "", 81, 8, "body"⟩, ⟨"body:84", "83", "", 82, 15, "body"⟩, ⟨"body:85", "85", "1/a", 84, 1, "body"⟩, ⟨"body:85", "85", "1/b", 84, 2, "body"⟩, ⟨"body:85", "85", "1/c", 84, 3, "body"⟩, ⟨"body:86", "87", "", 86, 5, "body"⟩, ⟨"body:86", "88", "", 87, 2, "body"⟩, ⟨"body:86", "89", "", 88, 2, "body"⟩, ⟨"body:91", "91", "2", 90, 1, "body"⟩, ⟨"body:92", "92", "1", 91, 0, "body"⟩, ⟨"body:92", "92", "2/a", 91, 2, "body"⟩, ⟨"body:93", "93", "1", 92, 0, "body"⟩, ⟨"body:94", "98", "", 97, 9, "body"⟩, ⟨"body:94", "98", "", 97, 9, "body"⟩, ⟨"body:94", "98", "", 97, 9, "body"⟩, ⟨"body:94", "98", "", 97, 9, "body"⟩, ⟨"body:94", "95", "", 94, 15, "body"⟩, ⟨"body:94", "94", "1", 93, 0, "body"⟩, ⟨"body:94", "94", "2", 93, 7, "body"⟩, ⟨"body:94", "94", "2", 93, 7, "body"⟩, ⟨"body:94", "94", "1/b", 93, 2, "body"⟩, ⟨"body:95", "95", "2", 94, 1, "body"⟩, ⟨"body:95", "95", "1", 94, 0, "body"⟩, ⟨"body:95", "95", "3/a", 94, 9, "body"⟩, ⟨"body:96", "98", "", 97, 9, "body"⟩, ⟨"body:96", "49", "", 48, 0, "body"⟩, ⟨"body:96", "54", "", 53, 15, "body"⟩, ⟨"body:96", "96", "1/a/ix", 95, 10, "body"⟩, ⟨"body:96", "96", "1/b/iii", 95, 16, "body"⟩, ⟨"body:98", "94", "", 93, 20, "body"⟩, ⟨"body:98", "96", "", 95, 30, "body"⟩, ⟨"body:98", "94", "", 93, 20, "body"⟩, ⟨"body:98", "96", "", 95, 30, "body"⟩, ⟨"body:102", "102", "a", 101, 0, "body"⟩, ⟨"body:102", "102", "b", 101, 1, "body"⟩, ⟨"body:102", "102", "c", 101, 2, "body"⟩, ⟨"body:102", "102", "d", 101, 3, "body"⟩, ⟨"body:104", "72", "", 71, 10, "body"⟩, ⟨"body:104", "76", "", 75, 2, "body"⟩, ⟨"body:104", "77", "", 76, 0, "body"⟩, ⟨"body:104", "78", "", 77, 2, "body"⟩, ⟨"body:104", "79", "", 78, 3, "body"⟩, ⟨"body:104", "80", "", 79, 3, "body"⟩, ⟨"body:104", "3", "", 2, 2, "body"⟩, ⟨"body:104", "22", "", 21, 3, "body"⟩, ⟨"body:104", "104", "1", 103, 0, "body"⟩, ⟨"body:104", "104", "2", 103, 3, "body"⟩, ⟨"body:104", "104", "3", 103, 6, "body"⟩, ⟨"body:104", "104", "4", 103, 10, "body"⟩, ⟨"body:104", "104", "4", 103, 10, "body"⟩, ⟨"body:104", "104", "4", 103, 10, "body"⟩, ⟨"body:106", "106", "1", 105, 0, "body"⟩, ⟨"body:106", "106", "1", 105, 0, "body"⟩, ⟨"body:107", "106", "", 105, 7, "body"⟩, ⟨"body:109", "109", "1", 108, 0, "body"⟩, ⟨"body:111", "111", "1", 110, 0, "body"⟩, ⟨"body:114", "114", "1", 113, 0, "body"⟩, ⟨"body:115", "115", "1", 114, 0, "body"⟩, ⟨"body:116", "116", "1", 115, 0, "body"⟩, ⟨"body:123", "123", "2", 122, 1, "body"⟩, ⟨"body:123", "123", "4", 122, 3, "body"⟩, ⟨"body:123", "123", "5", 122, 4, "body"⟩, ⟨"body:123", "123", "3", 122, 2, "body"⟩, ⟨"body:123", "123", "9", 122, 8, "body"⟩, ⟨"body:123", "123", "10", 122, 9, "body"⟩, ⟨"body:123", "123", "8", 122, 7, "body"⟩, ⟨"body:123", "123", "7", 122, 6, "body"⟩, ⟨"body:123", "123", "8", 122, 7, "body"⟩]
def instr_285_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-X-1961", 775), ("body:2", "ORD-LVII-1962", 726), ("body:2", "ACT-XLII-1997", 389), ("body:2", "ACT-XLII-1997", 389), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:4", "Securities and Exchange Ordinance 1969", 962), ("body:21", "ACT-XIX-1997", 371), ("body:21", "Companies Ordinance, 1984", 962), ("body:41", "Companies Ordinance, 1984", 962), ("body:41", "Companies Ordinance, 1984", 962), ("body:47", "Companies Ordinance, 1984", 962), ("body:67", "Companies Ordinance, 1984", 962), ("body:85", "ACT-V-1908", 165), ("body:85", "ACT-XLV-1860", 399), ("body:85", "ACT-XLV-1860", 399), ("body:92", "Companies Ordinance, 1984", 962), ("body:92", "Companies Ordinance, 1984", 962), ("body:106", "ACT-XLII-1997", 389), ("body:107", "ACT-XLII-1997", 389), ("body:107", "ACT-V-1908", 165), ("body:107", "ACT-V-1908", 165), ("body:108", "ACT-V-1898", 164), ("body:109", "ACT-V-1898", 164), ("body:109", "ACT-V-1898", 164), ("body:109", "ACT-V-1898", 164), ("body:113", "ACT-IX-1872", 102), ("body:113", "ACT-XXVI-1881", 561), ("body:113", "ACT-IV-1882", 76), ("body:113", "Companies Ordinance, 1984", 962), ("body:123", "Securities and Exchange Ordinance, 1969", 962), ("body:123", "Securities and Exchange Ordinance, 1969", 962), ("body:123", "Securities and Exchange Ordinance, 1969", 962), ("body:123", "Securities and Exchange Ordinance, 1969", 962), ("body:123", "Securities and Exchange Ordinance, 1969", 962), ("body:123", "Securities and Exchange Ordinance, 1969", 962), ("body:123", "Securities and Exchange Ordinance, 1969", 962), ("body:124", "Securities and Exchange Ordinance, 1969", 962)]
def instr_285_defRefs : List (String × String × Nat) :=
  []
def instr_285 : Instr :=
  { code := "ACT-XIV-2016",
    title := "Futures Market Act, 2016",
    year := 2016,
    sections := instr_285_sections,
    defs := instr_285_defs,
    internalRefs := instr_285_internalRefs,
    externalRefs := instr_285_externalRefs,
    defRefs := instr_285_defRefs }
theorem instr_285_missing_sec : internalMissingSectionFaults instr_285 = [] := by decide +kernel
theorem instr_285_omitted_sec : internalOmittedSectionFaults instr_285 = [] := by decide +kernel
theorem instr_285_missing_sub : internalMissingSubFaults instr_285 = [] := by decide +kernel
theorem instr_285_omitted_sub : internalOmittedSubFaults instr_285 = [] := by decide +kernel
theorem instr_285_external : externalFaults statuteIndex statuteIndexTree instr_285 = [("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:4", "Securities and Exchange Ordinance 1969"), ("body:21", "Companies Ordinance, 1984"), ("body:41", "Companies Ordinance, 1984"), ("body:41", "Companies Ordinance, 1984"), ("body:47", "Companies Ordinance, 1984"), ("body:67", "Companies Ordinance, 1984"), ("body:92", "Companies Ordinance, 1984"), ("body:92", "Companies Ordinance, 1984"), ("body:113", "Companies Ordinance, 1984"), ("body:123", "Securities and Exchange Ordinance, 1969"), ("body:123", "Securities and Exchange Ordinance, 1969"), ("body:123", "Securities and Exchange Ordinance, 1969"), ("body:123", "Securities and Exchange Ordinance, 1969"), ("body:123", "Securities and Exchange Ordinance, 1969"), ("body:123", "Securities and Exchange Ordinance, 1969"), ("body:123", "Securities and Exchange Ordinance, 1969"), ("body:124", "Securities and Exchange Ordinance, 1969")] := by decide +kernel
theorem instr_285_defrefs : defRefFaults instr_285 = [] := by decide +kernel
theorem instr_285_dup_secs : duplicateSectionKeys instr_285 = [] := by decide +kernel
def instr_285_dup_subs_expected_0 : List (String × String) := [("body:7", "1/xviii")]
theorem instr_285_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_285_sections_0, [], [], [], []⟩ = instr_285_dup_subs_expected_0 := by decide +kernel
def instr_285_dup_subs_expected_1 : List (String × String) := []
theorem instr_285_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_285_sections_1, [], [], [], []⟩ = instr_285_dup_subs_expected_1 := by decide +kernel
def instr_285_dup_subs_expected_2 : List (String × String) := []
theorem instr_285_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_285_sections_2, [], [], [], []⟩ = instr_285_dup_subs_expected_2 := by decide +kernel
def instr_285_dup_subs_expected_3 : List (String × String) := []
theorem instr_285_dup_subs_3 : duplicateSubPaths ⟨"", "", 0, instr_285_sections_3, [], [], [], []⟩ = instr_285_dup_subs_expected_3 := by decide +kernel
def instr_285_dup_subs_expected_4 : List (String × String) := []
theorem instr_285_dup_subs_4 : duplicateSubPaths ⟨"", "", 0, instr_285_sections_4, [], [], [], []⟩ = instr_285_dup_subs_expected_4 := by decide +kernel
theorem instr_285_dup_subs : duplicateSubPaths instr_285 = instr_285_dup_subs_expected_0 ++ (instr_285_dup_subs_expected_1 ++ (instr_285_dup_subs_expected_2 ++ (instr_285_dup_subs_expected_3 ++ (instr_285_dup_subs_expected_4)))) := ((splitDupSub instr_285_sections_0 (instr_285_sections_1 ++ (instr_285_sections_2 ++ (instr_285_sections_3 ++ (instr_285_sections_4))))).trans (appEq instr_285_dup_subs_0 ((splitDupSub instr_285_sections_1 (instr_285_sections_2 ++ (instr_285_sections_3 ++ (instr_285_sections_4)))).trans (appEq instr_285_dup_subs_1 ((splitDupSub instr_285_sections_2 (instr_285_sections_3 ++ (instr_285_sections_4))).trans (appEq instr_285_dup_subs_2 ((splitDupSub instr_285_sections_3 (instr_285_sections_4)).trans (appEq instr_285_dup_subs_3 instr_285_dup_subs_4))))))))
theorem instr_285_body_gaps : bodySectionGaps instr_285 = [] := by decide +kernel

-- ACT-XI-2016: Gas (Theft Control and Recovery) Act. 2016
def instr_286_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:auxiliary pipeline", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:consumer", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:distribution pipeline", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:domestic consumer", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:gas", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:gas pipeline", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:gas sales agreement", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:Gas Utility Company", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:Gas Utility Court", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:informer", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:main pipeline", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:meter", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:successor-in-interest", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:sums due", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:Sui Northern Gas Pipelines Limited", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:Sui Southern Gas Company Limited", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:tamper", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:unauthorized use of gas", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩]
def instr_286_defs : List String :=
  ["auxiliary pipeline", "consumer", "distribution pipeline", "domestic consumer", "gas", "gas pipeline", "gas sales agreement", "Gas Utility Company", "Gas Utility Court", "informer", "main pipeline", "meter", "person", "successor-in-interest", "sums due", "Sui Northern Gas Pipelines Limited", "Sui Southern Gas Company Limited", "tamper", "unauthorized use of gas"]
def instr_286_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 4, "body"⟩, ⟨"body:5", "5", "6/a", 4, 8, "body"⟩, ⟨"body:5", "5", "7", 4, 10, "body"⟩, ⟨"body:7", "7", "3", 6, 2, "body"⟩, ⟨"body:7", "7", "4", 6, 3, "body"⟩, ⟨"body:7", "7", "5", 6, 8, "body"⟩, ⟨"body:7", "7", "8", 6, 11, "body"⟩, ⟨"body:8", "7", "1", 6, 0, "body"⟩, ⟨"body:8", "7", "", 6, 16, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:10", "13", "", 12, 8, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:20", "14", "", 13, 4, "body"⟩, ⟨"body:20", "19", "", 18, 0, "body"⟩, ⟨"body:21", "14", "", 13, 4, "body"⟩, ⟨"body:21", "19", "", 18, 0, "body"⟩, ⟨"body:22", "14", "", 13, 4, "body"⟩, ⟨"body:22", "19", "", 18, 0, "body"⟩, ⟨"body:25", "12", "", 11, 4, "body"⟩, ⟨"body:25", "25", "3", 24, 3, "body"⟩, ⟨"body:25", "25", "1", 24, 0, "body"⟩, ⟨"body:29", "29", "1", 28, 0, "body"⟩]
def instr_286_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "ORD-XVII-2002", 844), ("body:5", "ACT-V-1908", 165), ("body:5", "ACT-V-1898", 164), ("body:5", "ACT-V-1908", 165), ("body:5", "ACT-V-1898", 164), ("body:5", "ACT-XLV-1860", 399), ("body:5", "ACT-XLV-1860", 399), ("body:5", "ACT-V-1898", 164), ("body:6", "ACT-V-1908", 165), ("body:6", "ACT-V-1898", 164), ("body:6", "ACT-V-1908", 165), ("body:10", "ACT-V-1908", 165), ("body:10", "ACT-V-1908", 165), ("body:13", "ACT-V-1908", 165), ("body:24", "ACT-V-1898", 164), ("body:27", "ACT-V-1898", 164)]
def instr_286_defRefs : List (String × String × Nat) :=
  []
def instr_286 : Instr :=
  { code := "ACT-XI-2016",
    title := "Gas (Theft Control and Recovery) Act. 2016",
    year := 2016,
    sections := instr_286_sections,
    defs := instr_286_defs,
    internalRefs := instr_286_internalRefs,
    externalRefs := instr_286_externalRefs,
    defRefs := instr_286_defRefs }
theorem instr_286_missing_sec : internalMissingSectionFaults instr_286 = [] := by decide +kernel
theorem instr_286_omitted_sec : internalOmittedSectionFaults instr_286 = [] := by decide +kernel
theorem instr_286_missing_sub : internalMissingSubFaults instr_286 = [] := by decide +kernel
theorem instr_286_omitted_sub : internalOmittedSubFaults instr_286 = [] := by decide +kernel
theorem instr_286_external : externalFaults statuteIndex statuteIndexTree instr_286 = [("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_286_defrefs : defRefFaults instr_286 = [] := by decide +kernel
theorem instr_286_dup_secs : duplicateSectionKeys instr_286 = [] := by decide +kernel
theorem instr_286_dup_subs : duplicateSubPaths instr_286 = [] := by decide +kernel
theorem instr_286_body_gaps : bodySectionGaps instr_286 = [] := by decide +kernel

-- ACT-IV-2015: Gas Infrastructure Development Cess Act, 2015
def instr_287_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:cess", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:company", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:natural gas", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:sale price", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Schedule", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch2", "1", .inForce, []⟩,
   ⟨"sch2", "2", .inForce, []⟩,
   ⟨"sch2", "3", .inForce, []⟩,
   ⟨"sch2", "4", .inForce, []⟩,
   ⟨"sch2", "5", .inForce, []⟩,
   ⟨"sch2", "6", .inForce, []⟩,
   ⟨"sch2", "7", .inForce, []⟩,
   ⟨"sch2", "8", .inForce, []⟩,
   ⟨"sch2", "9", .inForce, []⟩]
def instr_287_defs : List String :=
  ["cess", "company", "natural gas", "prescribed", "rules", "sale price", "Schedule"]
def instr_287_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 5, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩]
def instr_287_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XVII-2002", 844), ("body:3", "Gas Infrastructure Development Cess (Amendment) Act, 2018", 962), ("body:5", "ORD-XLIX-2001", 824), ("body:8", "Gas Infrastructure Development Cess Act, 2011", 962), ("body:8", "Gas Infrastructure Development Cess Ordinance, 2014", 962), ("body:8", "Gas Infrastructure Development Cess Act, 2011", 962), ("body:8", "Gas Infrastructure Development Cess Ordinance, 2014", 962), ("body:8", "Gas Infrastructure Development Cess Act, 2011", 962), ("body:8", "Gas Infrastructure Development Cess Ordinance, 2014", 962), ("body:8", "Gas Infrastructure Development Cess (Amendment) Act, 2018", 962), ("body:10", "Gas Infrastructure Development Cess Act, 2011", 962)]
def instr_287_defRefs : List (String × String × Nat) :=
  []
def instr_287 : Instr :=
  { code := "ACT-IV-2015",
    title := "Gas Infrastructure Development Cess Act, 2015",
    year := 2015,
    sections := instr_287_sections,
    defs := instr_287_defs,
    internalRefs := instr_287_internalRefs,
    externalRefs := instr_287_externalRefs,
    defRefs := instr_287_defRefs }
theorem instr_287_missing_sec : internalMissingSectionFaults instr_287 = [] := by decide +kernel
theorem instr_287_omitted_sec : internalOmittedSectionFaults instr_287 = [] := by decide +kernel
theorem instr_287_missing_sub : internalMissingSubFaults instr_287 = [] := by decide +kernel
theorem instr_287_omitted_sub : internalOmittedSubFaults instr_287 = [] := by decide +kernel
theorem instr_287_external : externalFaults statuteIndex statuteIndexTree instr_287 = [("body:3", "Gas Infrastructure Development Cess (Amendment) Act, 2018"), ("body:8", "Gas Infrastructure Development Cess Act, 2011"), ("body:8", "Gas Infrastructure Development Cess Ordinance, 2014"), ("body:8", "Gas Infrastructure Development Cess Act, 2011"), ("body:8", "Gas Infrastructure Development Cess Ordinance, 2014"), ("body:8", "Gas Infrastructure Development Cess Act, 2011"), ("body:8", "Gas Infrastructure Development Cess Ordinance, 2014"), ("body:8", "Gas Infrastructure Development Cess (Amendment) Act, 2018"), ("body:10", "Gas Infrastructure Development Cess Act, 2011")] := by decide +kernel
theorem instr_287_defrefs : defRefFaults instr_287 = [] := by decide +kernel
theorem instr_287_dup_secs : duplicateSectionKeys instr_287 = [] := by decide +kernel
theorem instr_287_dup_subs : duplicateSubPaths instr_287 = [] := by decide +kernel
theorem instr_287_body_gaps : bodySectionGaps instr_287 = [] := by decide +kernel

-- ACT-X-1897: General Clauses Act, 1897
def instr_288_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:affidavit", .inForce⟩, ⟨"3C", .inForce⟩, ⟨"def:Baluchistan", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:barrister", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:British India", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:British possession", .inForce⟩, ⟨"8AA", .inForce⟩, ⟨"def:Central Act", .inForce⟩, ⟨"8AB", .inForce⟩, ⟨"8AB/a", .inForce⟩, ⟨"8AB/b", .inForce⟩, ⟨"8AB/c", .inForce⟩, ⟨"8AB/c/i", .inForce⟩, ⟨"8AB/c/ii", .inForce⟩, ⟨"8AB/d", .inForce⟩, ⟨"8AB/e", .inForce⟩, ⟨"8AC", .inForce⟩, ⟨"def:Central Legislature", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:Chapter", .inForce⟩, ⟨"9A", .inForce⟩, ⟨"def:Chief Revenue Authority", .inForce⟩, ⟨"10", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13A", .inForce⟩, ⟨"def:Constitution", .inForce⟩, ⟨"14", .inForce⟩, ⟨"def:Consular officer", .inForce⟩, ⟨"15", .inForce⟩, ⟨"def:District Judge", .inForce⟩, ⟨"16", .inForce⟩, ⟨"def:document", .inForce⟩, ⟨"17", .inForce⟩, ⟨"def:enactment", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"def:financial year", .inForce⟩, ⟨"19/a", .inForce⟩, ⟨"19/b", .inForce⟩, ⟨"19/c", .inForce⟩, ⟨"20", .inForce⟩, ⟨"21", .inForce⟩, ⟨"def:the Government", .inForce⟩, ⟨"25", .inForce⟩, ⟨"def:immoveable property", .inForce⟩, ⟨"26", .inForce⟩, ⟨"def:imprisonment", .inForce⟩, ⟨"27", .inForce⟩, ⟨"def:India", .inForce⟩, ⟨"27/a", .inForce⟩, ⟨"27/b", .inForce⟩, ⟨"28", .inForce⟩, ⟨"def:local authority", .inForce⟩, ⟨"31", .inForce⟩, ⟨"def:Magistrate", .inForce⟩, ⟨"32", .inForce⟩, ⟨"33", .inForce⟩, ⟨"def:month", .inForce⟩, ⟨"34", .inForce⟩, ⟨"def:moveable property", .inForce⟩, ⟨"def:North-West Frontier", .inForce⟩, ⟨"34A", .inForce⟩, ⟨"def:North-West Frontier Province Act", .inForce⟩, ⟨"36", .inForce⟩, ⟨"def:oath", .inForce⟩, ⟨"37", .inForce⟩, ⟨"def:offence", .inForce⟩, ⟨"37A", .inForce⟩, ⟨"def:Gazette", .inForce⟩, ⟨"37B", .inForce⟩, ⟨"def:Pakistan law", .inForce⟩, ⟨"38", .inForce⟩, ⟨"def:Part", .inForce⟩, ⟨"39", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"40", .inForce⟩, ⟨"40/a", .inForce⟩, ⟨"40/b", .inForce⟩, ⟨"43AI", .inForce⟩, ⟨"def:Provincial Act", .inForce⟩, ⟨"43AI/a", .inForce⟩, ⟨"43AI/aa", .inForce⟩, ⟨"43AI/aaa", .inForce⟩, ⟨"43AI/aaaa", .inForce⟩, ⟨"43AI/b", .inForce⟩, ⟨"43AI/c", .inForce⟩, ⟨"44", .inForce⟩, ⟨"def:public nuisance", .inForce⟩, ⟨"45", .inForce⟩, ⟨"46", .inForce⟩, ⟨"def:Regulation", .inForce⟩, ⟨"47", .inForce⟩, ⟨"def:rule", .inForce⟩, ⟨"48", .inForce⟩, ⟨"def:schedule", .inForce⟩, ⟨"49", .inForce⟩, ⟨"def:Scheduled District", .inForce⟩, ⟨"50", .inForce⟩, ⟨"def:section", .inForce⟩, ⟨"51", .inForce⟩, ⟨"def:ship", .inForce⟩, ⟨"52", .inForce⟩, ⟨"53", .inForce⟩, ⟨"54", .inForce⟩, ⟨"def:sub-section", .inForce⟩, ⟨"55", .inForce⟩, ⟨"55A", .inForce⟩, ⟨"55A/i", .inForce⟩, ⟨"55A/i/a", .inForce⟩, ⟨"55A/i/b", .inForce⟩, ⟨"55A/ii", .inForce⟩, ⟨"55A/ii/a", .inForce⟩, ⟨"55A/ii/b", .inForce⟩, ⟨"55A/iii", .inForce⟩, ⟨"55A/iii/a", .inForce⟩, ⟨"55A/iii/b", .inForce⟩, ⟨"55A/iv", .inForce⟩, ⟨"55A/iv/a", .inForce⟩, ⟨"55A/iv/b", .inForce⟩, ⟨"55A/iv/v", .inForce⟩, ⟨"55A/iv/a", .inForce⟩, ⟨"55A/iv/b", .inForce⟩, ⟨"56", .inForce⟩, ⟨"def:vessel", .inForce⟩, ⟨"57", .inForce⟩, ⟨"def:will", .inForce⟩, ⟨"58", .inForce⟩, ⟨"59", .inForce⟩, ⟨"def:year", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4A", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5A", .omitted, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "6A", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13A", .omitted, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "20A", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "24A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"50", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩]
def instr_288_defs : List String :=
  ["affidavit", "Baluchistan", "barrister", "British India", "British possession", "Central Act", "Central Legislature", "Chapter", "Chief Revenue Authority", "Constitution", "Consular officer", "District Judge", "document", "enactment", "financial year", "the Government", "immoveable property", "imprisonment", "India", "local authority", "Magistrate", "month", "moveable property", "North-West Frontier", "North-West Frontier Province Act", "oath", "offence", "Gazette", "Pakistan law", "Part", "person", "Provincial Act", "public nuisance", "Regulation", "rule", "schedule", "Scheduled District", "section", "ship", "sub-section", "vessel", "will", "year"]
def instr_288_internalRefs : List InternalRef :=
  [⟨"body:3", "5", "", 5, 3, "body"⟩, ⟨"body:30", "5", "", 5, 3, "body"⟩, ⟨"body:30", "3", "9", 2, 24, "body"⟩, ⟨"body:30", "3", "12", 2, 29, "body"⟩, ⟨"body:30", "3", "38", 2, 77, "body"⟩, ⟨"body:30", "3", "48", 2, 99, "body"⟩, ⟨"body:30", "3", "50", 2, 103, "body"⟩, ⟨"body:30", "25", "", 30, 0, "body"⟩]
def instr_288_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XLV-1860", 399), ("body:3", "Province of West Pakistan (Dissolution) Order, 1970", 962), ("body:3", "Part III of the Government of India Act, 1935", 962), ("body:3", "Part III of the Government of India Act, 1935", 962), ("body:3", "Part III of the Government of India Act, 1935", 962), ("body:3", "Government of India Act, 1833", 962), ("body:3", "Government of India Act, 1853", 962), ("body:3", "Indian Councils Act, 1861", 962), ("body:3", "Government of India Act, 1915", 962), ("body:3", "Government of India Act, 1935", 962), ("body:3", "Government of India Act, 1935", 962), ("body:3", "the Constitution", 962), ("body:3", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:3", "ACT-XLV-1860", 399), ("body:3", "ACT-V-1898", 164), ("body:3", "Province of West-Pakistan (Dissolution) Order, 1970", 962), ("body:3", "Government of India Act, 1915", 962), ("body:3", "Government of India Act, 1935", 962), ("body:3", "the Constitution", 962), ("body:3", "Part III of the Government of India Act, 1935", 962), ("body:3", "ACT-XLV-1860", 399), ("body:3", "Government of India Act, 1870", 962), ("body:3", "Government of India Act, 1915", 962), ("body:3", "Government of India Act, 1935", 962), ("body:3", "Government of India Act, 1935", 962), ("body:3", "the Constitution", 962), ("body:3", "Scheduled Districts Act, 1874", 962), ("body:3", "Establishment of West Pakistan Act, 1955", 962), ("body:10", "ACT-IX-1908", 106), ("body:25", "ACT-XLV-1860", 399), ("body:25", "ACT-XLV-1860", 399), ("body:25", "ACT-V-1898", 164), ("body:30", "Indian Councils Act, 1861", 962), ("body:30", "Government of India Act, 1915", 962), ("body:30", "Government of India Act, 1935", 962), ("body:31", "Amending Act, 1903", 962)]
def instr_288_defRefs : List (String × String × Nat) :=
  []
def instr_288 : Instr :=
  { code := "ACT-X-1897",
    title := "General Clauses Act, 1897",
    year := 1897,
    sections := instr_288_sections,
    defs := instr_288_defs,
    internalRefs := instr_288_internalRefs,
    externalRefs := instr_288_externalRefs,
    defRefs := instr_288_defRefs }
theorem instr_288_missing_sec : internalMissingSectionFaults instr_288 = [] := by decide +kernel
theorem instr_288_omitted_sec : internalOmittedSectionFaults instr_288 = [] := by decide +kernel
theorem instr_288_missing_sub : internalMissingSubFaults instr_288 = [] := by decide +kernel
theorem instr_288_omitted_sub : internalOmittedSubFaults instr_288 = [] := by decide +kernel
theorem instr_288_external : externalFaults statuteIndex statuteIndexTree instr_288 = [("body:3", "Province of West Pakistan (Dissolution) Order, 1970"), ("body:3", "Part III of the Government of India Act, 1935"), ("body:3", "Part III of the Government of India Act, 1935"), ("body:3", "Part III of the Government of India Act, 1935"), ("body:3", "Government of India Act, 1833"), ("body:3", "Government of India Act, 1853"), ("body:3", "Indian Councils Act, 1861"), ("body:3", "Government of India Act, 1915"), ("body:3", "Government of India Act, 1935"), ("body:3", "Government of India Act, 1935"), ("body:3", "the Constitution"), ("body:3", "the Constitution of the Islamic Republic of Pakistan"), ("body:3", "Province of West-Pakistan (Dissolution) Order, 1970"), ("body:3", "Government of India Act, 1915"), ("body:3", "Government of India Act, 1935"), ("body:3", "the Constitution"), ("body:3", "Part III of the Government of India Act, 1935"), ("body:3", "Government of India Act, 1870"), ("body:3", "Government of India Act, 1915"), ("body:3", "Government of India Act, 1935"), ("body:3", "Government of India Act, 1935"), ("body:3", "the Constitution"), ("body:3", "Scheduled Districts Act, 1874"), ("body:3", "Establishment of West Pakistan Act, 1955"), ("body:30", "Indian Councils Act, 1861"), ("body:30", "Government of India Act, 1915"), ("body:30", "Government of India Act, 1935"), ("body:31", "Amending Act, 1903")] := by decide +kernel
theorem instr_288_defrefs : defRefFaults instr_288 = [] := by decide +kernel
theorem instr_288_dup_secs : duplicateSectionKeys instr_288 = [] := by decide +kernel
theorem instr_288_dup_subs : duplicateSubPaths instr_288 = [("body:3", "55A/iv/a"), ("body:3", "55A/iv/b")] := by decide +kernel
theorem instr_288_body_gaps : bodySectionGaps instr_288 = [] := by decide +kernel

-- ACT-XIV-2011: General Statistics (Recorganization) Act, 2011
def instr_289_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:appropriate Government", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Bureau", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:census", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:census officer", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Chief Statistician", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:company", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:competent authority", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:functional member", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Governing Council", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:house", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:local council", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Provincial Census Commissioner", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:statistical agent", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Statistical Authority", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:Statistics Fund", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Users Council", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/a/i", .inForce⟩, ⟨"3/a/ii", .inForce⟩, ⟨"3/a/iii", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩]
def instr_289_sections_1 : List Section :=
  [⟨"body", "37", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, []⟩,
   ⟨"body", "63", .inForce, []⟩]
def instr_289_sections : List Section :=
  instr_289_sections_0 ++ (instr_289_sections_1)
def instr_289_defs : List String :=
  ["appropriate Government", "Bureau", "census", "census officer", "Chairman", "Chief Statistician", "company", "competent authority", "functional member", "Governing Council", "house", "Institute", "local council", "member", "prescribed", "Provincial Census Commissioner", "regulations", "rules", "statistical agent", "Statistical Authority", "Statistics Fund", "Users Council"]
def instr_289_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 6, "body"⟩, ⟨"body:2", "31", "", 30, 0, "body"⟩, ⟨"body:2", "37", "", 36, 15, "body"⟩, ⟨"body:2", "39", "", 38, 0, "body"⟩, ⟨"body:2", "32", "", 31, 7, "body"⟩, ⟨"body:2", "6", "", 5, 9, "body"⟩, ⟨"body:2", "14", "", 13, 3, "body"⟩, ⟨"body:2", "21", "", 20, 2, "body"⟩, ⟨"body:2", "18", "", 17, 5, "body"⟩, ⟨"body:2", "6", "", 5, 9, "body"⟩, ⟨"body:2", "22", "", 21, 2, "body"⟩, ⟨"body:2", "19", "", 18, 0, "body"⟩, ⟨"body:2", "40", "", 39, 8, "body"⟩, ⟨"body:2", "12", "", 11, 3, "body"⟩, ⟨"body:8", "5", "", 4, 0, "body"⟩, ⟨"body:8", "4", "", 3, 18, "body"⟩, ⟨"body:8", "62", "", 61, 0, "body"⟩, ⟨"body:8", "11", "", 10, 2, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:17", "56", "", 55, 0, "body"⟩, ⟨"body:18", "56", "", 55, 0, "body"⟩, ⟨"body:23", "23", "1", 22, 0, "body"⟩, ⟨"body:25", "24", "", 23, 2, "body"⟩, ⟨"body:26", "28", "", 27, 8, "body"⟩, ⟨"body:28", "28", "1", 27, 0, "body"⟩, ⟨"body:30", "28", "", 27, 8, "body"⟩, ⟨"body:32", "32", "1/a", 31, 2, "body"⟩, ⟨"body:33", "33", "1", 32, 0, "body"⟩, ⟨"body:34", "32", "1", 31, 0, "body"⟩, ⟨"body:34", "28", "", 27, 8, "body"⟩, ⟨"body:40", "42", "", 41, 0, "body"⟩, ⟨"body:46", "25", "", 24, 6, "body"⟩, ⟨"body:47", "46", "", 45, 7, "body"⟩, ⟨"body:49", "33", "1", 32, 0, "body"⟩, ⟨"body:50", "61", "", 60, 2, "body"⟩, ⟨"body:53", "53", "1", 52, 0, "body"⟩, ⟨"body:55", "60", "5", 59, 4, "body"⟩, ⟨"body:55", "60", "1", 59, 0, "body"⟩, ⟨"body:55", "60", "4", 59, 3, "body"⟩, ⟨"body:60", "55", "", 54, 0, "body"⟩, ⟨"body:60", "60", "1", 59, 0, "body"⟩, ⟨"body:60", "60", "4", 59, 3, "body"⟩]
def instr_289_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Ordinance 1984", 962), ("body:2", "ACT-II-1924", 30), ("body:49", "ACT-XLV-1860", 399), ("body:52", "ACT-V-1898", 164), ("body:52", "ACT-V-1898", 164), ("body:54", "ACT-XLV-1860", 399), ("body:55", "ACT-LXXI-1973", 151), ("body:55", "ACT-LXXI-1973", 151), ("body:60", "ACT-LXXI-1973", 151), ("body:63", "General Statistics Act, 1975", 962), ("body:63", "Agricultural Census Act, 1958", 962), ("body:63", "Census Ordinance, 1959", 962)]
def instr_289_defRefs : List (String × String × Nat) :=
  []
def instr_289 : Instr :=
  { code := "ACT-XIV-2011",
    title := "General Statistics (Recorganization) Act, 2011",
    year := 2011,
    sections := instr_289_sections,
    defs := instr_289_defs,
    internalRefs := instr_289_internalRefs,
    externalRefs := instr_289_externalRefs,
    defRefs := instr_289_defRefs }
theorem instr_289_missing_sec : internalMissingSectionFaults instr_289 = [] := by decide +kernel
theorem instr_289_omitted_sec : internalOmittedSectionFaults instr_289 = [] := by decide +kernel
theorem instr_289_missing_sub : internalMissingSubFaults instr_289 = [] := by decide +kernel
theorem instr_289_omitted_sub : internalOmittedSubFaults instr_289 = [] := by decide +kernel
theorem instr_289_external : externalFaults statuteIndex statuteIndexTree instr_289 = [("body:2", "Companies Ordinance 1984"), ("body:63", "General Statistics Act, 1975"), ("body:63", "Agricultural Census Act, 1958"), ("body:63", "Census Ordinance, 1959")] := by decide +kernel
theorem instr_289_defrefs : defRefFaults instr_289 = [] := by decide +kernel
theorem instr_289_dup_secs : duplicateSectionKeys instr_289 = [] := by decide +kernel
def instr_289_dup_subs_expected_0 : List (String × String) := []
theorem instr_289_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_289_sections_0, [], [], [], []⟩ = instr_289_dup_subs_expected_0 := by decide +kernel
def instr_289_dup_subs_expected_1 : List (String × String) := []
theorem instr_289_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_289_sections_1, [], [], [], []⟩ = instr_289_dup_subs_expected_1 := by decide +kernel
theorem instr_289_dup_subs : duplicateSubPaths instr_289 = instr_289_dup_subs_expected_0 ++ (instr_289_dup_subs_expected_1) := ((splitDupSub instr_289_sections_0 (instr_289_sections_1)).trans (appEq instr_289_dup_subs_0 instr_289_dup_subs_1))
theorem instr_289_body_gaps : bodySectionGaps instr_289 = [] := by decide +kernel

-- ACT-XIV-1936: Geneva Convention Implementing Act, 1936
def instr_290_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .omitted, []⟩]
def instr_290_defs : List String :=
  []
def instr_290_internalRefs : List InternalRef :=
  [⟨"body:4", "2", "", 1, 4, "body"⟩, ⟨"body:4", "3", "", 2, 0, "body"⟩]
def instr_290_externalRefs : List (String × String × Nat) :=
  []
def instr_290_defRefs : List (String × String × Nat) :=
  []
def instr_290 : Instr :=
  { code := "ACT-XIV-1936",
    title := "Geneva Convention Implementing Act, 1936",
    year := 1936,
    sections := instr_290_sections,
    defs := instr_290_defs,
    internalRefs := instr_290_internalRefs,
    externalRefs := instr_290_externalRefs,
    defRefs := instr_290_defRefs }
theorem instr_290_missing_sec : internalMissingSectionFaults instr_290 = [] := by decide +kernel
theorem instr_290_omitted_sec : internalOmittedSectionFaults instr_290 = [] := by decide +kernel
theorem instr_290_missing_sub : internalMissingSubFaults instr_290 = [] := by decide +kernel
theorem instr_290_omitted_sub : internalOmittedSubFaults instr_290 = [] := by decide +kernel
theorem instr_290_external : externalFaults statuteIndex statuteIndexTree instr_290 = [] := by decide +kernel
theorem instr_290_defrefs : defRefFaults instr_290 = [] := by decide +kernel
theorem instr_290_dup_secs : duplicateSectionKeys instr_290 = [] := by decide +kernel
theorem instr_290_dup_subs : duplicateSubPaths instr_290 = [] := by decide +kernel
theorem instr_290_body_gaps : bodySectionGaps instr_290 = [] := by decide +kernel

-- ACT-XVIII-2020: Geographical Indications (Registration and Protection) Act, 2020
def instr_291_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:Applicant", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"def:authorized user", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"def:book of specifications", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"def:certification body", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:deceptively similar", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"def:Director General", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"def:geographical origin", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"def:foreign geographical indication", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"def:generic name or indication", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"def:goods", .inForce⟩, ⟨"1/xii", .inForce⟩, ⟨"def:indication", .inForce⟩, ⟨"1/xiii", .inForce⟩, ⟨"def:IPO-Pakistan", .inForce⟩, ⟨"1/xiv", .inForce⟩, ⟨"1/xv", .inForce⟩, ⟨"def:name", .inForce⟩, ⟨"1/xvi", .inForce⟩, ⟨"def:operator", .inForce⟩, ⟨"1/xvii", .inForce⟩, ⟨"def:organization", .inForce⟩, ⟨"1/xviii", .inForce⟩, ⟨"def:Pakistan geographical indication", .inForce⟩, ⟨"1/xix", .inForce⟩, ⟨"def:Paris Convention", .inForce⟩, ⟨"1/xx", .inForce⟩, ⟨"def:package", .inForce⟩, ⟨"1/xxi", .inForce⟩, ⟨"def:Policy Board", .inForce⟩, ⟨"1/xxii", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/xxiii", .inForce⟩, ⟨"1/xxiii/a", .inForce⟩, ⟨"1/xxiii/b", .inForce⟩, ⟨"1/xxiii/c", .inForce⟩, ⟨"1/xxix", .inForce⟩, ⟨"def:qualifying country", .inForce⟩, ⟨"1/xxix/a", .inForce⟩, ⟨"1/xxix/b", .inForce⟩, ⟨"1/xxix/c", .inForce⟩, ⟨"1/xxix/d", .inForce⟩, ⟨"1/xxv", .inForce⟩, ⟨"def:register", .inForce⟩, ⟨"1/xxvi", .inForce⟩, ⟨"1/xxvii", .inForce⟩, ⟨"def:registered geographical indication", .inForce⟩, ⟨"1/xxviii", .inForce⟩, ⟨"def:registrant", .inForce⟩, ⟨"1/xxix", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"1/xxx", .inForce⟩, ⟨"def:Registry", .inForce⟩, ⟨"1/xxxi", .inForce⟩, ⟨"def:IP Tribunal", .inForce⟩, ⟨"1/xxxii", .inForce⟩, ⟨"def:use of a geographical indication", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_291_sections_1 : List Section :=
  [⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"l", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_291_sections : List Section :=
  instr_291_sections_0 ++ (instr_291_sections_1)
def instr_291_defs : List String :=
  ["Applicant", "authorized user", "book of specifications", "certification body", "deceptively similar", "Director General", "geographical origin", "foreign geographical indication", "generic name or indication", "goods", "indication", "IPO-Pakistan", "name", "operator", "organization", "Pakistan geographical indication", "Paris Convention", "package", "Policy Board", "prescribed", "qualifying country", "register", "registered geographical indication", "registrant", "Registrar", "Registry", "IP Tribunal", "use of a geographical indication"]
def instr_291_internalRefs : List InternalRef :=
  [⟨"body:2", "6", "", 5, 6, "body"⟩, ⟨"body:2", "4", "", 3, 1, "body"⟩, ⟨"body:2", "3", "", 2, 4, "body"⟩, ⟨"body:8", "2", "1/vii", 1, 13, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:23", "23", "1", 22, 0, "body"⟩, ⟨"body:36", "36", "1", 35, 0, "body"⟩, ⟨"body:37", "37", "2", 36, 4, "body"⟩, ⟨"body:37", "37", "1", 36, 0, "body"⟩, ⟨"body:40", "40", "1", 39, 0, "body"⟩, ⟨"body:42", "42", "1", 41, 0, "body"⟩, ⟨"body:42", "42", "3/i", 41, 7, "body"⟩, ⟨"body:42", "42", "1/i", 41, 1, "body"⟩, ⟨"body:42", "42", "1/iii", 41, 3, "body"⟩, ⟨"body:42", "42", "2", 41, 5, "body"⟩, ⟨"body:45", "45", "1/i", 44, 1, "body"⟩, ⟨"body:45", "45", "1/ii", 44, 2, "body"⟩, ⟨"body:47", "5", "", 4, 4, "body"⟩, ⟨"body:53", "8", "", 7, 7, "body"⟩]
def instr_291_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXII-2012", 514), ("body:2", "ACT-XXII-2012", 514), ("body:2", "Property Organization Act, 2012", 962), ("body:2", "ACT-XXII-2012", 514), ("body:2", "ORD-XIX-2001", 810), ("body:3", "ORD-XIX-2001", 810), ("body:4", "ORD-XIX-2001", 810), ("body:50", "ACT-V-1908", 165), ("body:51", "ORD-XIX-2001", 810), ("body:51", "ORD-XIX-2001", 810), ("body:51", "ORD-XIX-2001", 810), ("body:51", "ORD-XIX-2001", 810), ("body:51", "ORD-XIX-2001", 810), ("body:51", "ORD-XIX-2001", 810), ("body:51", "ORD-XIX-2001", 810), ("body:58", "ORD-XIX-2001", 810)]
def instr_291_defRefs : List (String × String × Nat) :=
  []
def instr_291 : Instr :=
  { code := "ACT-XVIII-2020",
    title := "Geographical Indications (Registration and Protection) Act, 2020",
    year := 2020,
    sections := instr_291_sections,
    defs := instr_291_defs,
    internalRefs := instr_291_internalRefs,
    externalRefs := instr_291_externalRefs,
    defRefs := instr_291_defRefs }
theorem instr_291_missing_sec : internalMissingSectionFaults instr_291 = [] := by decide +kernel
theorem instr_291_omitted_sec : internalOmittedSectionFaults instr_291 = [] := by decide +kernel
theorem instr_291_missing_sub : internalMissingSubFaults instr_291 = [] := by decide +kernel
theorem instr_291_omitted_sub : internalOmittedSubFaults instr_291 = [] := by decide +kernel
theorem instr_291_external : externalFaults statuteIndex statuteIndexTree instr_291 = [("body:2", "Property Organization Act, 2012")] := by decide +kernel
theorem instr_291_defrefs : defRefFaults instr_291 = [] := by decide +kernel
theorem instr_291_dup_secs : duplicateSectionKeys instr_291 = [] := by decide +kernel
def instr_291_dup_subs_expected_0 : List (String × String) := [("body:2", "1/xxix")]
theorem instr_291_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_291_sections_0, [], [], [], []⟩ = instr_291_dup_subs_expected_0 := by decide +kernel
def instr_291_dup_subs_expected_1 : List (String × String) := []
theorem instr_291_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_291_sections_1, [], [], [], []⟩ = instr_291_dup_subs_expected_1 := by decide +kernel
theorem instr_291_dup_subs : duplicateSubPaths instr_291 = instr_291_dup_subs_expected_0 ++ (instr_291_dup_subs_expected_1) := ((splitDupSub instr_291_sections_0 (instr_291_sections_1)).trans (appEq instr_291_dup_subs_0 instr_291_dup_subs_1))
theorem instr_291_body_gaps : bodySectionGaps instr_291 = [] := by decide +kernel

-- ACT-XVI-2026: Ghurki Institute of Science and Technology Act, 2026
def instr_292_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:constituent college", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:department", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Executive Committee", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Institute Teacher", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Officer", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Patron", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Pro-Rector", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Rector", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:Representation Committees", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"y", .inForce⟩, ⟨"def:teachers", .inForce⟩, ⟨"z", .inForce⟩, ⟨"def:Trust", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"1/b/viii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/p/i", .inForce⟩, ⟨"2/p/ii", .inForce⟩, ⟨"2/p/iii", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩]
def instr_292_sections_1 : List Section :=
  [⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩]
def instr_292_sections : List Section :=
  instr_292_sections_0 ++ (instr_292_sections_1)
def instr_292_defs : List String :=
  ["Academic Council", "Authority", "Board", "Chancellor", "Commission", "constituent college", "Dean", "department", "Director", "Executive Committee", "Faculty", "Government", "Institute", "Institute Teacher", "Officer", "Patron", "prescribed", "Principal", "Pro-Rector", "Rector", "Representation Committees", "Review Panel", "Search Committee", "Rules", "teachers", "Trust"]
def instr_292_internalRefs : List InternalRef :=
  [⟨"body:2", "22", "", 21, 15, "body"⟩, ⟨"body:2", "8", "", 7, 12, "body"⟩, ⟨"body:2", "30", "", 29, 14, "body"⟩, ⟨"body:3", "22", "", 21, 15, "body"⟩, ⟨"body:10", "10", "4", 9, 3, "body"⟩, ⟨"body:23", "30", "", 29, 14, "body"⟩, ⟨"body:23", "23", "1/f", 22, 6, "body"⟩, ⟨"body:23", "23", "1/g", 22, 7, "body"⟩, ⟨"body:23", "23", "1/h", 22, 8, "body"⟩, ⟨"body:23", "23", "1", 22, 0, "body"⟩, ⟨"body:23", "23", "1/f", 22, 6, "body"⟩, ⟨"body:23", "23", "1/g", 22, 7, "body"⟩, ⟨"body:23", "23", "1/h", 22, 8, "body"⟩, ⟨"body:24", "32", "", 31, 18, "body"⟩, ⟨"body:24", "33", "", 32, 13, "body"⟩, ⟨"body:26", "30", "", 29, 14, "body"⟩, ⟨"body:26", "26", "1/e", 25, 6, "body"⟩, ⟨"body:28", "30", "", 29, 14, "body"⟩, ⟨"body:30", "23", "", 22, 22, "body"⟩, ⟨"body:30", "26", "", 25, 6, "body"⟩, ⟨"body:30", "28", "", 27, 7, "body"⟩, ⟨"body:32", "32", "1/a", 31, 1, "body"⟩, ⟨"body:32", "32", "1/k", 31, 11, "body"⟩, ⟨"body:33", "7", "1", 6, 0, "body"⟩]
def instr_292_externalRefs : List (String × String × Nat) :=
  [("body:2", "Higher Education Commission Act, 2002", 962), ("body:2", "ACT-XXI-1860", 494), ("body:3", "Higher Education Commission Act, 2002", 962)]
def instr_292_defRefs : List (String × String × Nat) :=
  []
def instr_292 : Instr :=
  { code := "ACT-XVI-2026",
    title := "Ghurki Institute of Science and Technology Act, 2026",
    year := 2026,
    sections := instr_292_sections,
    defs := instr_292_defs,
    internalRefs := instr_292_internalRefs,
    externalRefs := instr_292_externalRefs,
    defRefs := instr_292_defRefs }
theorem instr_292_missing_sec : internalMissingSectionFaults instr_292 = [] := by decide +kernel
theorem instr_292_omitted_sec : internalOmittedSectionFaults instr_292 = [] := by decide +kernel
theorem instr_292_missing_sub : internalMissingSubFaults instr_292 = [("body:26", "26", "1/e")] := by decide +kernel
theorem instr_292_omitted_sub : internalOmittedSubFaults instr_292 = [] := by decide +kernel
theorem instr_292_external : externalFaults statuteIndex statuteIndexTree instr_292 = [("body:2", "Higher Education Commission Act, 2002"), ("body:3", "Higher Education Commission Act, 2002")] := by decide +kernel
theorem instr_292_defrefs : defRefFaults instr_292 = [] := by decide +kernel
theorem instr_292_dup_secs : duplicateSectionKeys instr_292 = [] := by decide +kernel
def instr_292_dup_subs_expected_0 : List (String × String) := []
theorem instr_292_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_292_sections_0, [], [], [], []⟩ = instr_292_dup_subs_expected_0 := by decide +kernel
def instr_292_dup_subs_expected_1 : List (String × String) := []
theorem instr_292_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_292_sections_1, [], [], [], []⟩ = instr_292_dup_subs_expected_1 := by decide +kernel
theorem instr_292_dup_subs : duplicateSubPaths instr_292 = instr_292_dup_subs_expected_0 ++ (instr_292_dup_subs_expected_1) := ((splitDupSub instr_292_sections_0 (instr_292_sections_1)).trans (appEq instr_292_dup_subs_0 instr_292_dup_subs_1))
theorem instr_292_body_gaps : bodySectionGaps instr_292 = [] := by decide +kernel

-- ACT-XIII-1899: Glanders and Farcy Act,1899
def instr_293_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:diseased", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .repealed, []⟩]
def instr_293_defs : List String :=
  ["diseased"]
def instr_293_internalRefs : List InternalRef :=
  [⟨"body:3", "2", "2", 1, 2, "body"⟩, ⟨"body:13", "9", "", 8, 2, "body"⟩, ⟨"body:13", "11", "", 10, 0, "body"⟩, ⟨"body:14", "8", "", 7, 3, "body"⟩, ⟨"body:14", "11", "", 10, 0, "body"⟩]
def instr_293_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-XLV-1860", 399)]
def instr_293_defRefs : List (String × String × Nat) :=
  []
def instr_293 : Instr :=
  { code := "ACT-XIII-1899",
    title := "Glanders and Farcy Act,1899",
    year := 1899,
    sections := instr_293_sections,
    defs := instr_293_defs,
    internalRefs := instr_293_internalRefs,
    externalRefs := instr_293_externalRefs,
    defRefs := instr_293_defRefs }
theorem instr_293_missing_sec : internalMissingSectionFaults instr_293 = [] := by decide +kernel
theorem instr_293_omitted_sec : internalOmittedSectionFaults instr_293 = [] := by decide +kernel
theorem instr_293_missing_sub : internalMissingSubFaults instr_293 = [] := by decide +kernel
theorem instr_293_omitted_sub : internalOmittedSubFaults instr_293 = [] := by decide +kernel
theorem instr_293_external : externalFaults statuteIndex statuteIndexTree instr_293 = [] := by decide +kernel
theorem instr_293_defrefs : defRefFaults instr_293 = [] := by decide +kernel
theorem instr_293_dup_secs : duplicateSectionKeys instr_293 = [] := by decide +kernel
theorem instr_293_dup_subs : duplicateSubPaths instr_293 = [] := by decide +kernel
theorem instr_293_body_gaps : bodySectionGaps instr_293 = [] := by decide +kernel

-- ACT-XVII-2013: Global Climate-Change Impact Studies Centre Act, 2013
def instr_294_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Centre", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:employees", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Executive Director", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:research studies", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/ha", .inForce⟩, ⟨"3/hb", .inForce⟩, ⟨"3/hc", .inForce⟩, ⟨"3/hc/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/k", .inForce⟩, ⟨"3/l", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩, ⟨"b/v", .inForce⟩, ⟨"b/vi", .inForce⟩, ⟨"b/vii", .inForce⟩, ⟨"b/viii", .inForce⟩, ⟨"b/ix", .inForce⟩, ⟨"b/x", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩]
def instr_294_defs : List String :=
  ["Board", "Centre", "Chairman", "employees", "Executive Director", "Fund", "prescribed", "research studies"]
def instr_294_internalRefs : List InternalRef :=
  [⟨"body:2", "5", "", 4, 21, "body"⟩, ⟨"body:2", "3", "", 2, 4, "body"⟩, ⟨"body:2", "9", "", 8, 9, "body"⟩, ⟨"body:2", "10", "", 9, 8, "body"⟩]
def instr_294_externalRefs : List (String × String × Nat) :=
  []
def instr_294_defRefs : List (String × String × Nat) :=
  []
def instr_294 : Instr :=
  { code := "ACT-XVII-2013",
    title := "Global Climate-Change Impact Studies Centre Act, 2013",
    year := 2013,
    sections := instr_294_sections,
    defs := instr_294_defs,
    internalRefs := instr_294_internalRefs,
    externalRefs := instr_294_externalRefs,
    defRefs := instr_294_defRefs }
theorem instr_294_missing_sec : internalMissingSectionFaults instr_294 = [] := by decide +kernel
theorem instr_294_omitted_sec : internalOmittedSectionFaults instr_294 = [] := by decide +kernel
theorem instr_294_missing_sub : internalMissingSubFaults instr_294 = [] := by decide +kernel
theorem instr_294_omitted_sub : internalOmittedSubFaults instr_294 = [] := by decide +kernel
theorem instr_294_external : externalFaults statuteIndex statuteIndexTree instr_294 = [] := by decide +kernel
theorem instr_294_defrefs : defRefFaults instr_294 = [] := by decide +kernel
theorem instr_294_dup_secs : duplicateSectionKeys instr_294 = [] := by decide +kernel
theorem instr_294_dup_subs : duplicateSubPaths instr_294 = [] := by decide +kernel
theorem instr_294_body_gaps : bodySectionGaps instr_294 = [] := by decide +kernel

-- ACT-IV-1899: Government Buildings Act,1899
def instr_295_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩]
def instr_295_defs : List String :=
  []
def instr_295_internalRefs : List InternalRef :=
  []
def instr_295_externalRefs : List (String × String × Nat) :=
  []
def instr_295_defRefs : List (String × String × Nat) :=
  []
def instr_295 : Instr :=
  { code := "ACT-IV-1899",
    title := "Government Buildings Act,1899",
    year := 1899,
    sections := instr_295_sections,
    defs := instr_295_defs,
    internalRefs := instr_295_internalRefs,
    externalRefs := instr_295_externalRefs,
    defRefs := instr_295_defRefs }
theorem instr_295_missing_sec : internalMissingSectionFaults instr_295 = [] := by decide +kernel
theorem instr_295_omitted_sec : internalOmittedSectionFaults instr_295 = [] := by decide +kernel
theorem instr_295_missing_sub : internalMissingSubFaults instr_295 = [] := by decide +kernel
theorem instr_295_omitted_sub : internalOmittedSubFaults instr_295 = [] := by decide +kernel
theorem instr_295_external : externalFaults statuteIndex statuteIndexTree instr_295 = [] := by decide +kernel
theorem instr_295_defrefs : defRefFaults instr_295 = [] := by decide +kernel
theorem instr_295_dup_secs : duplicateSectionKeys instr_295 = [] := by decide +kernel
theorem instr_295_dup_subs : duplicateSubPaths instr_295 = [] := by decide +kernel
theorem instr_295_body_gaps : bodySectionGaps instr_295 = [] := by decide +kernel

-- ACT-XV-1895: Government Grants Act, 1895
def instr_296_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩]
def instr_296_defs : List String :=
  []
def instr_296_internalRefs : List InternalRef :=
  []
def instr_296_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1882", 76)]
def instr_296_defRefs : List (String × String × Nat) :=
  []
def instr_296 : Instr :=
  { code := "ACT-XV-1895",
    title := "Government Grants Act, 1895",
    year := 1895,
    sections := instr_296_sections,
    defs := instr_296_defs,
    internalRefs := instr_296_internalRefs,
    externalRefs := instr_296_externalRefs,
    defRefs := instr_296_defRefs }
theorem instr_296_missing_sec : internalMissingSectionFaults instr_296 = [] := by decide +kernel
theorem instr_296_omitted_sec : internalOmittedSectionFaults instr_296 = [] := by decide +kernel
theorem instr_296_missing_sub : internalMissingSubFaults instr_296 = [] := by decide +kernel
theorem instr_296_omitted_sub : internalOmittedSubFaults instr_296 = [] := by decide +kernel
theorem instr_296_external : externalFaults statuteIndex statuteIndexTree instr_296 = [] := by decide +kernel
theorem instr_296_defrefs : defRefFaults instr_296 = [] := by decide +kernel
theorem instr_296_dup_secs : duplicateSectionKeys instr_296 = [] := by decide +kernel
theorem instr_296_dup_subs : duplicateSubPaths instr_296 = [] := by decide +kernel
theorem instr_296_body_gaps : bodySectionGaps instr_296 = [] := by decide +kernel

-- PK-1892-GOVERNMENT-MANAGEMENT-OF-PRIVATE-ESTATES-ACT-1892: Government Management of Private Estates Act, 1892
def instr_297_sections : List Section :=
  []
def instr_297_defs : List String :=
  []
def instr_297_internalRefs : List InternalRef :=
  []
def instr_297_externalRefs : List (String × String × Nat) :=
  []
def instr_297_defRefs : List (String × String × Nat) :=
  []
def instr_297 : Instr :=
  { code := "PK-1892-GOVERNMENT-MANAGEMENT-OF-PRIVATE-ESTATES-ACT-1892",
    title := "Government Management of Private Estates Act, 1892",
    year := 1892,
    sections := instr_297_sections,
    defs := instr_297_defs,
    internalRefs := instr_297_internalRefs,
    externalRefs := instr_297_externalRefs,
    defRefs := instr_297_defRefs }
theorem instr_297_missing_sec : internalMissingSectionFaults instr_297 = [] := by decide +kernel
theorem instr_297_omitted_sec : internalOmittedSectionFaults instr_297 = [] := by decide +kernel
theorem instr_297_missing_sub : internalMissingSubFaults instr_297 = [] := by decide +kernel
theorem instr_297_omitted_sub : internalOmittedSubFaults instr_297 = [] := by decide +kernel
theorem instr_297_external : externalFaults statuteIndex statuteIndexTree instr_297 = [] := by decide +kernel
theorem instr_297_defrefs : defRefFaults instr_297 = [] := by decide +kernel
theorem instr_297_dup_secs : duplicateSectionKeys instr_297 = [] := by decide +kernel
theorem instr_297_dup_subs : duplicateSubPaths instr_297 = [] := by decide +kernel
theorem instr_297_body_gaps : bodySectionGaps instr_297 = [] := by decide +kernel

-- ACT-X-1892: Government Management of Private Estates Act, 1892
def instr_298_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:immoveable property", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:gross income", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:private estates under Government management", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩]
def instr_298_defs : List String :=
  ["immoveable property", "gross income", "private estates under Government management"]
def instr_298_internalRefs : List InternalRef :=
  []
def instr_298_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1908", 165), ("body:9", "Repealing and Amending Act, 1914", 962)]
def instr_298_defRefs : List (String × String × Nat) :=
  []
def instr_298 : Instr :=
  { code := "ACT-X-1892",
    title := "Government Management of Private Estates Act, 1892",
    year := 1892,
    sections := instr_298_sections,
    defs := instr_298_defs,
    internalRefs := instr_298_internalRefs,
    externalRefs := instr_298_externalRefs,
    defRefs := instr_298_defRefs }
theorem instr_298_missing_sec : internalMissingSectionFaults instr_298 = [] := by decide +kernel
theorem instr_298_omitted_sec : internalOmittedSectionFaults instr_298 = [] := by decide +kernel
theorem instr_298_missing_sub : internalMissingSubFaults instr_298 = [] := by decide +kernel
theorem instr_298_omitted_sub : internalOmittedSubFaults instr_298 = [] := by decide +kernel
theorem instr_298_external : externalFaults statuteIndex statuteIndexTree instr_298 = [("body:9", "Repealing and Amending Act, 1914")] := by decide +kernel
theorem instr_298_defrefs : defRefFaults instr_298 = [] := by decide +kernel
theorem instr_298_dup_secs : duplicateSectionKeys instr_298 = [] := by decide +kernel
theorem instr_298_dup_subs : duplicateSubPaths instr_298 = [] := by decide +kernel
theorem instr_298_body_gaps : bodySectionGaps instr_298 = [] := by decide +kernel

-- ACT-V-1873: Government Savings Banks Act, 1873
def instr_299_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, [⟨"def:depositor", .inForce⟩, ⟨"def:deposit", .inForce⟩, ⟨"def:Secretary", .inForce⟩, ⟨"def:minor", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "9", .omitted, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .omitted, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩]
def instr_299_defs : List String :=
  ["depositor", "deposit", "Secretary", "minor"]
def instr_299_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "3", 3, 2, "body"⟩, ⟨"body:6", "4", "5", 3, 4, "body"⟩, ⟨"body:6", "4", "5", 3, 4, "body"⟩, ⟨"body:7", "4", "5", 3, 4, "body"⟩, ⟨"body:14", "8", "", 7, 1, "body"⟩, ⟨"body:14", "10", "", 9, 0, "body"⟩, ⟨"body:14", "12", "", 11, 0, "body"⟩, ⟨"body:14", "13", "", 12, 0, "body"⟩]
def instr_299_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-IX-1875", 103), ("body:4", "ACT-XXXIX-1925", 630), ("body:7", "ACT-XLV-1860", 399), ("body:8", "ACT-VII-1870", 214), ("body:13", "ACT-XXXIX-1925", 630)]
def instr_299_defRefs : List (String × String × Nat) :=
  []
def instr_299 : Instr :=
  { code := "ACT-V-1873",
    title := "Government Savings Banks Act, 1873",
    year := 1873,
    sections := instr_299_sections,
    defs := instr_299_defs,
    internalRefs := instr_299_internalRefs,
    externalRefs := instr_299_externalRefs,
    defRefs := instr_299_defRefs }
theorem instr_299_missing_sec : internalMissingSectionFaults instr_299 = [] := by decide +kernel
theorem instr_299_omitted_sec : internalOmittedSectionFaults instr_299 = [] := by decide +kernel
theorem instr_299_missing_sub : internalMissingSubFaults instr_299 = [] := by decide +kernel
theorem instr_299_omitted_sub : internalOmittedSubFaults instr_299 = [] := by decide +kernel
theorem instr_299_external : externalFaults statuteIndex statuteIndexTree instr_299 = [] := by decide +kernel
theorem instr_299_defrefs : defRefFaults instr_299 = [] := by decide +kernel
theorem instr_299_dup_secs : duplicateSectionKeys instr_299 = [] := by decide +kernel
theorem instr_299_dup_subs : duplicateSubPaths instr_299 = [] := by decide +kernel
theorem instr_299_body_gaps : bodySectionGaps instr_299 = [] := by decide +kernel

-- ACT-III-1893: Government Tenants (North-West Frontier) Act, 1893
def instr_300_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:Deputy Commissioner", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩]
def instr_300_defs : List String :=
  ["Deputy Commissioner"]
def instr_300_internalRefs : List InternalRef :=
  []
def instr_300_externalRefs : List (String × String × Nat) :=
  [("body:7", "Punjab Tenancy Act, 1887", 962), ("body:7", "Hazara Tenancy Regulation, 1887", 962)]
def instr_300_defRefs : List (String × String × Nat) :=
  []
def instr_300 : Instr :=
  { code := "ACT-III-1893",
    title := "Government Tenants (North-West Frontier) Act, 1893",
    year := 1893,
    sections := instr_300_sections,
    defs := instr_300_defs,
    internalRefs := instr_300_internalRefs,
    externalRefs := instr_300_externalRefs,
    defRefs := instr_300_defRefs }
theorem instr_300_missing_sec : internalMissingSectionFaults instr_300 = [] := by decide +kernel
theorem instr_300_omitted_sec : internalOmittedSectionFaults instr_300 = [] := by decide +kernel
theorem instr_300_missing_sub : internalMissingSubFaults instr_300 = [] := by decide +kernel
theorem instr_300_omitted_sub : internalOmittedSubFaults instr_300 = [] := by decide +kernel
theorem instr_300_external : externalFaults statuteIndex statuteIndexTree instr_300 = [("body:7", "Punjab Tenancy Act, 1887"), ("body:7", "Hazara Tenancy Regulation, 1887")] := by decide +kernel
theorem instr_300_defrefs : defRefFaults instr_300 = [] := by decide +kernel
theorem instr_300_dup_secs : duplicateSectionKeys instr_300 = [] := by decide +kernel
theorem instr_300_dup_subs : duplicateSubPaths instr_300 = [] := by decide +kernel
theorem instr_300_body_gaps : bodySectionGaps instr_300 = [] := by decide +kernel

-- ACT-III-1926: Government Trading Taxation Act, 1926
def instr_301_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩]
def instr_301_defs : List String :=
  []
def instr_301_internalRefs : List InternalRef :=
  []
def instr_301_externalRefs : List (String × String × Nat) :=
  [("body:2", "Income Tax Ordinance, 1979", 962)]
def instr_301_defRefs : List (String × String × Nat) :=
  []
def instr_301 : Instr :=
  { code := "ACT-III-1926",
    title := "Government Trading Taxation Act, 1926",
    year := 1926,
    sections := instr_301_sections,
    defs := instr_301_defs,
    internalRefs := instr_301_internalRefs,
    externalRefs := instr_301_externalRefs,
    defRefs := instr_301_defRefs }
theorem instr_301_missing_sec : internalMissingSectionFaults instr_301 = [] := by decide +kernel
theorem instr_301_omitted_sec : internalOmittedSectionFaults instr_301 = [] := by decide +kernel
theorem instr_301_missing_sub : internalMissingSubFaults instr_301 = [] := by decide +kernel
theorem instr_301_omitted_sub : internalOmittedSubFaults instr_301 = [] := by decide +kernel
theorem instr_301_external : externalFaults statuteIndex statuteIndexTree instr_301 = [("body:2", "Income Tax Ordinance, 1979")] := by decide +kernel
theorem instr_301_defrefs : defRefFaults instr_301 = [] := by decide +kernel
theorem instr_301_dup_secs : duplicateSectionKeys instr_301 = [] := by decide +kernel
theorem instr_301_dup_subs : duplicateSubPaths instr_301 = [] := by decide +kernel
theorem instr_301_body_gaps : bodySectionGaps instr_301 = [] := by decide +kernel

-- ACT-VIII-1890: Guardians and Wards Act, 1890
def instr_302_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"def:minor", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:guardian", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:ward", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:the Court", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/b/i", .inForce⟩, ⟨"5/b/ii", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:Collector", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "4A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .omitted, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "34A", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/ff", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "51", .omitted, []⟩,
   ⟨"body", "52", .repealed, []⟩,
   ⟨"body", "53", .repealed, []⟩]
def instr_302_defs : List String :=
  ["minor", "guardian", "ward", "the Court", "Collector", "prescribed"]
def instr_302_internalRefs : List InternalRef :=
  [⟨"body:4", "4A", "", 4, 4, "body"⟩, ⟨"body:4A", "4A", "1", 4, 0, "body"⟩, ⟨"body:4A", "4A", "1", 4, 0, "body"⟩, ⟨"body:10", "10", "1", 10, 0, "body"⟩, ⟨"body:11", "10", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "2", 11, 7, "body"⟩, ⟨"body:12", "12", "1", 12, 0, "body"⟩, ⟨"body:14", "14", "1", 14, 0, "body"⟩, ⟨"body:26", "26", "1", 26, 0, "body"⟩, ⟨"body:31", "29", "", 29, 2, "body"⟩, ⟨"body:31", "29", "", 29, 2, "body"⟩, ⟨"body:34A", "34", "c", 34, 2, "body"⟩, ⟨"body:39", "39", "g", 40, 6, "body"⟩, ⟨"body:39", "39", "h", 40, 7, "body"⟩, ⟨"body:43", "43", "1", 44, 0, "body"⟩, ⟨"body:43", "43", "2", 44, 1, "body"⟩, ⟨"body:43", "43", "1", 44, 0, "body"⟩, ⟨"body:43", "43", "2", 44, 1, "body"⟩, ⟨"body:43", "43", "2", 44, 1, "body"⟩, ⟨"body:44", "26", "", 26, 2, "body"⟩, ⟨"body:45", "12", "", 12, 5, "body"⟩, ⟨"body:45", "25", "", 25, 3, "body"⟩, ⟨"body:45", "34", "b", 34, 1, "body"⟩, ⟨"body:45", "41", "3", 42, 10, "body"⟩, ⟨"body:45", "45", "1", 46, 0, "body"⟩, ⟨"body:47", "7", "", 7, 5, "body"⟩, ⟨"body:47", "9", "3", 9, 2, "body"⟩, ⟨"body:47", "25", "", 25, 3, "body"⟩, ⟨"body:47", "26", "", 26, 2, "body"⟩, ⟨"body:47", "28", "", 28, 0, "body"⟩, ⟨"body:47", "29", "", 29, 2, "body"⟩, ⟨"body:47", "32", "", 32, 0, "body"⟩, ⟨"body:47", "39", "", 40, 13, "body"⟩, ⟨"body:47", "40", "", 41, 2, "body"⟩, ⟨"body:47", "43", "", 44, 5, "body"⟩, ⟨"body:47", "44", "", 45, 0, "body"⟩, ⟨"body:47", "45", "", 46, 5, "body"⟩, ⟨"body:50", "28", "", 28, 0, "body"⟩, ⟨"body:50", "29", "", 29, 2, "body"⟩, ⟨"body:50", "34", "a", 34, 0, "body"⟩, ⟨"body:50", "34", "b", 34, 1, "body"⟩, ⟨"body:50", "34", "c", 34, 2, "body"⟩, ⟨"body:50", "34", "d", 34, 3, "body"⟩, ⟨"body:50", "34A", "", 35, 0, "body"⟩, ⟨"body:50", "50", "1/a", 51, 1, "body"⟩, ⟨"body:50", "50", "1/i", 51, 10, "body"⟩]
def instr_302_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-IX-1875", 103), ("body:4", "ACT-V-1908", 165), ("body:10", "ACT-V-1908", 165), ("body:11", "ACT-V-1908", 165), ("body:25", "ACT-V-1898", 164), ("body:43", "ACT-V-1908", 165), ("body:46", "ACT-V-1908", 165), ("body:48", "ACT-V-1908", 165)]
def instr_302_defRefs : List (String × String × Nat) :=
  []
def instr_302 : Instr :=
  { code := "ACT-VIII-1890",
    title := "Guardians and Wards Act, 1890",
    year := 1890,
    sections := instr_302_sections,
    defs := instr_302_defs,
    internalRefs := instr_302_internalRefs,
    externalRefs := instr_302_externalRefs,
    defRefs := instr_302_defRefs }
theorem instr_302_missing_sec : internalMissingSectionFaults instr_302 = [] := by decide +kernel
theorem instr_302_omitted_sec : internalOmittedSectionFaults instr_302 = [] := by decide +kernel
theorem instr_302_missing_sub : internalMissingSubFaults instr_302 = [] := by decide +kernel
theorem instr_302_omitted_sub : internalOmittedSubFaults instr_302 = [] := by decide +kernel
theorem instr_302_external : externalFaults statuteIndex statuteIndexTree instr_302 = [] := by decide +kernel
theorem instr_302_defrefs : defRefFaults instr_302 = [] := by decide +kernel
theorem instr_302_dup_secs : duplicateSectionKeys instr_302 = [] := by decide +kernel
theorem instr_302_dup_subs : duplicateSubPaths instr_302 = [("body:39", "a"), ("body:39", "b")] := by decide +kernel
theorem instr_302_body_gaps : bodySectionGaps instr_302 = [] := by decide +kernel

-- ACT-LI-2023: Gun and Country Club Act, 2023
def instr_303_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Administrator", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Club", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Division concerned", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Management Committee", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩]⟩]
def instr_303_defs : List String :=
  ["Administrator", "Club", "Division concerned", "Management Committee", "Prescribed"]
def instr_303_internalRefs : List InternalRef :=
  [⟨"body:2", "5", "", 4, 4, "body"⟩, ⟨"body:2", "7", "", 6, 12, "body"⟩, ⟨"body:7", "7", "1/a", 6, 1, "body"⟩, ⟨"body:7", "7", "2", 6, 7, "body"⟩, ⟨"body:7", "7", "2", 6, 7, "body"⟩, ⟨"body:7", "7", "1/a", 6, 1, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩]
def instr_303_externalRefs : List (String × String × Nat) :=
  [("body:9", "the Constitution", 962), ("body:10", "the Constitution", 962)]
def instr_303_defRefs : List (String × String × Nat) :=
  []
def instr_303 : Instr :=
  { code := "ACT-LI-2023",
    title := "Gun and Country Club Act, 2023",
    year := 2023,
    sections := instr_303_sections,
    defs := instr_303_defs,
    internalRefs := instr_303_internalRefs,
    externalRefs := instr_303_externalRefs,
    defRefs := instr_303_defRefs }
theorem instr_303_missing_sec : internalMissingSectionFaults instr_303 = [] := by decide +kernel
theorem instr_303_omitted_sec : internalOmittedSectionFaults instr_303 = [] := by decide +kernel
theorem instr_303_missing_sub : internalMissingSubFaults instr_303 = [] := by decide +kernel
theorem instr_303_omitted_sub : internalOmittedSubFaults instr_303 = [] := by decide +kernel
theorem instr_303_external : externalFaults statuteIndex statuteIndexTree instr_303 = [("body:9", "the Constitution"), ("body:10", "the Constitution")] := by decide +kernel
theorem instr_303_defrefs : defRefFaults instr_303 = [] := by decide +kernel
theorem instr_303_dup_secs : duplicateSectionKeys instr_303 = [] := by decide +kernel
theorem instr_303_dup_subs : duplicateSubPaths instr_303 = [] := by decide +kernel
theorem instr_303_body_gaps : bodySectionGaps instr_303 = [] := by decide +kernel

-- ORD-LXXVII-2002: Gwadar Port Authority Ordinance, 2002
def instr_304_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Agency", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Building", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:CDWP", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:ECNEC", .inForce⟩, ⟨"ga", .inForce⟩, ⟨"def:division concerned", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Land Acquisition Collector", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:goods", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:high-water mark", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:land", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:local body", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:market value", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:port area", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:scheme", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩, ⟨"3/b/iii", .inForce⟩, ⟨"3/b/iv", .inForce⟩, ⟨"3/b/v", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/d/i", .inForce⟩, ⟨"3/d/ii", .inForce⟩, ⟨"3/d/iii", .inForce⟩, ⟨"3/d/iv", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_304_sections_1 : List Section :=
  [⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, []⟩,
   ⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, []⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, []⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, []⟩,
   ⟨"body", "74", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, []⟩]
def instr_304_sections : List Section :=
  instr_304_sections_0 ++ (instr_304_sections_1)
def instr_304_defs : List String :=
  ["Agency", "Authority", "Building", "Board", "CDWP", "Chairman", "ECNEC", "division concerned", "Land Acquisition Collector", "goods", "high-water mark", "land", "local body", "market value", "member", "port area", "regulations", "rules", "scheme"]
def instr_304_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 2, "body"⟩, ⟨"body:2", "6", "", 5, 18, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩, ⟨"body:12", "11", "", 10, 20, "body"⟩, ⟨"body:13", "11", "6", 10, 16, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:13", "13", "3", 12, 18, "body"⟩, ⟨"body:14", "13", "", 12, 34, "body"⟩, ⟨"body:19", "15", "", 14, 3, "body"⟩, ⟨"body:20", "19", "2", 18, 1, "body"⟩, ⟨"body:20", "19", "3", 18, 2, "body"⟩, ⟨"body:23", "15", "", 14, 3, "body"⟩, ⟨"body:23", "16", "", 15, 2, "body"⟩, ⟨"body:23", "17", "", 16, 0, "body"⟩, ⟨"body:23", "18", "", 17, 3, "body"⟩, ⟨"body:23", "19", "", 18, 4, "body"⟩, ⟨"body:23", "20", "", 19, 5, "body"⟩, ⟨"body:23", "21", "", 20, 2, "body"⟩, ⟨"body:23", "22", "", 21, 0, "body"⟩, ⟨"body:25", "26", "", 25, 0, "body"⟩, ⟨"body:30", "11", "", 10, 20, "body"⟩, ⟨"body:36", "35", "", 34, 8, "body"⟩, ⟨"body:37", "37", "1", 36, 0, "body"⟩, ⟨"body:38", "37", "", 36, 2, "body"⟩, ⟨"body:39", "35", "", 34, 8, "body"⟩, ⟨"body:40", "39", "", 38, 2, "body"⟩, ⟨"body:41", "42", "", 41, 5, "body"⟩, ⟨"body:41", "43", "", 42, 5, "body"⟩, ⟨"body:44", "40", "", 39, 3, "body"⟩, ⟨"body:45", "39", "1", 38, 0, "body"⟩, ⟨"body:48", "48", "2", 47, 1, "body"⟩, ⟨"body:49", "48", "", 47, 3, "body"⟩, ⟨"body:49", "48", "", 47, 3, "body"⟩, ⟨"body:52", "51", "", 50, 0, "body"⟩, ⟨"body:60", "60", "b", 59, 1, "body"⟩, ⟨"body:63", "25", "", 24, 6, "body"⟩, ⟨"body:74", "74", "2/a/i", 73, 3, "body"⟩, ⟨"body:74", "74", "2/a", 73, 2, "body"⟩, ⟨"body:74", "74", "2/b", 73, 5, "body"⟩, ⟨"body:74", "74", "2/a", 73, 2, "body"⟩, ⟨"body:74", "74", "2/b", 73, 5, "body"⟩, ⟨"body:74", "74", "2/b", 73, 5, "body"⟩, ⟨"body:76", "76", "2", 75, 1, "body"⟩]
def instr_304_externalRefs : List (String × String × Nat) :=
  [("body:13", "ACT-XV-1908", 414), ("body:24", "ACT-XV-1908", 414), ("body:25", "ACT-XV-1908", 414), ("body:49", "ACT-V-1908", 165), ("body:49", "ACT-V-1898", 164), ("body:49", "ACT-V-1898", 164), ("body:49", "ACT-XLV-1860", 399), ("body:49", "ACT-XLV-1860", 399), ("body:51", "ACT-LXXI-1973", 151), ("body:54", "ACT-XLV-1860", 399), ("body:57", "Industrial Relations Ordinance, 1969", 962), ("body:58", "ACT-XV-1908", 414), ("body:60", "ORD-X-1961", 775), ("body:62", "ACT-XLV-1860", 399), ("body:75", "ACT-XV-1908", 414), ("body:75", "ACT-XV-1908", 414), ("body:75", "ACT-XV-1908", 414)]
def instr_304_defRefs : List (String × String × Nat) :=
  []
def instr_304 : Instr :=
  { code := "ORD-LXXVII-2002",
    title := "Gwadar Port Authority Ordinance, 2002",
    year := 2002,
    sections := instr_304_sections,
    defs := instr_304_defs,
    internalRefs := instr_304_internalRefs,
    externalRefs := instr_304_externalRefs,
    defRefs := instr_304_defRefs }
theorem instr_304_missing_sec : internalMissingSectionFaults instr_304 = [] := by decide +kernel
theorem instr_304_omitted_sec : internalOmittedSectionFaults instr_304 = [] := by decide +kernel
theorem instr_304_missing_sub : internalMissingSubFaults instr_304 = [] := by decide +kernel
theorem instr_304_omitted_sub : internalOmittedSubFaults instr_304 = [] := by decide +kernel
theorem instr_304_external : externalFaults statuteIndex statuteIndexTree instr_304 = [("body:57", "Industrial Relations Ordinance, 1969")] := by decide +kernel
theorem instr_304_defrefs : defRefFaults instr_304 = [] := by decide +kernel
theorem instr_304_dup_secs : duplicateSectionKeys instr_304 = [] := by decide +kernel
def instr_304_dup_subs_expected_0 : List (String × String) := [("body:20", "3")]
theorem instr_304_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_304_sections_0, [], [], [], []⟩ = instr_304_dup_subs_expected_0 := by decide +kernel
def instr_304_dup_subs_expected_1 : List (String × String) := []
theorem instr_304_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_304_sections_1, [], [], [], []⟩ = instr_304_dup_subs_expected_1 := by decide +kernel
theorem instr_304_dup_subs : duplicateSubPaths instr_304 = instr_304_dup_subs_expected_0 ++ (instr_304_dup_subs_expected_1) := ((splitDupSub instr_304_sections_0 (instr_304_sections_1)).trans (appEq instr_304_dup_subs_0 instr_304_dup_subs_1))
theorem instr_304_body_gaps : bodySectionGaps instr_304 = [] := by decide +kernel

-- ORD-XXXVII-1960: Gwadur (Application of Central Laws) Ordinance, 1960
def instr_305_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩]⟩]
def instr_305_defs : List String :=
  []
def instr_305_internalRefs : List InternalRef :=
  [⟨"body:3", "2", "", 1, 1, "body"⟩]
def instr_305_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-X-1897", 260)]
def instr_305_defRefs : List (String × String × Nat) :=
  []
def instr_305 : Instr :=
  { code := "ORD-XXXVII-1960",
    title := "Gwadur (Application of Central Laws) Ordinance, 1960",
    year := 1960,
    sections := instr_305_sections,
    defs := instr_305_defs,
    internalRefs := instr_305_internalRefs,
    externalRefs := instr_305_externalRefs,
    defRefs := instr_305_defRefs }
theorem instr_305_missing_sec : internalMissingSectionFaults instr_305 = [] := by decide +kernel
theorem instr_305_omitted_sec : internalOmittedSectionFaults instr_305 = [] := by decide +kernel
theorem instr_305_missing_sub : internalMissingSubFaults instr_305 = [] := by decide +kernel
theorem instr_305_omitted_sub : internalOmittedSubFaults instr_305 = [] := by decide +kernel
theorem instr_305_external : externalFaults statuteIndex statuteIndexTree instr_305 = [] := by decide +kernel
theorem instr_305_defrefs : defRefFaults instr_305 = [] := by decide +kernel
theorem instr_305_dup_secs : duplicateSectionKeys instr_305 = [] := by decide +kernel
theorem instr_305_dup_subs : duplicateSubPaths instr_305 = [] := by decide +kernel
theorem instr_305_body_gaps : bodySectionGaps instr_305 = [] := by decide +kernel

-- ACT-XIV-1879: Hackney-carriage Act, 1879
def instr_306_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, [⟨"def:hackney-carriage", .inForce⟩, ⟨"def:committee", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .repealed, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩]
def instr_306_defs : List String :=
  ["hackney-carriage", "committee"]
def instr_306_internalRefs : List InternalRef :=
  [⟨"body:6", "3", "", 2, 0, "body"⟩, ⟨"body:6", "6", "a", 5, 0, "body"⟩, ⟨"body:6", "6", "b", 5, 1, "body"⟩, ⟨"body:10", "9", "", 8, 0, "body"⟩]
def instr_306_externalRefs : List (String × String × Nat) :=
  []
def instr_306_defRefs : List (String × String × Nat) :=
  []
def instr_306 : Instr :=
  { code := "ACT-XIV-1879",
    title := "Hackney-carriage Act, 1879",
    year := 1879,
    sections := instr_306_sections,
    defs := instr_306_defs,
    internalRefs := instr_306_internalRefs,
    externalRefs := instr_306_externalRefs,
    defRefs := instr_306_defRefs }
theorem instr_306_missing_sec : internalMissingSectionFaults instr_306 = [] := by decide +kernel
theorem instr_306_omitted_sec : internalOmittedSectionFaults instr_306 = [] := by decide +kernel
theorem instr_306_missing_sub : internalMissingSubFaults instr_306 = [] := by decide +kernel
theorem instr_306_omitted_sub : internalOmittedSubFaults instr_306 = [] := by decide +kernel
theorem instr_306_external : externalFaults statuteIndex statuteIndexTree instr_306 = [] := by decide +kernel
theorem instr_306_defrefs : defRefFaults instr_306 = [] := by decide +kernel
theorem instr_306_dup_secs : duplicateSectionKeys instr_306 = [] := by decide +kernel
theorem instr_306_dup_subs : duplicateSubPaths instr_306 = [] := by decide +kernel
theorem instr_306_body_gaps : bodySectionGaps instr_306 = [] := by decide +kernel

-- ACT-XVII-2024: Hajj and Umrah (Regulation) Act, 2024
def instr_307_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:affectee", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:appellate committee", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:blacklisting", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:company", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:compensation", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:competent authority", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:complaint", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:CDCs", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:decision", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:defaulter", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:division concerned", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:donations", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:dues", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:fee", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:fund", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:grants", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:HGO", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:Hajj package", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:licence", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:service provider", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:record", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:SPA", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:UGO", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩]
def instr_307_defs : List String :=
  ["affectee", "appellate committee", "blacklisting", "company", "compensation", "competent authority", "complaint", "CDCs", "decision", "defaulter", "division concerned", "donations", "dues", "fee", "fund", "grants", "HGO", "Hajj package", "licence", "service provider", "Prescribed", "record", "regulations", "rules", "SPA", "UGO"]
def instr_307_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:19", "19", "2", 18, 1, "body"⟩]
def instr_307_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XIX-2017", 374), ("body:23", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_307_defRefs : List (String × String × Nat) :=
  []
def instr_307 : Instr :=
  { code := "ACT-XVII-2024",
    title := "Hajj and Umrah (Regulation) Act, 2024",
    year := 2024,
    sections := instr_307_sections,
    defs := instr_307_defs,
    internalRefs := instr_307_internalRefs,
    externalRefs := instr_307_externalRefs,
    defRefs := instr_307_defRefs }
theorem instr_307_missing_sec : internalMissingSectionFaults instr_307 = [] := by decide +kernel
theorem instr_307_omitted_sec : internalOmittedSectionFaults instr_307 = [] := by decide +kernel
theorem instr_307_missing_sub : internalMissingSubFaults instr_307 = [] := by decide +kernel
theorem instr_307_omitted_sub : internalOmittedSubFaults instr_307 = [] := by decide +kernel
theorem instr_307_external : externalFaults statuteIndex statuteIndexTree instr_307 = [("body:23", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_307_defrefs : defRefFaults instr_307 = [] := by decide +kernel
theorem instr_307_dup_secs : duplicateSectionKeys instr_307 = [] := by decide +kernel
theorem instr_307_dup_subs : duplicateSubPaths instr_307 = [("body:3", "1")] := by decide +kernel
theorem instr_307_body_gaps : bodySectionGaps instr_307 = [] := by decide +kernel

-- ACT-XXIV-2018: Health Services Academy (Restructuring) Act, 2018
def instr_308_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:academic council", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Academy", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:affiliate college", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Chancel or", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:college", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:department", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:director", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:faculty", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:HSA", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:HSA teacher", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:principal", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:Pro-Chancellor", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:Rector", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:representation committees", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:review panel", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:search committee", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:Senate", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:teachers", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"xxxv", .inForce⟩, ⟨"xxxvi", .inForce⟩, ⟨"xxxvii", .inForce⟩, ⟨"xxxviii", .inForce⟩, ⟨"xxxix", .inForce⟩, ⟨"xl", .inForce⟩, ⟨"xli", .inForce⟩, ⟨"xlii", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_308_sections_1 : List Section :=
  [⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_308_sections : List Section :=
  instr_308_sections_0 ++ (instr_308_sections_1)
def instr_308_defs : List String :=
  ["academic council", "Academy", "affiliate college", "Authority", "Chancel or", "college", "Dean", "department", "director", "faculty", "Government", "HSA", "HSA teacher", "prescribed", "principal", "Pro-Chancellor", "Rector", "representation committees", "review panel", "search committee", "Senate", "rules", "Syndicate", "teachers", "Vice-Chancellor"]
def instr_308_internalRefs : List InternalRef :=
  [⟨"body:2", "17", "", 16, 13, "body"⟩, ⟨"body:2", "25", "", 24, 14, "body"⟩, ⟨"body:2", "8", "5", 7, 6, "body"⟩, ⟨"body:3", "7", "", 6, 11, "body"⟩, ⟨"body:8", "20", "", 19, 0, "body"⟩, ⟨"body:9", "8", "4", 7, 3, "body"⟩, ⟨"body:9", "8", "7", 7, 8, "body"⟩, ⟨"body:11", "11", "7", 10, 12, "body"⟩, ⟨"body:18", "25", "", 24, 14, "body"⟩, ⟨"body:18", "18", "1/e", 17, 5, "body"⟩, ⟨"body:18", "18", "1/f", 17, 6, "body"⟩, ⟨"body:18", "18", "1/g", 17, 7, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:18", "18", "1/d", 17, 4, "body"⟩, ⟨"body:18", "18", "1/e", 17, 5, "body"⟩, ⟨"body:18", "18", "1/f", 17, 6, "body"⟩, ⟨"body:18", "18", "1/d", 17, 4, "body"⟩, ⟨"body:18", "18", "1/e", 17, 5, "body"⟩, ⟨"body:19", "27", "", 26, 18, "body"⟩, ⟨"body:19", "28", "", 27, 13, "body"⟩, ⟨"body:21", "25", "", 24, 14, "body"⟩, ⟨"body:21", "21", "1/c", 20, 3, "body"⟩, ⟨"body:23", "25", "", 24, 14, "body"⟩, ⟨"body:25", "18", "", 17, 20, "body"⟩, ⟨"body:25", "21", "", 20, 12, "body"⟩, ⟨"body:25", "23", "", 22, 19, "body"⟩, ⟨"body:27", "27", "1/a", 26, 1, "body"⟩, ⟨"body:27", "27", "1/l", 26, 18, "body"⟩, ⟨"body:28", "6", "1", 5, 0, "body"⟩, ⟨"body:28", "28", "1/g", 27, 7, "body"⟩, ⟨"body:28", "28", "1/i", 27, 9, "body"⟩, ⟨"body:31", "31", "2", 30, 1, "body"⟩, ⟨"body:31", "31", "6", 30, 6, "body"⟩, ⟨"body:34", "34", "1", 33, 0, "body"⟩, ⟨"body:40", "27", "", 26, 18, "body"⟩, ⟨"body:40", "28", "", 27, 13, "body"⟩]
def instr_308_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LXII-2002", 731), ("body:2", "ORD-LIII-2002", 717), ("body:3", "ORD-LXII-2002", 731), ("body:3", "ORD-LIII-2002", 717), ("body:22", "ACT-II-1882", 23), ("body:35", "ACT-XIX-1925", 359), ("body:41", "ORD-LXII-2002", 731)]
def instr_308_defRefs : List (String × String × Nat) :=
  []
def instr_308 : Instr :=
  { code := "ACT-XXIV-2018",
    title := "Health Services Academy (Restructuring) Act, 2018",
    year := 2018,
    sections := instr_308_sections,
    defs := instr_308_defs,
    internalRefs := instr_308_internalRefs,
    externalRefs := instr_308_externalRefs,
    defRefs := instr_308_defRefs }
theorem instr_308_missing_sec : internalMissingSectionFaults instr_308 = [] := by decide +kernel
theorem instr_308_omitted_sec : internalOmittedSectionFaults instr_308 = [] := by decide +kernel
theorem instr_308_missing_sub : internalMissingSubFaults instr_308 = [("body:27", "27", "1/l")] := by decide +kernel
theorem instr_308_omitted_sub : internalOmittedSubFaults instr_308 = [] := by decide +kernel
theorem instr_308_external : externalFaults statuteIndex statuteIndexTree instr_308 = [] := by decide +kernel
theorem instr_308_defrefs : defRefFaults instr_308 = [] := by decide +kernel
theorem instr_308_dup_secs : duplicateSectionKeys instr_308 = [] := by decide +kernel
def instr_308_dup_subs_expected_0 : List (String × String) := []
theorem instr_308_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_308_sections_0, [], [], [], []⟩ = instr_308_dup_subs_expected_0 := by decide +kernel
def instr_308_dup_subs_expected_1 : List (String × String) := []
theorem instr_308_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_308_sections_1, [], [], [], []⟩ = instr_308_dup_subs_expected_1 := by decide +kernel
theorem instr_308_dup_subs : duplicateSubPaths instr_308 = instr_308_dup_subs_expected_0 ++ (instr_308_dup_subs_expected_1) := ((splitDupSub instr_308_sections_0 (instr_308_sections_1)).trans (appEq instr_308_dup_subs_0 instr_308_dup_subs_1))
theorem instr_308_body_gaps : bodySectionGaps instr_308 = [] := by decide +kernel

-- ORD-LXII-2002: Health Services Academy Ordinance, 2002
def instr_309_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academy", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Executive Director", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Teacher", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩, ⟨"u", .inForce⟩, ⟨"v", .inForce⟩, ⟨"w", .inForce⟩, ⟨"x", .inForce⟩, ⟨"y", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_309_defs : List String :=
  ["Academy", "Board", "Committee", "Council", "Executive Director", "regulations", "Teacher"]
def instr_309_internalRefs : List InternalRef :=
  [⟨"body:8", "8", "1/n", 7, 14, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:15", "15", "2", 14, 1, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩]
def instr_309_externalRefs : List (String × String × Nat) :=
  []
def instr_309_defRefs : List (String × String × Nat) :=
  []
def instr_309 : Instr :=
  { code := "ORD-LXII-2002",
    title := "Health Services Academy Ordinance, 2002",
    year := 2002,
    sections := instr_309_sections,
    defs := instr_309_defs,
    internalRefs := instr_309_internalRefs,
    externalRefs := instr_309_externalRefs,
    defRefs := instr_309_defRefs }
theorem instr_309_missing_sec : internalMissingSectionFaults instr_309 = [] := by decide +kernel
theorem instr_309_omitted_sec : internalOmittedSectionFaults instr_309 = [] := by decide +kernel
theorem instr_309_missing_sub : internalMissingSubFaults instr_309 = [] := by decide +kernel
theorem instr_309_omitted_sub : internalOmittedSubFaults instr_309 = [] := by decide +kernel
theorem instr_309_external : externalFaults statuteIndex statuteIndexTree instr_309 = [] := by decide +kernel
theorem instr_309_defrefs : defRefFaults instr_309 = [] := by decide +kernel
theorem instr_309_dup_secs : duplicateSectionKeys instr_309 = [] := by decide +kernel
theorem instr_309_dup_subs : duplicateSubPaths instr_309 = [] := by decide +kernel
theorem instr_309_body_gaps : bodySectionGaps instr_309 = [] := by decide +kernel

-- ACT-XII-1997: Heavy Industries Taxila Board Act (HIT), 1997
def instr_310_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:factories", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Heavy Industries", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:member", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"i/ii", .inForce⟩, ⟨"i/iii", .inForce⟩, ⟨"i/iv", .inForce⟩, ⟨"i/v", .inForce⟩, ⟨"i/vi", .inForce⟩, ⟨"i/vii", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩]
def instr_310_defs : List String :=
  ["Board", "Chairman", "factories", "Heavy Industries", "member"]
def instr_310_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 3, "body"⟩]
def instr_310_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-XIX-2017", 374)]
def instr_310_defRefs : List (String × String × Nat) :=
  []
def instr_310 : Instr :=
  { code := "ACT-XII-1997",
    title := "Heavy Industries Taxila Board Act (HIT), 1997",
    year := 1997,
    sections := instr_310_sections,
    defs := instr_310_defs,
    internalRefs := instr_310_internalRefs,
    externalRefs := instr_310_externalRefs,
    defRefs := instr_310_defRefs }
theorem instr_310_missing_sec : internalMissingSectionFaults instr_310 = [] := by decide +kernel
theorem instr_310_omitted_sec : internalOmittedSectionFaults instr_310 = [] := by decide +kernel
theorem instr_310_missing_sub : internalMissingSubFaults instr_310 = [] := by decide +kernel
theorem instr_310_omitted_sub : internalOmittedSubFaults instr_310 = [] := by decide +kernel
theorem instr_310_external : externalFaults statuteIndex statuteIndexTree instr_310 = [] := by decide +kernel
theorem instr_310_defrefs : defRefFaults instr_310 = [] := by decide +kernel
theorem instr_310_dup_secs : duplicateSectionKeys instr_310 = [] := by decide +kernel
theorem instr_310_dup_subs : duplicateSubPaths instr_310 = [] := by decide +kernel
theorem instr_310_body_gaps : bodySectionGaps instr_310 = [] := by decide +kernel

-- ACT-LXVIII-1973: High Treason (Punishment) Act, 1973
def instr_311_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩]
def instr_311_defs : List String :=
  []
def instr_311_internalRefs : List InternalRef :=
  []
def instr_311_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962)]
def instr_311_defRefs : List (String × String × Nat) :=
  []
def instr_311 : Instr :=
  { code := "ACT-LXVIII-1973",
    title := "High Treason (Punishment) Act, 1973",
    year := 1973,
    sections := instr_311_sections,
    defs := instr_311_defs,
    internalRefs := instr_311_internalRefs,
    externalRefs := instr_311_externalRefs,
    defRefs := instr_311_defRefs }
theorem instr_311_missing_sec : internalMissingSectionFaults instr_311 = [] := by decide +kernel
theorem instr_311_omitted_sec : internalOmittedSectionFaults instr_311 = [] := by decide +kernel
theorem instr_311_missing_sub : internalMissingSubFaults instr_311 = [] := by decide +kernel
theorem instr_311_omitted_sub : internalOmittedSubFaults instr_311 = [] := by decide +kernel
theorem instr_311_external : externalFaults statuteIndex statuteIndexTree instr_311 = [("body:2", "the Constitution")] := by decide +kernel
theorem instr_311_defrefs : defRefFaults instr_311 = [] := by decide +kernel
theorem instr_311_dup_secs : duplicateSectionKeys instr_311 = [] := by decide +kernel
theorem instr_311_dup_subs : duplicateSubPaths instr_311 = [] := by decide +kernel
theorem instr_311_body_gaps : bodySectionGaps instr_311 = [] := by decide +kernel

-- ORD-LIII-2002: Higher Education Commission (HEC) Ordinance, 2002
def instr_312_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Controlling Authority", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:degree awarding institutions", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:governing body", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Higher Education", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Institutions", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Public Sector Institution", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Secretariat", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:University", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5A", .inForce⟩, ⟨"5A/expl", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/w", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/y", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩]
def instr_312_defs : List String :=
  ["Chairperson", "Commission", "Committee", "Controlling Authority", "degree awarding institutions", "governing body", "Higher Education", "Institutions", "Member", "prescribed", "Public Sector Institution", "Secretariat", "University"]
def instr_312_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 3, "body"⟩, ⟨"body:2", "13", "", 12, 2, "body"⟩, ⟨"body:2", "3", "", 2, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "6", "3", 5, 10, "body"⟩, ⟨"body:6", "6", "4", 5, 14, "body"⟩, ⟨"body:6", "6", "2/a", 5, 19, "body"⟩, ⟨"body:6", "6", "5", 5, 15, "body"⟩, ⟨"body:8", "6", "4", 5, 14, "body"⟩, ⟨"body:11", "6", "6", 5, 18, "body"⟩]
def instr_312_externalRefs : List (String × String × Nat) :=
  [("body:6", "Higher Education Commission (Amendment) Act, 2021", 962), ("body:6", "Higher Education Commission (Amendment) Act, 2021", 962), ("body:19", "ACT-XLV-1860", 399), ("body:22", "University Grants Commission Act, 1974", 962)]
def instr_312_defRefs : List (String × String × Nat) :=
  []
def instr_312 : Instr :=
  { code := "ORD-LIII-2002",
    title := "Higher Education Commission (HEC) Ordinance, 2002",
    year := 2002,
    sections := instr_312_sections,
    defs := instr_312_defs,
    internalRefs := instr_312_internalRefs,
    externalRefs := instr_312_externalRefs,
    defRefs := instr_312_defRefs }
theorem instr_312_missing_sec : internalMissingSectionFaults instr_312 = [] := by decide +kernel
theorem instr_312_omitted_sec : internalOmittedSectionFaults instr_312 = [] := by decide +kernel
theorem instr_312_missing_sub : internalMissingSubFaults instr_312 = [("body:6", "6", "2/a")] := by decide +kernel
theorem instr_312_omitted_sub : internalOmittedSubFaults instr_312 = [] := by decide +kernel
theorem instr_312_external : externalFaults statuteIndex statuteIndexTree instr_312 = [("body:6", "Higher Education Commission (Amendment) Act, 2021"), ("body:6", "Higher Education Commission (Amendment) Act, 2021"), ("body:22", "University Grants Commission Act, 1974")] := by decide +kernel
theorem instr_312_defrefs : defRefFaults instr_312 = [] := by decide +kernel
theorem instr_312_dup_secs : duplicateSectionKeys instr_312 = [] := by decide +kernel
theorem instr_312_dup_subs : duplicateSubPaths instr_312 = [] := by decide +kernel
theorem instr_312_body_gaps : bodySectionGaps instr_312 = [] := by decide +kernel

-- ACT-XV-1916: Hindu Disposition of Property Act, 1916
def instr_313_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "4", .repealed, []⟩,
   ⟨"body", "5", .inForce, []⟩]
def instr_313_defs : List String :=
  []
def instr_313_internalRefs : List InternalRef :=
  [⟨"body:3", "2", "", 1, 0, "body"⟩]
def instr_313_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-IV-1882", 76), ("body:3", "ACT-XXXIX-1925", 630), ("body:3", "ACT-XXXIX-1925", 630), ("body:3", "ACT-XXXIX-1925", 630), ("body:3", "ACT-XXXIX-1925", 630)]
def instr_313_defRefs : List (String × String × Nat) :=
  []
def instr_313 : Instr :=
  { code := "ACT-XV-1916",
    title := "Hindu Disposition of Property Act, 1916",
    year := 1916,
    sections := instr_313_sections,
    defs := instr_313_defs,
    internalRefs := instr_313_internalRefs,
    externalRefs := instr_313_externalRefs,
    defRefs := instr_313_defRefs }
theorem instr_313_missing_sec : internalMissingSectionFaults instr_313 = [] := by decide +kernel
theorem instr_313_omitted_sec : internalOmittedSectionFaults instr_313 = [] := by decide +kernel
theorem instr_313_missing_sub : internalMissingSubFaults instr_313 = [] := by decide +kernel
theorem instr_313_omitted_sub : internalOmittedSubFaults instr_313 = [] := by decide +kernel
theorem instr_313_external : externalFaults statuteIndex statuteIndexTree instr_313 = [] := by decide +kernel
theorem instr_313_defrefs : defRefFaults instr_313 = [] := by decide +kernel
theorem instr_313_dup_secs : duplicateSectionKeys instr_313 = [] := by decide +kernel
theorem instr_313_dup_subs : duplicateSubPaths instr_313 = [] := by decide +kernel
theorem instr_313_body_gaps : bodySectionGaps instr_313 = [] := by decide +kernel

-- ACT-XXX-1930: Hindu Gains of Learning Act, 1930
def instr_314_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:acquirer", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:gains of learning", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:learning", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩]
def instr_314_defs : List String :=
  ["acquirer", "gains of learning", "learning"]
def instr_314_internalRefs : List InternalRef :=
  []
def instr_314_externalRefs : List (String × String × Nat) :=
  []
def instr_314_defRefs : List (String × String × Nat) :=
  []
def instr_314 : Instr :=
  { code := "ACT-XXX-1930",
    title := "Hindu Gains of Learning Act, 1930",
    year := 1930,
    sections := instr_314_sections,
    defs := instr_314_defs,
    internalRefs := instr_314_internalRefs,
    externalRefs := instr_314_externalRefs,
    defRefs := instr_314_defRefs }
theorem instr_314_missing_sec : internalMissingSectionFaults instr_314 = [] := by decide +kernel
theorem instr_314_omitted_sec : internalOmittedSectionFaults instr_314 = [] := by decide +kernel
theorem instr_314_missing_sub : internalMissingSubFaults instr_314 = [] := by decide +kernel
theorem instr_314_omitted_sub : internalOmittedSubFaults instr_314 = [] := by decide +kernel
theorem instr_314_external : externalFaults statuteIndex statuteIndexTree instr_314 = [] := by decide +kernel
theorem instr_314_defrefs : defRefFaults instr_314 = [] := by decide +kernel
theorem instr_314_dup_secs : duplicateSectionKeys instr_314 = [] := by decide +kernel
theorem instr_314_dup_subs : duplicateSubPaths instr_314 = [] := by decide +kernel
theorem instr_314_body_gaps : bodySectionGaps instr_314 = [] := by decide +kernel

-- ACT-XII-1928: Hindu Inheritance (Removal of Disabilities) Act, 1928
def instr_315_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩]
def instr_315_defs : List String :=
  []
def instr_315_internalRefs : List InternalRef :=
  []
def instr_315_externalRefs : List (String × String × Nat) :=
  []
def instr_315_defRefs : List (String × String × Nat) :=
  []
def instr_315 : Instr :=
  { code := "ACT-XII-1928",
    title := "Hindu Inheritance (Removal of Disabilities) Act, 1928",
    year := 1928,
    sections := instr_315_sections,
    defs := instr_315_defs,
    internalRefs := instr_315_internalRefs,
    externalRefs := instr_315_externalRefs,
    defRefs := instr_315_defRefs }
theorem instr_315_missing_sec : internalMissingSectionFaults instr_315 = [] := by decide +kernel
theorem instr_315_omitted_sec : internalOmittedSectionFaults instr_315 = [] := by decide +kernel
theorem instr_315_missing_sub : internalMissingSubFaults instr_315 = [] := by decide +kernel
theorem instr_315_omitted_sub : internalOmittedSubFaults instr_315 = [] := by decide +kernel
theorem instr_315_external : externalFaults statuteIndex statuteIndexTree instr_315 = [] := by decide +kernel
theorem instr_315_defrefs : defRefFaults instr_315 = [] := by decide +kernel
theorem instr_315_dup_secs : duplicateSectionKeys instr_315 = [] := by decide +kernel
theorem instr_315_dup_subs : duplicateSubPaths instr_315 = [] := by decide +kernel
theorem instr_315_body_gaps : bodySectionGaps instr_315 = [] := by decide +kernel

-- ACT-VII-2017: Hindu Marriage Act, 2017
def instr_316_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:customary rites", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:degrees of prohibited relationship", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Hindu marriage", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:marriage register", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:marriage registrar", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:shaadiparat", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/ii/a", .inForce⟩, ⟨"2/ii/b", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/a/v", .inForce⟩, ⟨"1/a/vi", .inForce⟩, ⟨"1/a/vii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩]
def instr_316_defs : List String :=
  ["Court", "customary rites", "degrees of prohibited relationship", "Government", "Hindu marriage", "marriage register", "marriage registrar", "prescribed", "shaadiparat"]
def instr_316_internalRefs : List InternalRef :=
  [⟨"body:1", "1", "2", 0, 1, "body"⟩, ⟨"body:4", "4", "d", 3, 3, "body"⟩, ⟨"body:9", "12", "1", 11, 0, "body"⟩, ⟨"body:10", "4", "c", 3, 2, "body"⟩, ⟨"body:10", "4", "d", 3, 3, "body"⟩, ⟨"body:11", "4", "b", 3, 1, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "1/c", 10, 3, "body"⟩, ⟨"body:11", "11", "1/d", 10, 4, "body"⟩, ⟨"body:14", "12", "1/a/i", 11, 2, "body"⟩, ⟨"body:14", "12", "1/a/ii", 11, 3, "body"⟩, ⟨"body:14", "12", "1/a/iv", 11, 6, "body"⟩, ⟨"body:14", "12", "1/a/vii", 11, 9, "body"⟩, ⟨"body:14", "12", "1/b/i", 11, 18, "body"⟩, ⟨"body:14", "12", "1/b/ii", 11, 18, "body"⟩, ⟨"body:14", "12", "1/b/iv", 11, 18, "body"⟩, ⟨"body:14", "12", "1/b/vii", 11, 18, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:18", "10", "", 9, 0, "body"⟩, ⟨"body:18", "11", "", 10, 12, "body"⟩, ⟨"body:22", "14", "2", 13, 0, "body"⟩, ⟨"body:25", "7", "3", 6, 2, "body"⟩]
def instr_316_externalRefs : List (String × String × Nat) :=
  [("body:2", "West Pakistan Family Courts Act, 1964", 962), ("body:20", "Pakistan Panel Code, 1860", 962), ("body:20", "Pakistan Panel Code, 1860", 962), ("body:22", "West Pakistan Family Courts Act, 1964", 962), ("body:24", "ACT-V-1898", 164)]
def instr_316_defRefs : List (String × String × Nat) :=
  []
def instr_316 : Instr :=
  { code := "ACT-VII-2017",
    title := "Hindu Marriage Act, 2017",
    year := 2017,
    sections := instr_316_sections,
    defs := instr_316_defs,
    internalRefs := instr_316_internalRefs,
    externalRefs := instr_316_externalRefs,
    defRefs := instr_316_defRefs }
theorem instr_316_missing_sec : internalMissingSectionFaults instr_316 = [] := by decide +kernel
theorem instr_316_omitted_sec : internalOmittedSectionFaults instr_316 = [] := by decide +kernel
theorem instr_316_missing_sub : internalMissingSubFaults instr_316 = [("body:14", "12", "1/b/i"), ("body:14", "12", "1/b/ii"), ("body:14", "12", "1/b/iv"), ("body:14", "12", "1/b/vii"), ("body:22", "14", "2")] := by decide +kernel
theorem instr_316_omitted_sub : internalOmittedSubFaults instr_316 = [] := by decide +kernel
theorem instr_316_external : externalFaults statuteIndex statuteIndexTree instr_316 = [("body:2", "West Pakistan Family Courts Act, 1964"), ("body:20", "Pakistan Panel Code, 1860"), ("body:20", "Pakistan Panel Code, 1860"), ("body:22", "West Pakistan Family Courts Act, 1964")] := by decide +kernel
theorem instr_316_defrefs : defRefFaults instr_316 = [] := by decide +kernel
theorem instr_316_dup_secs : duplicateSectionKeys instr_316 = [] := by decide +kernel
theorem instr_316_dup_subs : duplicateSubPaths instr_316 = [("body:11", "2/i"), ("body:11", "2/ii")] := by decide +kernel
theorem instr_316_body_gaps : bodySectionGaps instr_316 = [] := by decide +kernel

-- ACT-XXVIII-1946: Hindu Marriage Disabilities Removal Act, 1946
def instr_317_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩]
def instr_317_defs : List String :=
  []
def instr_317_internalRefs : List InternalRef :=
  []
def instr_317_externalRefs : List (String × String × Nat) :=
  []
def instr_317_defRefs : List (String × String × Nat) :=
  []
def instr_317 : Instr :=
  { code := "ACT-XXVIII-1946",
    title := "Hindu Marriage Disabilities Removal Act, 1946",
    year := 1946,
    sections := instr_317_sections,
    defs := instr_317_defs,
    internalRefs := instr_317_internalRefs,
    externalRefs := instr_317_externalRefs,
    defRefs := instr_317_defRefs }
theorem instr_317_missing_sec : internalMissingSectionFaults instr_317 = [] := by decide +kernel
theorem instr_317_omitted_sec : internalOmittedSectionFaults instr_317 = [] := by decide +kernel
theorem instr_317_missing_sub : internalMissingSubFaults instr_317 = [] := by decide +kernel
theorem instr_317_omitted_sub : internalOmittedSubFaults instr_317 = [] := by decide +kernel
theorem instr_317_external : externalFaults statuteIndex statuteIndexTree instr_317 = [] := by decide +kernel
theorem instr_317_defrefs : defRefFaults instr_317 = [] := by decide +kernel
theorem instr_317_dup_secs : duplicateSectionKeys instr_317 = [] := by decide +kernel
theorem instr_317_dup_subs : duplicateSubPaths instr_317 = [] := by decide +kernel
theorem instr_317_body_gaps : bodySectionGaps instr_317 = [] := by decide +kernel

-- ACT-XIX-1946: Hindu Married Women's Right to Separate Residence and Maintenance Act, 1946
def instr_318_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩]
def instr_318_defs : List String :=
  []
def instr_318_internalRefs : List InternalRef :=
  [⟨"body:3", "2", "", 1, 8, "body"⟩]
def instr_318_externalRefs : List (String × String × Nat) :=
  []
def instr_318_defRefs : List (String × String × Nat) :=
  []
def instr_318 : Instr :=
  { code := "ACT-XIX-1946",
    title := "Hindu Married Women's Right to Separate Residence and Maintenance Act, 1946",
    year := 1946,
    sections := instr_318_sections,
    defs := instr_318_defs,
    internalRefs := instr_318_internalRefs,
    externalRefs := instr_318_externalRefs,
    defRefs := instr_318_defRefs }
theorem instr_318_missing_sec : internalMissingSectionFaults instr_318 = [] := by decide +kernel
theorem instr_318_omitted_sec : internalOmittedSectionFaults instr_318 = [] := by decide +kernel
theorem instr_318_missing_sub : internalMissingSubFaults instr_318 = [] := by decide +kernel
theorem instr_318_omitted_sub : internalOmittedSubFaults instr_318 = [] := by decide +kernel
theorem instr_318_external : externalFaults statuteIndex statuteIndexTree instr_318 = [] := by decide +kernel
theorem instr_318_defrefs : defRefFaults instr_318 = [] := by decide +kernel
theorem instr_318_dup_secs : duplicateSectionKeys instr_318 = [] := by decide +kernel
theorem instr_318_dup_subs : duplicateSubPaths instr_318 = [] := by decide +kernel
theorem instr_318_body_gaps : bodySectionGaps instr_318 = [] := by decide +kernel

-- ACT-XV-1856: Hindu Widows´ Re-marriage Act, 1856
def instr_319_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩]
def instr_319_defs : List String :=
  []
def instr_319_internalRefs : List InternalRef :=
  []
def instr_319_externalRefs : List (String × String × Nat) :=
  []
def instr_319_defRefs : List (String × String × Nat) :=
  []
def instr_319 : Instr :=
  { code := "ACT-XV-1856",
    title := "Hindu Widows´ Re-marriage Act, 1856",
    year := 1856,
    sections := instr_319_sections,
    defs := instr_319_defs,
    internalRefs := instr_319_internalRefs,
    externalRefs := instr_319_externalRefs,
    defRefs := instr_319_defRefs }
theorem instr_319_missing_sec : internalMissingSectionFaults instr_319 = [] := by decide +kernel
theorem instr_319_omitted_sec : internalOmittedSectionFaults instr_319 = [] := by decide +kernel
theorem instr_319_missing_sub : internalMissingSubFaults instr_319 = [] := by decide +kernel
theorem instr_319_omitted_sub : internalOmittedSubFaults instr_319 = [] := by decide +kernel
theorem instr_319_external : externalFaults statuteIndex statuteIndexTree instr_319 = [] := by decide +kernel
theorem instr_319_defrefs : defRefFaults instr_319 = [] := by decide +kernel
theorem instr_319_dup_secs : duplicateSectionKeys instr_319 = [] := by decide +kernel
theorem instr_319_dup_subs : duplicateSubPaths instr_319 = [] := by decide +kernel
theorem instr_319_body_gaps : bodySectionGaps instr_319 = [] := by decide +kernel

-- ACT-XVIII-1937: Hindu Women s Rights to Property Act, 1937
def instr_320_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩]
def instr_320_defs : List String :=
  []
def instr_320_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 5, "body"⟩, ⟨"body:3", "3", "3", 2, 3, "body"⟩, ⟨"body:3", "3", "3", 2, 3, "body"⟩]
def instr_320_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XXXIX-1925", 630)]
def instr_320_defRefs : List (String × String × Nat) :=
  []
def instr_320 : Instr :=
  { code := "ACT-XVIII-1937",
    title := "Hindu Women s Rights to Property Act, 1937",
    year := 1937,
    sections := instr_320_sections,
    defs := instr_320_defs,
    internalRefs := instr_320_internalRefs,
    externalRefs := instr_320_externalRefs,
    defRefs := instr_320_defRefs }
theorem instr_320_missing_sec : internalMissingSectionFaults instr_320 = [] := by decide +kernel
theorem instr_320_omitted_sec : internalOmittedSectionFaults instr_320 = [] := by decide +kernel
theorem instr_320_missing_sub : internalMissingSubFaults instr_320 = [] := by decide +kernel
theorem instr_320_omitted_sub : internalOmittedSubFaults instr_320 = [] := by decide +kernel
theorem instr_320_external : externalFaults statuteIndex statuteIndexTree instr_320 = [] := by decide +kernel
theorem instr_320_defrefs : defRefFaults instr_320 = [] := by decide +kernel
theorem instr_320_dup_secs : duplicateSectionKeys instr_320 = [] := by decide +kernel
theorem instr_320_dup_subs : duplicateSubPaths instr_320 = [] := by decide +kernel
theorem instr_320_body_gaps : bodySectionGaps instr_320 = [] := by decide +kernel

-- ACT-XXV-2018: House Building Finance Corporation (Repeal) Act, 2018 (Act No_XXV of 2018)
def instr_321_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩]
def instr_321_defs : List String :=
  []
def instr_321_internalRefs : List InternalRef :=
  []
def instr_321_externalRefs : List (String × String × Nat) :=
  [("body:2", "House Building Finance Corporation (Repeal) Act, 1952", 962)]
def instr_321_defRefs : List (String × String × Nat) :=
  []
def instr_321 : Instr :=
  { code := "ACT-XXV-2018",
    title := "House Building Finance Corporation (Repeal) Act, 2018 (Act No_XXV of 2018)",
    year := 2018,
    sections := instr_321_sections,
    defs := instr_321_defs,
    internalRefs := instr_321_internalRefs,
    externalRefs := instr_321_externalRefs,
    defRefs := instr_321_defRefs }
theorem instr_321_missing_sec : internalMissingSectionFaults instr_321 = [] := by decide +kernel
theorem instr_321_omitted_sec : internalOmittedSectionFaults instr_321 = [] := by decide +kernel
theorem instr_321_missing_sub : internalMissingSubFaults instr_321 = [] := by decide +kernel
theorem instr_321_omitted_sub : internalOmittedSubFaults instr_321 = [] := by decide +kernel
theorem instr_321_external : externalFaults statuteIndex statuteIndexTree instr_321 = [("body:2", "House Building Finance Corporation (Repeal) Act, 1952")] := by decide +kernel
theorem instr_321_defrefs : defRefFaults instr_321 = [] := by decide +kernel
theorem instr_321_dup_secs : duplicateSectionKeys instr_321 = [] := by decide +kernel
theorem instr_321_dup_subs : duplicateSubPaths instr_321 = [] := by decide +kernel
theorem instr_321_body_gaps : bodySectionGaps instr_321 = [] := by decide +kernel

-- ACT-XXXI-2021: Hyderabad Institute for Technology and Management Sciences Act, 2021
def instr_322_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Chamber", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:employees", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:quality assurance", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:Rector", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:Review Committee", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:Teachers", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/xiv", .inForce⟩, ⟨"2/xv", .inForce⟩, ⟨"2/xvi", .inForce⟩, ⟨"2/xvii", .inForce⟩, ⟨"2/xviii", .inForce⟩, ⟨"2/xix", .inForce⟩, ⟨"2/xx", .inForce⟩, ⟨"2/xxi", .inForce⟩, ⟨"2/xxii", .inForce⟩, ⟨"2/xxiii", .inForce⟩, ⟨"2/xxiv", .inForce⟩, ⟨"2/xxv", .inForce⟩, ⟨"2/xxvi", .inForce⟩, ⟨"2/xxvii", .inForce⟩, ⟨"2/xxviii", .inForce⟩, ⟨"2/xxix", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/m/i", .inForce⟩, ⟨"2/m/ii", .inForce⟩, ⟨"2/m/iii", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_322_sections_1 : List Section :=
  [⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"sch1", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩]⟩,
   ⟨"sch1", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩]
def instr_322_sections : List Section :=
  instr_322_sections_0 ++ (instr_322_sections_1)
def instr_322_defs : List String :=
  ["Academic Council", "Authority", "Board", "Chamber", "Chancellor", "Commission", "Dean", "Department", "Director", "employees", "Faculty", "Government", "Institute", "prescribed", "quality assurance", "Rector", "Review Committee", "Schedule", "Search Committee", "Rules", "Teachers"]
def instr_322_internalRefs : List InternalRef :=
  [⟨"body:2", "19", "", 18, 19, "body"⟩, ⟨"body:2", "8", "", 7, 8, "body"⟩, ⟨"body:2", "13", "", 12, 7, "body"⟩, ⟨"body:8", "19", "2", 18, 8, "body"⟩, ⟨"body:8", "13", "2", 12, 1, "body"⟩, ⟨"body:8", "20", "", 19, 20, "body"⟩, ⟨"body:9", "8", "5", 7, 4, "body"⟩, ⟨"body:17", "2", "xvi", 1, 29, "body"⟩, ⟨"body:17", "7", "", 6, 10, "body"⟩, ⟨"body:17", "21", "", 20, 14, "body"⟩, ⟨"body:17", "17", "3/a", 16, 3, "body"⟩, ⟨"body:17", "17", "3/a", 16, 3, "body"⟩, ⟨"body:19", "19", "1/h", 18, 7, "body"⟩, ⟨"body:19", "19", "1/i", 18, 19, "body"⟩, ⟨"body:19", "19", "1/g", 18, 6, "body"⟩, ⟨"body:25", "6", "1", 5, 0, "body"⟩, ⟨"body:37", "24", "", 23, 16, "body"⟩, ⟨"body:37", "25", "", 24, 12, "body"⟩, ⟨"body:37", "19", "3", 18, 10, "body"⟩]
def instr_322_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:3", "ORD-LIII-2002", 717), ("body:31", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:32", "ACT-XIX-1925", 359)]
def instr_322_defRefs : List (String × String × Nat) :=
  []
def instr_322 : Instr :=
  { code := "ACT-XXXI-2021",
    title := "Hyderabad Institute for Technology and Management Sciences Act, 2021",
    year := 2021,
    sections := instr_322_sections,
    defs := instr_322_defs,
    internalRefs := instr_322_internalRefs,
    externalRefs := instr_322_externalRefs,
    defRefs := instr_322_defRefs }
theorem instr_322_missing_sec : internalMissingSectionFaults instr_322 = [] := by decide +kernel
theorem instr_322_omitted_sec : internalOmittedSectionFaults instr_322 = [] := by decide +kernel
theorem instr_322_missing_sub : internalMissingSubFaults instr_322 = [("body:19", "19", "1/i")] := by decide +kernel
theorem instr_322_omitted_sub : internalOmittedSubFaults instr_322 = [] := by decide +kernel
theorem instr_322_external : externalFaults statuteIndex statuteIndexTree instr_322 = [("body:31", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_322_defrefs : defRefFaults instr_322 = [] := by decide +kernel
theorem instr_322_dup_secs : duplicateSectionKeys instr_322 = [] := by decide +kernel
def instr_322_dup_subs_expected_0 : List (String × String) := [("body:14", "3/e")]
theorem instr_322_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_322_sections_0, [], [], [], []⟩ = instr_322_dup_subs_expected_0 := by decide +kernel
def instr_322_dup_subs_expected_1 : List (String × String) := []
theorem instr_322_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_322_sections_1, [], [], [], []⟩ = instr_322_dup_subs_expected_1 := by decide +kernel
theorem instr_322_dup_subs : duplicateSubPaths instr_322 = instr_322_dup_subs_expected_0 ++ (instr_322_dup_subs_expected_1) := ((splitDupSub instr_322_sections_0 (instr_322_sections_1)).trans (appEq instr_322_dup_subs_0 instr_322_dup_subs_1))
theorem instr_322_body_gaps : bodySectionGaps instr_322 = [] := by decide +kernel

-- ACT-I-2006: Hydrocarbon Development Institute of Pakistan Act,2006
def instr_323_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board of Governors", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Director-General", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:former Institute", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩]
def instr_323_defs : List String :=
  ["Board of Governors", "Chairman", "Director-General", "former Institute", "Institute", "prescribed", "regulations", "rules"]
def instr_323_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 4, "body"⟩, ⟨"body:3", "20", "", 19, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:10", "9", "a", 8, 0, "body"⟩, ⟨"body:10", "9", "b", 8, 1, "body"⟩, ⟨"body:10", "9", "c", 8, 2, "body"⟩, ⟨"body:10", "9", "d", 8, 3, "body"⟩, ⟨"body:10", "9", "e", 8, 4, "body"⟩, ⟨"body:10", "9", "g", 8, 6, "body"⟩, ⟨"body:10", "9", "h", 8, 7, "body"⟩, ⟨"body:10", "9", "f", 8, 5, "body"⟩]
def instr_323_externalRefs : List (String × String × Nat) :=
  [("body:17", "Industrial Relations Ordinance, 2002", 962), ("body:21", "ACT-LXX-1973", 150)]
def instr_323_defRefs : List (String × String × Nat) :=
  []
def instr_323 : Instr :=
  { code := "ACT-I-2006",
    title := "Hydrocarbon Development Institute of Pakistan Act,2006",
    year := 2006,
    sections := instr_323_sections,
    defs := instr_323_defs,
    internalRefs := instr_323_internalRefs,
    externalRefs := instr_323_externalRefs,
    defRefs := instr_323_defRefs }
theorem instr_323_missing_sec : internalMissingSectionFaults instr_323 = [] := by decide +kernel
theorem instr_323_omitted_sec : internalOmittedSectionFaults instr_323 = [] := by decide +kernel
theorem instr_323_missing_sub : internalMissingSubFaults instr_323 = [] := by decide +kernel
theorem instr_323_omitted_sub : internalOmittedSubFaults instr_323 = [] := by decide +kernel
theorem instr_323_external : externalFaults statuteIndex statuteIndexTree instr_323 = [("body:17", "Industrial Relations Ordinance, 2002")] := by decide +kernel
theorem instr_323_defrefs : defRefFaults instr_323 = [] := by decide +kernel
theorem instr_323_dup_secs : duplicateSectionKeys instr_323 = [] := by decide +kernel
theorem instr_323_dup_subs : duplicateSubPaths instr_323 = [] := by decide +kernel
theorem instr_323_body_gaps : bodySectionGaps instr_323 = [] := by decide +kernel

-- ACT-LXV-1973: Hydrogenated Vegetable Oil Industry (Control and Development) Act, 1973
def instr_324_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:bank rate", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:corporation", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:creditor", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:debtor", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:establishment", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:industry", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:managed establishment", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:shareholder", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"m", .inForce⟩]⟩,
   ⟨"body", "3", .omitted, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "6A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "34", .omitted, []⟩,
   ⟨"sch1", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, [⟨"a", .inForce⟩, ⟨"def:Break-up Value", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Market Value", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Net Worth Value", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Times Value", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Net Profits", .inForce⟩]⟩]
def instr_324_defs : List String :=
  ["bank rate", "Board", "corporation", "creditor", "debtor", "establishment", "industry", "managed establishment", "shareholder", "person", "Break-up Value", "Market Value", "Net Worth Value", "Times Value", "Net Profits"]
def instr_324_internalRefs : List InternalRef :=
  [⟨"body:2", "7", "", 8, 4, "body"⟩, ⟨"body:2", "13", "", 14, 5, "body"⟩, ⟨"body:2", "6", "", 6, 9, "body"⟩, ⟨"body:5", "31", "", 32, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5A", "5", "", 4, 11, "body"⟩, ⟨"body:5A", "5A", "1", 5, 0, "body"⟩, ⟨"body:5A", "5A", "4", 5, 5, "body"⟩, ⟨"body:5A", "5A", "2", 5, 1, "body"⟩, ⟨"body:5A", "5A", "1", 5, 0, "body"⟩, ⟨"body:5A", "5A", "2", 5, 1, "body"⟩, ⟨"body:5A", "5A", "3", 5, 4, "body"⟩, ⟨"body:5A", "5A", "2", 5, 1, "body"⟩, ⟨"body:5A", "5A", "3", 5, 4, "body"⟩, ⟨"body:5A", "5A", "4", 5, 5, "body"⟩, ⟨"body:6", "5", "", 4, 11, "body"⟩, ⟨"body:6A", "5", "", 4, 11, "body"⟩, ⟨"body:6A", "13", "3", 14, 2, "body"⟩, ⟨"body:6A", "6", "1", 6, 0, "body"⟩, ⟨"body:6A", "6A", "1", 7, 0, "body"⟩, ⟨"body:6A", "6A", "1", 7, 0, "body"⟩, ⟨"body:6A", "6A", "3", 7, 2, "body"⟩, ⟨"body:7", "7", "1", 8, 0, "body"⟩, ⟨"body:8", "8", "1", 9, 0, "body"⟩, ⟨"body:9", "9", "2", 10, 1, "body"⟩, ⟨"body:12", "9", "2", 10, 1, "body"⟩, ⟨"body:13", "5", "", 4, 11, "body"⟩, ⟨"body:13", "5", "", 4, 11, "body"⟩, ⟨"body:14", "5", "", 4, 11, "body"⟩, ⟨"body:15", "26", "", 27, 2, "body"⟩, ⟨"body:19", "19", "1", 20, 0, "body"⟩, ⟨"body:19", "19", "2", 20, 1, "body"⟩, ⟨"body:22", "13", "", 14, 5, "body"⟩, ⟨"body:22", "13", "", 14, 5, "body"⟩, ⟨"body:22", "22", "1", 23, 0, "body"⟩, ⟨"body:23", "13", "", 14, 5, "body"⟩, ⟨"body:23", "20", "", 21, 1, "body"⟩, ⟨"body:24", "13", "", 14, 5, "body"⟩, ⟨"body:24", "24", "1", 25, 0, "body"⟩, ⟨"body:25", "13", "", 14, 5, "body"⟩, ⟨"body:25", "22", "", 23, 5, "body"⟩, ⟨"body:25", "13", "", 14, 5, "body"⟩, ⟨"body:25", "25", "2", 26, 1, "body"⟩, ⟨"body:25", "25", "1", 26, 0, "body"⟩, ⟨"body:26", "26", "1", 27, 0, "body"⟩, ⟨"body:29", "17", "", 18, 0, "body"⟩, ⟨"body:29", "24", "", 25, 4, "body"⟩, ⟨"body:32", "25", "", 26, 4, "body"⟩]
def instr_324_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIII-1956", 617), ("body:2", "Companies Act, 1913", 962), ("body:4", "Companies Act, 1913", 962), ("body:4", "Companies (Managing Agency and Election of Directors) Order, 1972", 962), ("body:6A", "Companies (Managing Agency and Election of Directors) Order, 1972", 962), ("body:18", "Industrial Development Bank of Pakistan Ordinance, 1961", 962), ("body:18", "Industrial Development Bank of Pakistan Ordinance, 1961", 962), ("body:18", "Industrial Development Bank of Pakistan Ordinance, 1961", 962), ("body:30", "Companies Act, 1913", 962), ("sch1:4", "Companies Act, 1913", 962)]
def instr_324_defRefs : List (String × String × Nat) :=
  []
def instr_324 : Instr :=
  { code := "ACT-LXV-1973",
    title := "Hydrogenated Vegetable Oil Industry (Control and Development) Act, 1973",
    year := 1973,
    sections := instr_324_sections,
    defs := instr_324_defs,
    internalRefs := instr_324_internalRefs,
    externalRefs := instr_324_externalRefs,
    defRefs := instr_324_defRefs }
theorem instr_324_missing_sec : internalMissingSectionFaults instr_324 = [] := by decide +kernel
theorem instr_324_omitted_sec : internalOmittedSectionFaults instr_324 = [] := by decide +kernel
theorem instr_324_missing_sub : internalMissingSubFaults instr_324 = [] := by decide +kernel
theorem instr_324_omitted_sub : internalOmittedSubFaults instr_324 = [] := by decide +kernel
theorem instr_324_external : externalFaults statuteIndex statuteIndexTree instr_324 = [("body:2", "Companies Act, 1913"), ("body:4", "Companies Act, 1913"), ("body:4", "Companies (Managing Agency and Election of Directors) Order, 1972"), ("body:6A", "Companies (Managing Agency and Election of Directors) Order, 1972"), ("body:18", "Industrial Development Bank of Pakistan Ordinance, 1961"), ("body:18", "Industrial Development Bank of Pakistan Ordinance, 1961"), ("body:18", "Industrial Development Bank of Pakistan Ordinance, 1961"), ("body:30", "Companies Act, 1913"), ("sch1:4", "Companies Act, 1913")] := by decide +kernel
theorem instr_324_defrefs : defRefFaults instr_324 = [] := by decide +kernel
theorem instr_324_dup_secs : duplicateSectionKeys instr_324 = [] := by decide +kernel
theorem instr_324_dup_subs : duplicateSubPaths instr_324 = [("body:2", "d"), ("body:5", "1/a"), ("body:5", "1/b")] := by decide +kernel
theorem instr_324_body_gaps : bodySectionGaps instr_324 = [] := by decide +kernel

-- ACT-XVIII-2021: Ibadat International University, Islamabad Act, 2021
def instr_325_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:Academic Council", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"def:Advisor", .inForce⟩, ⟨"def:Board of Directors", .inForce⟩, ⟨"def:Board of Governors", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"def:College", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"def:Controller", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"def:Executive Committee", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"def:Officer", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"def:Patron", .inForce⟩, ⟨"def:Pro-Rector", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"def:Representation Committees", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"def:Rector", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"def:Sponsoring Body", .inForce⟩, ⟨"def:Teachers", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"def:University Teacher", .inForce⟩, ⟨"def:Vice Chairman", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/j", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"1/b/viii", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_325_sections_1 : List Section :=
  [⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/n/i", .inForce⟩, ⟨"2/n/ii", .inForce⟩, ⟨"2/n/iii", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, []⟩]
def instr_325_sections : List Section :=
  instr_325_sections_0 ++ (instr_325_sections_1)
def instr_325_defs : List String :=
  ["Academic Council", "Authority", "Advisor", "Board of Directors", "Board of Governors", "Chairman", "Chairperson", "College", "Commission", "Controller", "Dean", "Department", "Director", "Executive Committee", "Faculty", "Government", "Officer", "Prescribed", "Patron", "Pro-Rector", "Principal", "Representation Committees", "Review Panel", "Rector", "Registrar", "Schedule", "Search Committee", "Rules", "Sponsoring Body", "Teachers", "University", "University Teacher", "Vice Chairman"]
def instr_325_internalRefs : List InternalRef :=
  [⟨"body:2", "23", "", 22, 1, "body"⟩, ⟨"body:2", "31", "", 30, 14, "body"⟩, ⟨"body:2", "12", "", 11, 8, "body"⟩, ⟨"body:2", "14", "", 13, 18, "body"⟩, ⟨"body:3", "23", "", 22, 1, "body"⟩, ⟨"body:11", "18", "", 17, 14, "body"⟩, ⟨"body:25", "31", "", 30, 14, "body"⟩, ⟨"body:25", "25", "1", 24, 0, "body"⟩, ⟨"body:25", "25", "1/h", 24, 9, "body"⟩, ⟨"body:25", "25", "1/i", 24, 10, "body"⟩, ⟨"body:25", "25", "1/j", 24, 11, "body"⟩, ⟨"body:25", "25", "1/h", 24, 9, "body"⟩, ⟨"body:25", "25", "1/i", 24, 10, "body"⟩, ⟨"body:26", "35", "", 34, 18, "body"⟩, ⟨"body:26", "36", "", 35, 13, "body"⟩, ⟨"body:28", "31", "", 30, 14, "body"⟩, ⟨"body:28", "28", "1/e", 27, 5, "body"⟩, ⟨"body:30", "31", "", 30, 14, "body"⟩, ⟨"body:32", "25", "", 24, 25, "body"⟩, ⟨"body:32", "28", "", 27, 14, "body"⟩, ⟨"body:32", "29", "", 28, 23, "body"⟩, ⟨"body:35", "35", "1/a", 34, 1, "body"⟩, ⟨"body:35", "35", "1/l", 34, 12, "body"⟩, ⟨"body:36", "7", "1", 6, 0, "body"⟩]
def instr_325_externalRefs : List (String × String × Nat) :=
  [("body:2", "Liability Partnership Act, 2017", 962), ("body:2", "ORD-LIII-2002", 717), ("body:3", "ORD-LIII-2002", 717), ("body:29", "ACT-II-1882", 23)]
def instr_325_defRefs : List (String × String × Nat) :=
  []
def instr_325 : Instr :=
  { code := "ACT-XVIII-2021",
    title := "Ibadat International University, Islamabad Act, 2021",
    year := 2021,
    sections := instr_325_sections,
    defs := instr_325_defs,
    internalRefs := instr_325_internalRefs,
    externalRefs := instr_325_externalRefs,
    defRefs := instr_325_defRefs }
theorem instr_325_missing_sec : internalMissingSectionFaults instr_325 = [] := by decide +kernel
theorem instr_325_omitted_sec : internalOmittedSectionFaults instr_325 = [] := by decide +kernel
theorem instr_325_missing_sub : internalMissingSubFaults instr_325 = [] := by decide +kernel
theorem instr_325_omitted_sub : internalOmittedSubFaults instr_325 = [] := by decide +kernel
theorem instr_325_external : externalFaults statuteIndex statuteIndexTree instr_325 = [("body:2", "Liability Partnership Act, 2017")] := by decide +kernel
theorem instr_325_defrefs : defRefFaults instr_325 = [] := by decide +kernel
theorem instr_325_dup_secs : duplicateSectionKeys instr_325 = [] := by decide +kernel
def instr_325_dup_subs_expected_0 : List (String × String) := [("body:20", "2")]
theorem instr_325_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_325_sections_0, [], [], [], []⟩ = instr_325_dup_subs_expected_0 := by decide +kernel
def instr_325_dup_subs_expected_1 : List (String × String) := [("body:33", "b")]
theorem instr_325_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_325_sections_1, [], [], [], []⟩ = instr_325_dup_subs_expected_1 := by decide +kernel
theorem instr_325_dup_subs : duplicateSubPaths instr_325 = instr_325_dup_subs_expected_0 ++ (instr_325_dup_subs_expected_1) := ((splitDupSub instr_325_sections_0 (instr_325_sections_1)).trans (appEq instr_325_dup_subs_0 instr_325_dup_subs_1))
theorem instr_325_body_gaps : bodySectionGaps instr_325 = [] := by decide +kernel

-- ORD-XLII-2001: ICT (Tax on Services) Ordinance, 2001 (Same as on the official website of FBR dated 30-06-2025)
def instr_326_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2A/a", .inForce⟩, ⟨"2A/d", .inForce⟩, ⟨"2B", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/ii/a", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/ii/b", .inForce⟩, ⟨"1/ii/a", .inForce⟩, ⟨"1/ii/b", .inForce⟩, ⟨"1/ii/c", .inForce⟩, ⟨"1/ii/d", .inForce⟩, ⟨"1/ii/a", .inForce⟩, ⟨"1/ii/b", .inForce⟩, ⟨"1/ii/c", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"a", .inForce⟩]⟩,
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
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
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
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, [⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩]⟩]
def instr_326_defs : List String :=
  []
def instr_326_internalRefs : List InternalRef :=
  [⟨"body:3", "4", "", 3, 0, "body"⟩, ⟨"body:3", "13", "2", 12, 0, "body"⟩, ⟨"body:3", "13", "3", 12, 0, "body"⟩, ⟨"body:3", "13", "6", 12, 0, "body"⟩, ⟨"body:3", "13", "7", 12, 0, "body"⟩, ⟨"body:3", "13", "", 12, 0, "body"⟩, ⟨"body:3", "3", "2", 2, 3, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩]
def instr_326_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-VII-1990", 228), ("body:3", "ACT-VII-1990", 228), ("body:3", "ACT-VII-1990", 228)]
def instr_326_defRefs : List (String × String × Nat) :=
  []
def instr_326 : Instr :=
  { code := "ORD-XLII-2001",
    title := "ICT (Tax on Services) Ordinance, 2001 (Same as on the official website of FBR dated 30-06-2025)",
    year := 2001,
    sections := instr_326_sections,
    defs := instr_326_defs,
    internalRefs := instr_326_internalRefs,
    externalRefs := instr_326_externalRefs,
    defRefs := instr_326_defRefs }
theorem instr_326_missing_sec : internalMissingSectionFaults instr_326 = [] := by decide +kernel
theorem instr_326_omitted_sec : internalOmittedSectionFaults instr_326 = [] := by decide +kernel
theorem instr_326_missing_sub : internalMissingSubFaults instr_326 = [("body:3", "13", "2"), ("body:3", "13", "3"), ("body:3", "13", "6"), ("body:3", "13", "7")] := by decide +kernel
theorem instr_326_omitted_sub : internalOmittedSubFaults instr_326 = [] := by decide +kernel
theorem instr_326_external : externalFaults statuteIndex statuteIndexTree instr_326 = [] := by decide +kernel
theorem instr_326_defrefs : defRefFaults instr_326 = [] := by decide +kernel
theorem instr_326_dup_secs : duplicateSectionKeys instr_326 = [] := by decide +kernel
theorem instr_326_dup_subs : duplicateSubPaths instr_326 = [("body:3", "1"), ("body:3", "1/ii"), ("body:3", "1/ii/a"), ("body:3", "1/ii/b"), ("body:3", "1/ii/a"), ("body:3", "1/ii/b"), ("body:3", "1/ii/c"), ("body:11", "a"), ("body:60", "1/i"), ("body:60", "1/ii")] := by decide +kernel
theorem instr_326_body_gaps : bodySectionGaps instr_326 = [] := by decide +kernel

-- ACT-XXXV-2020: ICT Rights of Persons with Disability Act, 2020
def instr_327_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩]
def instr_327_defs : List String :=
  ["Fund"]
def instr_327_internalRefs : List InternalRef :=
  [⟨"body:2", "32", "", 31, 2, "body"⟩, ⟨"body:2", "28", "", 27, 10, "body"⟩, ⟨"body:10", "10", "3", 9, 2, "body"⟩, ⟨"body:21", "21", "1/i", 20, 9, "body"⟩, ⟨"body:23", "23", "1", 22, 0, "body"⟩, ⟨"body:24", "23", "", 22, 5, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:25", "24", "", 23, 3, "body"⟩, ⟨"body:28", "28", "1", 27, 0, "body"⟩, ⟨"body:32", "32", "1", 31, 0, "body"⟩]
def instr_327_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962), ("body:3", "the Constitution", 962), ("body:8", "ACT-XLV-1860", 399), ("body:16", "ACT-XXXIII-2017", 620), ("body:21", "ORD-XL-1981", 811), ("body:26", "ORD-XL-1981", 811), ("body:28", "ORD-XL-1981", 811), ("body:33", "ORD-XL-1981", 811), ("body:36", "ORD-XL-1981", 811)]
def instr_327_defRefs : List (String × String × Nat) :=
  []
def instr_327 : Instr :=
  { code := "ACT-XXXV-2020",
    title := "ICT Rights of Persons with Disability Act, 2020",
    year := 2020,
    sections := instr_327_sections,
    defs := instr_327_defs,
    internalRefs := instr_327_internalRefs,
    externalRefs := instr_327_externalRefs,
    defRefs := instr_327_defRefs }
theorem instr_327_missing_sec : internalMissingSectionFaults instr_327 = [] := by decide +kernel
theorem instr_327_omitted_sec : internalOmittedSectionFaults instr_327 = [] := by decide +kernel
theorem instr_327_missing_sub : internalMissingSubFaults instr_327 = [] := by decide +kernel
theorem instr_327_omitted_sub : internalOmittedSubFaults instr_327 = [] := by decide +kernel
theorem instr_327_external : externalFaults statuteIndex statuteIndexTree instr_327 = [("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:3", "the Constitution")] := by decide +kernel
theorem instr_327_defrefs : defRefFaults instr_327 = [] := by decide +kernel
theorem instr_327_dup_secs : duplicateSectionKeys instr_327 = [] := by decide +kernel
theorem instr_327_dup_subs : duplicateSubPaths instr_327 = [] := by decide +kernel
theorem instr_327_body_gaps : bodySectionGaps instr_327 = [] := by decide +kernel

-- PK-2020-ICT-RIGHTS-OF-PERSONS-WITH-DISABILITY-ACT-2020: ICT Rights of Persons with Disability Act, 2020.
def instr_328_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩]
def instr_328_defs : List String :=
  ["Fund"]
def instr_328_internalRefs : List InternalRef :=
  [⟨"body:2", "32", "", 31, 2, "body"⟩, ⟨"body:2", "28", "", 27, 10, "body"⟩, ⟨"body:10", "10", "3", 9, 2, "body"⟩, ⟨"body:21", "21", "1/i", 20, 9, "body"⟩, ⟨"body:23", "23", "1", 22, 0, "body"⟩, ⟨"body:24", "23", "", 22, 5, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:25", "24", "", 23, 3, "body"⟩, ⟨"body:28", "28", "1", 27, 0, "body"⟩, ⟨"body:32", "32", "1", 31, 0, "body"⟩]
def instr_328_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962), ("body:3", "the Constitution", 962), ("body:8", "ACT-XLV-1860", 399), ("body:16", "ACT-XXXIII-2017", 620), ("body:21", "ORD-XL-1981", 811), ("body:26", "ORD-XL-1981", 811), ("body:28", "ORD-XL-1981", 811), ("body:33", "ORD-XL-1981", 811), ("body:36", "ORD-XL-1981", 811)]
def instr_328_defRefs : List (String × String × Nat) :=
  []
def instr_328 : Instr :=
  { code := "PK-2020-ICT-RIGHTS-OF-PERSONS-WITH-DISABILITY-ACT-2020",
    title := "ICT Rights of Persons with Disability Act, 2020.",
    year := 2020,
    sections := instr_328_sections,
    defs := instr_328_defs,
    internalRefs := instr_328_internalRefs,
    externalRefs := instr_328_externalRefs,
    defRefs := instr_328_defRefs }
theorem instr_328_missing_sec : internalMissingSectionFaults instr_328 = [] := by decide +kernel
theorem instr_328_omitted_sec : internalOmittedSectionFaults instr_328 = [] := by decide +kernel
theorem instr_328_missing_sub : internalMissingSubFaults instr_328 = [] := by decide +kernel
theorem instr_328_omitted_sub : internalOmittedSubFaults instr_328 = [] := by decide +kernel
theorem instr_328_external : externalFaults statuteIndex statuteIndexTree instr_328 = [("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:3", "the Constitution")] := by decide +kernel
theorem instr_328_defrefs : defRefFaults instr_328 = [] := by decide +kernel
theorem instr_328_dup_secs : duplicateSectionKeys instr_328 = [] := by decide +kernel
theorem instr_328_dup_subs : duplicateSubPaths instr_328 = [] := by decide +kernel
theorem instr_328_body_gaps : bodySectionGaps instr_328 = [] := by decide +kernel

-- ACT-XXXIII-1920: identification of Prisoners Act, 1920
def instr_329_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:measurements", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:police officer", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩]
def instr_329_defs : List String :=
  ["measurements", "police officer", "prescribed"]
def instr_329_internalRefs : List InternalRef :=
  [⟨"body:8", "5", "", 4, 0, "body"⟩, ⟨"body:8", "3", "", 2, 2, "body"⟩]
def instr_329_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:3", "ACT-V-1898", 164), ("body:5", "ACT-V-1898", 164), ("body:6", "ACT-XLV-1860", 399)]
def instr_329_defRefs : List (String × String × Nat) :=
  []
def instr_329 : Instr :=
  { code := "ACT-XXXIII-1920",
    title := "identification of Prisoners Act, 1920",
    year := 1920,
    sections := instr_329_sections,
    defs := instr_329_defs,
    internalRefs := instr_329_internalRefs,
    externalRefs := instr_329_externalRefs,
    defRefs := instr_329_defRefs }
theorem instr_329_missing_sec : internalMissingSectionFaults instr_329 = [] := by decide +kernel
theorem instr_329_omitted_sec : internalOmittedSectionFaults instr_329 = [] := by decide +kernel
theorem instr_329_missing_sub : internalMissingSubFaults instr_329 = [] := by decide +kernel
theorem instr_329_omitted_sub : internalOmittedSubFaults instr_329 = [] := by decide +kernel
theorem instr_329_external : externalFaults statuteIndex statuteIndexTree instr_329 = [] := by decide +kernel
theorem instr_329_defrefs : defRefFaults instr_329 = [] := by decide +kernel
theorem instr_329_dup_secs : duplicateSectionKeys instr_329 = [] := by decide +kernel
theorem instr_329_dup_subs : duplicateSubPaths instr_329 = [] := by decide +kernel
theorem instr_329_body_gaps : bodySectionGaps instr_329 = [] := by decide +kernel

-- ACT-XI-2005: Illegal Dispossession Act, 2005
def instr_330_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:occupier", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:owner", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Property", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8A", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩]
def instr_330_defs : List String :=
  ["Court", "Code", "occupier", "owner", "Property"]
def instr_330_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "3", "", 2, 3, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "3", 6, 2, "body"⟩, ⟨"body:7", "7", "4", 6, 3, "body"⟩, ⟨"body:8", "3", "", 2, 3, "body"⟩, ⟨"body:8", "7", "", 6, 5, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8A", "3", "2", 2, 1, "body"⟩, ⟨"body:8A", "3", "3", 2, 2, "body"⟩]
def instr_330_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:9", "ACT-V-1898", 164)]
def instr_330_defRefs : List (String × String × Nat) :=
  []
def instr_330 : Instr :=
  { code := "ACT-XI-2005",
    title := "Illegal Dispossession Act, 2005",
    year := 2005,
    sections := instr_330_sections,
    defs := instr_330_defs,
    internalRefs := instr_330_internalRefs,
    externalRefs := instr_330_externalRefs,
    defRefs := instr_330_defRefs }
theorem instr_330_missing_sec : internalMissingSectionFaults instr_330 = [] := by decide +kernel
theorem instr_330_omitted_sec : internalOmittedSectionFaults instr_330 = [] := by decide +kernel
theorem instr_330_missing_sub : internalMissingSubFaults instr_330 = [] := by decide +kernel
theorem instr_330_omitted_sub : internalOmittedSubFaults instr_330 = [] := by decide +kernel
theorem instr_330_external : externalFaults statuteIndex statuteIndexTree instr_330 = [] := by decide +kernel
theorem instr_330_defrefs : defRefFaults instr_330 = [] := by decide +kernel
theorem instr_330_dup_secs : duplicateSectionKeys instr_330 = [] := by decide +kernel
theorem instr_330_dup_subs : duplicateSubPaths instr_330 = [] := by decide +kernel
theorem instr_330_body_gaps : bodySectionGaps instr_330 = [] := by decide +kernel

-- ORD-VII-1984: Import of Goods (Development Surcharge) Ordinance, 1984.
def instr_331_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩]
def instr_331_defs : List String :=
  []
def instr_331_internalRefs : List InternalRef :=
  [⟨"body:3", "2", "1", 1, 0, "body"⟩]
def instr_331_externalRefs : List (String × String × Nat) :=
  [("body:2", "Petroleum Products (Development Surcharge) Ordinance, 1961", 962), ("body:3", "ACT-IV-1969", 87)]
def instr_331_defRefs : List (String × String × Nat) :=
  []
def instr_331 : Instr :=
  { code := "ORD-VII-1984",
    title := "Import of Goods (Development Surcharge) Ordinance, 1984.",
    year := 1984,
    sections := instr_331_sections,
    defs := instr_331_defs,
    internalRefs := instr_331_internalRefs,
    externalRefs := instr_331_externalRefs,
    defRefs := instr_331_defRefs }
theorem instr_331_missing_sec : internalMissingSectionFaults instr_331 = [] := by decide +kernel
theorem instr_331_omitted_sec : internalOmittedSectionFaults instr_331 = [] := by decide +kernel
theorem instr_331_missing_sub : internalMissingSubFaults instr_331 = [] := by decide +kernel
theorem instr_331_omitted_sub : internalOmittedSubFaults instr_331 = [] := by decide +kernel
theorem instr_331_external : externalFaults statuteIndex statuteIndexTree instr_331 = [("body:2", "Petroleum Products (Development Surcharge) Ordinance, 1961")] := by decide +kernel
theorem instr_331_defrefs : defRefFaults instr_331 = [] := by decide +kernel
theorem instr_331_dup_secs : duplicateSectionKeys instr_331 = [] := by decide +kernel
theorem instr_331_dup_subs : duplicateSubPaths instr_331 = [] := by decide +kernel
theorem instr_331_body_gaps : bodySectionGaps instr_331 = [] := by decide +kernel

-- ACT-III-1967: Import of Goods (Price Equalization Surcharge) Act, 1967
def instr_332_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:price equalization surcharge", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:shipping period", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:specified goods", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "3A", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "6A", .inForce, []⟩,
   ⟨"body", "7", .omitted, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "9", .inForce, []⟩,
   ⟨"sch1", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch1", "15", .inForce, []⟩,
   ⟨"sch1", "18", .inForce, []⟩,
   ⟨"sch1", "19", .omitted, []⟩,
   ⟨"sch1", "20", .inForce, []⟩]
def instr_332_defs : List String :=
  ["price equalization surcharge", "shipping period", "specified goods"]
def instr_332_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "1", 4, 0, "body"⟩, ⟨"body:2", "3", "", 2, 0, "body"⟩, ⟨"body:4", "4", "2", 4, 1, "body"⟩]
def instr_332_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-XXXIX-1950", 631), ("body:5", "ACT-IV-1969", 87)]
def instr_332_defRefs : List (String × String × Nat) :=
  []
def instr_332 : Instr :=
  { code := "ACT-III-1967",
    title := "Import of Goods (Price Equalization Surcharge) Act, 1967",
    year := 1967,
    sections := instr_332_sections,
    defs := instr_332_defs,
    internalRefs := instr_332_internalRefs,
    externalRefs := instr_332_externalRefs,
    defRefs := instr_332_defRefs }
theorem instr_332_missing_sec : internalMissingSectionFaults instr_332 = [] := by decide +kernel
theorem instr_332_omitted_sec : internalOmittedSectionFaults instr_332 = [] := by decide +kernel
theorem instr_332_missing_sub : internalMissingSubFaults instr_332 = [] := by decide +kernel
theorem instr_332_omitted_sub : internalOmittedSubFaults instr_332 = [] := by decide +kernel
theorem instr_332_external : externalFaults statuteIndex statuteIndexTree instr_332 = [] := by decide +kernel
theorem instr_332_defrefs : defRefFaults instr_332 = [] := by decide +kernel
theorem instr_332_dup_secs : duplicateSectionKeys instr_332 = [] := by decide +kernel
theorem instr_332_dup_subs : duplicateSubPaths instr_332 = [] := by decide +kernel
theorem instr_332_body_gaps : bodySectionGaps instr_332 = [] := by decide +kernel

-- ACT-XXXIX-1950: Imports and Exports (Control) Act, 1950
def instr_333_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Chief Controller", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Collector of Customs", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:export", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "4A", .inForce, []⟩,
   ⟨"body", "4B", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5A", .repealed, []⟩,
   ⟨"body", "5B", .repealed, []⟩,
   ⟨"body", "5C", .repealed, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩]
def instr_333_defs : List String :=
  ["Chief Controller", "Collector of Customs", "export"]
def instr_333_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:5", "3", "3", 2, 3, "body"⟩, ⟨"body:5", "5", "2", 6, 1, "body"⟩, ⟨"body:6", "5", "", 6, 3, "body"⟩]
def instr_333_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1969", 87), ("body:3", "ACT-IV-1969", 87), ("body:4", "Imports and Exports (Control) Act, 1947", 962), ("body:5", "ACT-IV-1969", 87), ("body:6", "ACT-IV-1969", 87)]
def instr_333_defRefs : List (String × String × Nat) :=
  []
def instr_333 : Instr :=
  { code := "ACT-XXXIX-1950",
    title := "Imports and Exports (Control) Act, 1950",
    year := 1950,
    sections := instr_333_sections,
    defs := instr_333_defs,
    internalRefs := instr_333_internalRefs,
    externalRefs := instr_333_externalRefs,
    defRefs := instr_333_defRefs }
theorem instr_333_missing_sec : internalMissingSectionFaults instr_333 = [] := by decide +kernel
theorem instr_333_omitted_sec : internalOmittedSectionFaults instr_333 = [] := by decide +kernel
theorem instr_333_missing_sub : internalMissingSubFaults instr_333 = [] := by decide +kernel
theorem instr_333_omitted_sub : internalOmittedSubFaults instr_333 = [] := by decide +kernel
theorem instr_333_external : externalFaults statuteIndex statuteIndexTree instr_333 = [("body:4", "Imports and Exports (Control) Act, 1947")] := by decide +kernel
theorem instr_333_defrefs : defRefFaults instr_333 = [] := by decide +kernel
theorem instr_333_dup_secs : duplicateSectionKeys instr_333 = [] := by decide +kernel
theorem instr_333_dup_subs : duplicateSubPaths instr_333 = [] := by decide +kernel
theorem instr_333_body_gaps : bodySectionGaps instr_333 = [] := by decide +kernel

end PkLaw.Gen
