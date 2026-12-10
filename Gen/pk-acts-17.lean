-- shard-weight: 79721 heavy=false
-- Generated shard pk-acts-17 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-XXXV-1973, ACT-XII-1855, ORD-XXII-1977, ACT-III-1898, ACT-VI-2020, PO-10-1972, ACT-XVII-1927, ACT-XVIII-1965, ACT-IX-1908, ACT-XV-2017, ORD-CIII-2002, ORD-XXVII-1985, ACT-XLII-1973, ACT-IX-1914, ACT-I-1919, ACT-XVIII-1921, ACT-IX-1875, ACT-LXIV-1975, ORD-II-1979, ACT-V-1938, ACT-V-2018, ACT-X-1994, ORD-LXXXIX-2002, ORD-III-1999, ORD-II-2000, ACT-II-1892, ACT-III-1874, ACT-VI-1989, ACT-XXXI-2023, ACT-II-1889, ORD-XXVI-1982, ORD-XIII-1961, ACT-XVI-1992, ORD-IV-1960, ACT-XXXIV-2020, ACT-XX-2023, ACT-XXVII-1974, ACT-XIX-1976, ACT-XLII-2016, ORD-IX-1963, ORD-VIII-2001, ACT-IV-1889, ACT-XI-1855, ACT-I-1889, ORD-LV-2001, ORD-XVII-1962, ACT-IV-1923, ACT-XIX-1941, ORD-XX-1969, ORD-XXXIX-1961, ORD-XXXI-1980, ORD-XLIII-1979, ORD-V-1942, ACT-IV-1939, ACT-VI-1942, ACT-XI-1881, ORD-VIII-1961, ACT-XLII-1923, ACT-VI-1913, ACT-XXII-2020, ACT-VII-2013, ORD-XVIII-1999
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

-- ACT-XXXV-1973: Legal Practitioners and Bar Councils Act, 1973
def instr_424_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "1A", .inForce, []⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:advocate", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Bar Council", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:common roll", .inForce⟩, ⟨"cc", .omitted⟩, ⟨"d", .inForce⟩, ⟨"da", .inForce⟩, ⟨"def:Islamabad Bar Council", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:legal practitioner", .inForce⟩, ⟨"ee", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Pakistan Bar Council", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Provincial Bar Council", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:revenue office", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:roll", .inForce⟩, ⟨"kk", .inForce⟩, ⟨"def:roll of group of districts", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:subordinate court", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:tout", .inForce⟩, ⟨"m/i", .inForce⟩, ⟨"m/ii", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"o/i", .inForce⟩, ⟨"o/ii", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .omitted⟩, ⟨"6/expl", .inForce⟩]⟩,
   ⟨"body", "5A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "5B", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "5C", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/aa", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .omitted⟩]⟩,
   ⟨"body", "11A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "11B", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "11C", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/l/la", .inForce⟩, ⟨"1/l/lb", .inForce⟩, ⟨"1/lc", .inForce⟩, ⟨"1/ld", .inForce⟩, ⟨"1/le", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/cc", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .omitted⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "28A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩]
def instr_424_sections_1 : List Section :=
  [⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39A", .inForce, []⟩,
   ⟨"body", "39B", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "39C", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .omitted⟩, ⟨"3", .inForce⟩, ⟨"4", .omitted⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "46A", .omitted, []⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"l/la", .inForce⟩, ⟨"l/lb", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩, ⟨"u", .inForce⟩, ⟨"v", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"ma", .inForce⟩, ⟨"n", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/expl", .inForce⟩, ⟨"7", .omitted⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "59A", .omitted, []⟩,
   ⟨"body", "59B", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"2/c/iii", .inForce⟩, ⟨"2/c/iv", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "64", .omitted, []⟩,
   ⟨"body", "65", .omitted, []⟩,
   ⟨"body", "66", .omitted, []⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "69", .omitted, []⟩]
def instr_424_sections : List Section :=
  instr_424_sections_0 ++ (instr_424_sections_1)
def instr_424_defs : List String :=
  ["advocate", "Bar Council", "common roll", "Islamabad Bar Council", "legal practitioner", "Pakistan Bar Council", "prescribed", "Provincial Bar Council", "revenue office", "roll", "roll of group of districts", "subordinate court", "tout"]
def instr_424_internalRefs : List InternalRef :=
  [⟨"body:2", "11", "", 14, 6, "body"⟩, ⟨"body:5", "5", "2/a", 5, 4, "body"⟩, ⟨"body:5", "5", "2", 5, 3, "body"⟩, ⟨"body:5B", "55", "a", 66, 0, "body"⟩, ⟨"body:5C", "5B", "", 7, 7, "body"⟩, ⟨"body:6", "6", "8", 9, 8, "body"⟩, ⟨"body:6", "6", "6", 9, 6, "body"⟩, ⟨"body:6", "6", "7", 9, 7, "body"⟩, ⟨"body:11C", "11B", "", 16, 5, "body"⟩, ⟨"body:12", "12", "7", 18, 7, "body"⟩, ⟨"body:12", "12", "5", 18, 5, "body"⟩, ⟨"body:12", "12", "6", 18, 6, "body"⟩, ⟨"body:12", "12", "2", 18, 2, "body"⟩, ⟨"body:14", "11", "", 14, 6, "body"⟩, ⟨"body:16", "11", "", 14, 6, "body"⟩, ⟨"body:17", "17", "2", 23, 1, "body"⟩, ⟨"body:17", "17", "2", 23, 1, "body"⟩, ⟨"body:25", "24", "", 30, 4, "body"⟩, ⟨"body:27", "27", "a", 33, 0, "body"⟩, ⟨"body:27", "27", "b", 33, 1, "body"⟩, ⟨"body:31", "31", "2", 38, 1, "body"⟩, ⟨"body:34", "17", "2", 23, 1, "body"⟩, ⟨"body:34", "25", "1/a", 31, 1, "body"⟩, ⟨"body:34", "24", "", 30, 4, "body"⟩, ⟨"body:34", "23", "a", 29, 0, "body"⟩, ⟨"body:34", "34", "1", 41, 0, "body"⟩, ⟨"body:34", "34", "1/c", 41, 3, "body"⟩, ⟨"body:35", "23", "a", 29, 0, "body"⟩, ⟨"body:35", "24", "1/a", 30, 1, "body"⟩, ⟨"body:35", "25", "1/a", 31, 1, "body"⟩, ⟨"body:35", "35", "1/b", 42, 2, "body"⟩, ⟨"body:37", "23", "", 29, 0, "body"⟩, ⟨"body:37", "24", "", 30, 4, "body"⟩, ⟨"body:37", "25", "", 31, 4, "body"⟩, ⟨"body:39", "35", "", 42, 5, "body"⟩, ⟨"body:39A", "28A", "", 35, 3, "body"⟩, ⟨"body:39B", "39A", "", 47, 0, "body"⟩, ⟨"body:39B", "58", "", 69, 2, "body"⟩, ⟨"body:39C", "39A", "", 47, 0, "body"⟩, ⟨"body:39C", "39B", "", 48, 2, "body"⟩, ⟨"body:40", "40", "1", 50, 0, "body"⟩, ⟨"body:41", "41", "2", 51, 1, "body"⟩, ⟨"body:41", "41", "2", 51, 1, "body"⟩, ⟨"body:41", "41", "4", 51, 5, "body"⟩, ⟨"body:43", "41", "", 51, 9, "body"⟩, ⟨"body:43", "41", "", 51, 9, "body"⟩, ⟨"body:43", "43", "5", 53, 4, "body"⟩, ⟨"body:44", "44", "1", 54, 0, "body"⟩, ⟨"body:44", "44", "2", 54, 2, "body"⟩, ⟨"body:44", "44", "1", 54, 0, "body"⟩, ⟨"body:46", "43", "", 53, 8, "body"⟩, ⟨"body:46", "43", "", 53, 8, "body"⟩, ⟨"body:47", "43", "", 53, 8, "body"⟩, ⟨"body:48", "46", "3", 56, 2, "body"⟩, ⟨"body:48", "47", "2", 58, 1, "body"⟩, ⟨"body:50", "47", "", 58, 2, "body"⟩, ⟨"body:50", "48", "", 59, 0, "body"⟩, ⟨"body:51", "45", "", 55, 10, "body"⟩, ⟨"body:54", "41", "2", 51, 1, "body"⟩, ⟨"body:54", "41", "", 51, 9, "body"⟩, ⟨"body:54", "41", "", 51, 9, "body"⟩, ⟨"body:54", "54", "1", 65, 0, "body"⟩, ⟨"body:54", "54", "1", 65, 0, "body"⟩, ⟨"body:54", "54", "1", 65, 0, "body"⟩, ⟨"body:55", "55", "r", 66, 19, "body"⟩, ⟨"body:55", "55", "a", 66, 0, "body"⟩, ⟨"body:55", "55", "b", 66, 1, "body"⟩, ⟨"body:55", "55", "c", 66, 2, "body"⟩, ⟨"body:59", "59", "3", 70, 3, "body"⟩, ⟨"body:59", "59", "1", 70, 0, "body"⟩, ⟨"body:59", "59", "2", 70, 2, "body"⟩, ⟨"body:59", "59", "5", 70, 6, "body"⟩, ⟨"body:59", "59", "6", 70, 7, "body"⟩, ⟨"body:61", "34", "4", 41, 7, "body"⟩, ⟨"body:61", "61", "1", 74, 0, "body"⟩, ⟨"body:61", "61", "2/b", 74, 3, "body"⟩, ⟨"body:61", "61", "2/d", 74, 5, "body"⟩, ⟨"body:61", "61", "2/d", 74, 5, "body"⟩, ⟨"body:62", "34", "4", 41, 7, "body"⟩, ⟨"body:62", "62", "2/a", 75, 2, "body"⟩]
def instr_424_externalRefs : List (String × String × Nat) :=
  [("body:13", "ACT-IX-1908", 106), ("body:13", "ACT-IX-1908", 106), ("body:18", "ORD-X-1961", 775), ("body:26", "Government of India Act, 1935", 962), ("body:26", "Government of India Act, 1935", 962), ("body:45", "ACT-V-1908", 165), ("body:45", "ACT-XLV-1860", 399), ("body:45", "ACT-XLV-1860", 399), ("body:45", "ACT-V-1898", 164), ("body:45", "ACT-V-1898", 164), ("body:49", "ACT-IX-1908", 106), ("body:49", "ACT-IX-1908", 106), ("body:63", "Province of West Pakistan (Dissolution) Order, 1970", 962), ("body:63", "Legal Practitioners and Bar Councils Act, 1965", 962), ("body:68", "Legal Practitioners Act, 1879", 962)]
def instr_424_defRefs : List (String × String × Nat) :=
  []
def instr_424 : Instr :=
  { code := "ACT-XXXV-1973",
    title := "Legal Practitioners and Bar Councils Act, 1973",
    year := 1973,
    sections := instr_424_sections,
    defs := instr_424_defs,
    internalRefs := instr_424_internalRefs,
    externalRefs := instr_424_externalRefs,
    defRefs := instr_424_defRefs }
theorem instr_424_missing_sec : internalMissingSectionFaults instr_424 = [] := by decide +kernel
theorem instr_424_omitted_sec : internalOmittedSectionFaults instr_424 = [] := by decide +kernel
theorem instr_424_missing_sub : internalMissingSubFaults instr_424 = [("body:34", "23", "a"), ("body:35", "23", "a")] := by decide +kernel
theorem instr_424_omitted_sub : internalOmittedSubFaults instr_424 = [] := by decide +kernel
theorem instr_424_external : externalFaults statuteIndex statuteIndexTree instr_424 = [("body:26", "Government of India Act, 1935"), ("body:26", "Government of India Act, 1935"), ("body:63", "Province of West Pakistan (Dissolution) Order, 1970"), ("body:63", "Legal Practitioners and Bar Councils Act, 1965"), ("body:68", "Legal Practitioners Act, 1879")] := by decide +kernel
theorem instr_424_defrefs : defRefFaults instr_424 = [] := by decide +kernel
theorem instr_424_dup_secs : duplicateSectionKeys instr_424 = [] := by decide +kernel
def instr_424_dup_subs_expected_0 : List (String × String) := [("body:7", "a"), ("body:7", "b")]
theorem instr_424_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_424_sections_0, [], [], [], []⟩ = instr_424_dup_subs_expected_0 := by decide +kernel
def instr_424_dup_subs_expected_1 : List (String × String) := []
theorem instr_424_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_424_sections_1, [], [], [], []⟩ = instr_424_dup_subs_expected_1 := by decide +kernel
theorem instr_424_dup_subs : duplicateSubPaths instr_424 = instr_424_dup_subs_expected_0 ++ (instr_424_dup_subs_expected_1) := ((splitDupSub instr_424_sections_0 (instr_424_sections_1)).trans (appEq instr_424_dup_subs_0 instr_424_dup_subs_1))
theorem instr_424_body_gaps : bodySectionGaps instr_424 = [] := by decide +kernel

-- ACT-XII-1855: Legal Representatives´ Suits Act, 1855
def instr_425_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_425_defs : List String :=
  []
def instr_425_internalRefs : List InternalRef :=
  []
def instr_425_externalRefs : List (String × String × Nat) :=
  []
def instr_425_defRefs : List (String × String × Nat) :=
  []
def instr_425 : Instr :=
  { code := "ACT-XII-1855",
    title := "Legal Representatives´ Suits Act, 1855",
    year := 1855,
    sections := instr_425_sections,
    defs := instr_425_defs,
    internalRefs := instr_425_internalRefs,
    externalRefs := instr_425_externalRefs,
    defRefs := instr_425_defRefs }
theorem instr_425_missing_sec : internalMissingSectionFaults instr_425 = [] := by decide +kernel
theorem instr_425_omitted_sec : internalOmittedSectionFaults instr_425 = [] := by decide +kernel
theorem instr_425_missing_sub : internalMissingSubFaults instr_425 = [] := by decide +kernel
theorem instr_425_omitted_sub : internalOmittedSubFaults instr_425 = [] := by decide +kernel
theorem instr_425_external : externalFaults statuteIndex statuteIndexTree instr_425 = [] := by decide +kernel
theorem instr_425_defrefs : defRefFaults instr_425 = [] := by decide +kernel
theorem instr_425_dup_secs : duplicateSectionKeys instr_425 = [] := by decide +kernel
theorem instr_425_dup_subs : duplicateSubPaths instr_425 = [] := by decide +kernel
theorem instr_425_body_gaps : bodySectionGaps instr_425 = [] := by decide +kernel

-- ORD-XXII-1977: Legal Tender (Inscribed Notes) Ordinance, 1977
def instr_426_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_426_defs : List String :=
  []
def instr_426_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩]
def instr_426_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIII-1956", 617), ("body:3", "ACT-XXXIII-1956", 617)]
def instr_426_defRefs : List (String × String × Nat) :=
  []
def instr_426 : Instr :=
  { code := "ORD-XXII-1977",
    title := "Legal Tender (Inscribed Notes) Ordinance, 1977",
    year := 1977,
    sections := instr_426_sections,
    defs := instr_426_defs,
    internalRefs := instr_426_internalRefs,
    externalRefs := instr_426_externalRefs,
    defRefs := instr_426_defRefs }
theorem instr_426_missing_sec : internalMissingSectionFaults instr_426 = [] := by decide +kernel
theorem instr_426_omitted_sec : internalOmittedSectionFaults instr_426 = [] := by decide +kernel
theorem instr_426_missing_sub : internalMissingSubFaults instr_426 = [] := by decide +kernel
theorem instr_426_omitted_sub : internalOmittedSubFaults instr_426 = [] := by decide +kernel
theorem instr_426_external : externalFaults statuteIndex statuteIndexTree instr_426 = [] := by decide +kernel
theorem instr_426_defrefs : defRefFaults instr_426 = [] := by decide +kernel
theorem instr_426_dup_secs : duplicateSectionKeys instr_426 = [] := by decide +kernel
theorem instr_426_dup_subs : duplicateSubPaths instr_426 = [] := by decide +kernel
theorem instr_426_body_gaps : bodySectionGaps instr_426 = [] := by decide +kernel

-- ACT-III-1898: Lepers Act, 1898
def instr_427_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:leper", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:pauper leper", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:leper asylum", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:Board", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩]
def instr_427_defs : List String :=
  ["leper", "pauper leper", "leper asylum", "Board"]
def instr_427_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 0, "body"⟩, ⟨"body:2", "5", "", 4, 0, "body"⟩, ⟨"body:4", "16", "", 15, 2, "body"⟩, ⟨"body:5", "3", "", 2, 0, "body"⟩, ⟨"body:6", "3", "", 2, 0, "body"⟩, ⟨"body:7", "2", "", 1, 10, "body"⟩, ⟨"body:7", "2", "", 1, 10, "body"⟩, ⟨"body:8", "3", "", 2, 0, "body"⟩, ⟨"body:9", "3", "", 2, 0, "body"⟩, ⟨"body:10", "3", "", 2, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:11", "3", "", 2, 0, "body"⟩, ⟨"body:11", "9", "", 8, 8, "body"⟩]
def instr_427_externalRefs : List (String × String × Nat) :=
  [("body:8", "ACT-V-1898", 164)]
def instr_427_defRefs : List (String × String × Nat) :=
  []
def instr_427 : Instr :=
  { code := "ACT-III-1898",
    title := "Lepers Act, 1898",
    year := 1898,
    sections := instr_427_sections,
    defs := instr_427_defs,
    internalRefs := instr_427_internalRefs,
    externalRefs := instr_427_externalRefs,
    defRefs := instr_427_defRefs }
theorem instr_427_missing_sec : internalMissingSectionFaults instr_427 = [] := by decide +kernel
theorem instr_427_omitted_sec : internalOmittedSectionFaults instr_427 = [] := by decide +kernel
theorem instr_427_missing_sub : internalMissingSubFaults instr_427 = [] := by decide +kernel
theorem instr_427_omitted_sub : internalOmittedSubFaults instr_427 = [] := by decide +kernel
theorem instr_427_external : externalFaults statuteIndex statuteIndexTree instr_427 = [] := by decide +kernel
theorem instr_427_defrefs : defRefFaults instr_427 = [] := by decide +kernel
theorem instr_427_dup_secs : duplicateSectionKeys instr_427 = [] := by decide +kernel
theorem instr_427_dup_subs : duplicateSubPaths instr_427 = [] := by decide +kernel
theorem instr_427_body_gaps : bodySectionGaps instr_427 = [] := by decide +kernel

-- ACT-VI-2020: Letters of Administration and Succession Certificates Act, 2020
def instr_428_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:factual controversy", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:legal heir", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Ordinance", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/expl", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩]
def instr_428_defs : List String :=
  ["Authority", "factual controversy", "Government", "legal heir", "Ordinance", "prescribed", "rules"]
def instr_428_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩]
def instr_428_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-VIII-2000", 771), ("body:5", "ACT-XXXIX-1925", 630), ("body:6", "ACT-XXXIX-1925", 630)]
def instr_428_defRefs : List (String × String × Nat) :=
  []
def instr_428 : Instr :=
  { code := "ACT-VI-2020",
    title := "Letters of Administration and Succession Certificates Act, 2020",
    year := 2020,
    sections := instr_428_sections,
    defs := instr_428_defs,
    internalRefs := instr_428_internalRefs,
    externalRefs := instr_428_externalRefs,
    defRefs := instr_428_defRefs }
theorem instr_428_missing_sec : internalMissingSectionFaults instr_428 = [] := by decide +kernel
theorem instr_428_omitted_sec : internalOmittedSectionFaults instr_428 = [] := by decide +kernel
theorem instr_428_missing_sub : internalMissingSubFaults instr_428 = [] := by decide +kernel
theorem instr_428_omitted_sub : internalOmittedSubFaults instr_428 = [] := by decide +kernel
theorem instr_428_external : externalFaults statuteIndex statuteIndexTree instr_428 = [] := by decide +kernel
theorem instr_428_defrefs : defRefFaults instr_428 = [] := by decide +kernel
theorem instr_428_dup_secs : duplicateSectionKeys instr_428 = [] := by decide +kernel
theorem instr_428_dup_subs : duplicateSubPaths instr_428 = [] := by decide +kernel
theorem instr_428_body_gaps : bodySectionGaps instr_428 = [] := by decide +kernel

-- PO-10-1972: Life Insurance (Nationalisation) Order, 1972
def instr_429_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Act", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:assets", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:composite insurer", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Corporation", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:persons vested with the management", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:specified date", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Tribunal", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .omitted, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "40A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"sch1", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/1", .inForce⟩, ⟨"2/2", .inForce⟩, ⟨"2/2/i", .inForce⟩, ⟨"2/2/ii", .inForce⟩, ⟨"2/3", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/1", .inForce⟩, ⟨"3/1/i", .inForce⟩, ⟨"3/1/ii", .inForce⟩, ⟨"3/2", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "partI/1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "partI/2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_429_sections_1 : List Section :=
  [⟨"sch1", "partI/3", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partI/4", .inForce, []⟩,
   ⟨"sch1", "partII", .inForce, [⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "partII/5", .inForce, []⟩,
   ⟨"sch1", "partIII", .inForce, [⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"sch1", "partIII/6", .inForce, []⟩,
   ⟨"sch1", "partIII/7", .inForce, []⟩]
def instr_429_sections : List Section :=
  instr_429_sections_0 ++ (instr_429_sections_1)
def instr_429_defs : List String :=
  ["Act", "assets", "composite insurer", "Corporation", "Director", "persons vested with the management", "specified date", "Tribunal"]
def instr_429_internalRefs : List InternalRef :=
  [⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "7", 4, 6, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:16", "16", "2", 15, 1, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:34", "34", "1", 33, 0, "body"⟩, ⟨"body:34", "34", "3", 33, 3, "body"⟩, ⟨"body:39", "39", "1", 38, 0, "body"⟩, ⟨"body:39", "39", "1", 38, 0, "body"⟩, ⟨"body:39", "39", "2", 38, 1, "body"⟩, ⟨"body:39", "39", "4/i", 38, 4, "body"⟩]
def instr_429_externalRefs : List (String × String × Nat) :=
  [("body:2", "Insurance Act, 1938", 962), ("body:41", "Income-Tax Ordinance 1979", 962)]
def instr_429_defRefs : List (String × String × Nat) :=
  []
def instr_429 : Instr :=
  { code := "PO-10-1972",
    title := "Life Insurance (Nationalisation) Order, 1972",
    year := 1972,
    sections := instr_429_sections,
    defs := instr_429_defs,
    internalRefs := instr_429_internalRefs,
    externalRefs := instr_429_externalRefs,
    defRefs := instr_429_defRefs }
theorem instr_429_missing_sec : internalMissingSectionFaults instr_429 = [] := by decide +kernel
theorem instr_429_omitted_sec : internalOmittedSectionFaults instr_429 = [] := by decide +kernel
theorem instr_429_missing_sub : internalMissingSubFaults instr_429 = [("body:39", "39", "4/i")] := by decide +kernel
theorem instr_429_omitted_sub : internalOmittedSubFaults instr_429 = [] := by decide +kernel
theorem instr_429_external : externalFaults statuteIndex statuteIndexTree instr_429 = [("body:2", "Insurance Act, 1938"), ("body:41", "Income-Tax Ordinance 1979")] := by decide +kernel
theorem instr_429_defrefs : defRefFaults instr_429 = [] := by decide +kernel
theorem instr_429_dup_secs : duplicateSectionKeys instr_429 = [] := by decide +kernel
def instr_429_dup_subs_expected_0 : List (String × String) := []
theorem instr_429_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_429_sections_0, [], [], [], []⟩ = instr_429_dup_subs_expected_0 := by decide +kernel
def instr_429_dup_subs_expected_1 : List (String × String) := []
theorem instr_429_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_429_sections_1, [], [], [], []⟩ = instr_429_dup_subs_expected_1 := by decide +kernel
theorem instr_429_dup_subs : duplicateSubPaths instr_429 = instr_429_dup_subs_expected_0 ++ (instr_429_dup_subs_expected_1) := ((splitDupSub instr_429_sections_0 (instr_429_sections_1)).trans (appEq instr_429_dup_subs_0 instr_429_dup_subs_1))
theorem instr_429_body_gaps : bodySectionGaps instr_429 = [] := by decide +kernel

-- ACT-XVII-1927: Lighthouse Act, 1927
def instr_430_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:district", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:general lighthouse", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:lighthouse", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:local lighthouse", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:local lighthouse authority", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:owner", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:port", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "22", .repealed, []⟩]
def instr_430_defs : List String :=
  ["district", "general lighthouse", "lighthouse", "local lighthouse", "local lighthouse authority", "owner", "port"]
def instr_430_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 4, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "6", "", 5, 3, "body"⟩, ⟨"body:7", "7", "3", 6, 5, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:16", "13", "", 12, 2, "body"⟩, ⟨"body:16", "15", "", 14, 0, "body"⟩, ⟨"body:17", "16", "2", 15, 1, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:21", "20", "1", 19, 0, "body"⟩]
def instr_430_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1969", 87), ("body:2", "ACT-XV-1908", 414), ("body:2", "Merchant Shipping Act, 1923", 962), ("body:12", "Merchant Shipping Act, 1894", 962), ("body:12", "Merchant Shipping Act, 1894", 962)]
def instr_430_defRefs : List (String × String × Nat) :=
  []
def instr_430 : Instr :=
  { code := "ACT-XVII-1927",
    title := "Lighthouse Act, 1927",
    year := 1927,
    sections := instr_430_sections,
    defs := instr_430_defs,
    internalRefs := instr_430_internalRefs,
    externalRefs := instr_430_externalRefs,
    defRefs := instr_430_defRefs }
theorem instr_430_missing_sec : internalMissingSectionFaults instr_430 = [] := by decide +kernel
theorem instr_430_omitted_sec : internalOmittedSectionFaults instr_430 = [] := by decide +kernel
theorem instr_430_missing_sub : internalMissingSubFaults instr_430 = [] := by decide +kernel
theorem instr_430_omitted_sub : internalOmittedSubFaults instr_430 = [] := by decide +kernel
theorem instr_430_external : externalFaults statuteIndex statuteIndexTree instr_430 = [("body:2", "Merchant Shipping Act, 1923"), ("body:12", "Merchant Shipping Act, 1894"), ("body:12", "Merchant Shipping Act, 1894")] := by decide +kernel
theorem instr_430_defrefs : defRefFaults instr_430 = [] := by decide +kernel
theorem instr_430_dup_secs : duplicateSectionKeys instr_430 = [] := by decide +kernel
theorem instr_430_dup_subs : duplicateSubPaths instr_430 = [] := by decide +kernel
theorem instr_430_body_gaps : bodySectionGaps instr_430 = [] := by decide +kernel

-- ACT-XVIII-1965: Limitation (Emergency and War Conditions) Act, 1965
def instr_431_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:affected area", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:enemy subject", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:enemy territory", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:period of limitation", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_431_defs : List String :=
  ["affected area", "enemy subject", "enemy territory", "period of limitation"]
def instr_431_internalRefs : List InternalRef :=
  []
def instr_431_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IX-1908", 106), ("body:3", "ACT-IX-1908", 106), ("body:4", "ACT-IX-1908", 106)]
def instr_431_defRefs : List (String × String × Nat) :=
  []
def instr_431 : Instr :=
  { code := "ACT-XVIII-1965",
    title := "Limitation (Emergency and War Conditions) Act, 1965",
    year := 1965,
    sections := instr_431_sections,
    defs := instr_431_defs,
    internalRefs := instr_431_internalRefs,
    externalRefs := instr_431_externalRefs,
    defRefs := instr_431_defRefs }
theorem instr_431_missing_sec : internalMissingSectionFaults instr_431 = [] := by decide +kernel
theorem instr_431_omitted_sec : internalOmittedSectionFaults instr_431 = [] := by decide +kernel
theorem instr_431_missing_sub : internalMissingSubFaults instr_431 = [] := by decide +kernel
theorem instr_431_omitted_sub : internalOmittedSubFaults instr_431 = [] := by decide +kernel
theorem instr_431_external : externalFaults statuteIndex statuteIndexTree instr_431 = [] := by decide +kernel
theorem instr_431_defrefs : defRefFaults instr_431 = [] := by decide +kernel
theorem instr_431_dup_secs : duplicateSectionKeys instr_431 = [] := by decide +kernel
theorem instr_431_dup_subs : duplicateSubPaths instr_431 = [("body:2", "a"), ("body:2", "b")] := by decide +kernel
theorem instr_431_body_gaps : bodySectionGaps instr_431 = [] := by decide +kernel

-- ACT-IX-1908: Limitation Act, 1908
def instr_432_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:applicant", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:bond", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:defendant", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:easement", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:foreign country", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:plaintiff", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .omitted, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "30", .repealed, []⟩,
   ⟨"body", "31", .repealed, []⟩,
   ⟨"body", "32", .repealed, []⟩,
   ⟨"sch1", "partI", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch1", "partI/1", .inForce, []⟩,
   ⟨"sch1", "partII", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partII/2", .inForce, []⟩,
   ⟨"sch1", "partIII", .inForce, [⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "partIII/3", .inForce, []⟩,
   ⟨"sch1", "partIV", .inForce, [⟨"5", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"sch1", "partIV/5", .inForce, [⟨"f", .inForce⟩]⟩,
   ⟨"sch1", "partIV/6", .inForce, []⟩,
   ⟨"sch1", "partIV/7", .inForce, []⟩,
   ⟨"sch1", "partIV/8", .inForce, []⟩,
   ⟨"sch1", "partIV", .inForce, [⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"1", .inForce⟩, ⟨"11A", .inForce⟩]⟩,
   ⟨"sch1", "partIV/9", .inForce, []⟩,
   ⟨"sch1", "partIV/10", .inForce, []⟩,
   ⟨"sch1", "partIV/11", .inForce, []⟩,
   ⟨"sch1", "partIV/1", .inForce, []⟩,
   ⟨"sch1", "partIV/11A", .inForce, []⟩,
   ⟨"sch1", "partIV", .inForce, [⟨"12", .inForce⟩, ⟨"12/a", .inForce⟩, ⟨"12/b", .inForce⟩]⟩,
   ⟨"sch1", "partIV/12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "partIV", .inForce, [⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/expl", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩]⟩,
   ⟨"sch1", "partIV/c", .inForce, []⟩,
   ⟨"sch1", "partIV/d", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"sch1", "partIV/13", .inForce, []⟩,
   ⟨"sch1", "partIV/14", .inForce, []⟩,
   ⟨"sch1", "partIV/15", .inForce, []⟩,
   ⟨"sch1", "partIV", .inForce, [⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩, ⟨"21", .inForce⟩, ⟨"22", .inForce⟩]⟩,
   ⟨"sch1", "partIV/16", .inForce, []⟩,
   ⟨"sch1", "partIV/17", .inForce, []⟩,
   ⟨"sch1", "partIV/18", .inForce, []⟩,
   ⟨"sch1", "partIV/19", .inForce, []⟩,
   ⟨"sch1", "partIV/20", .inForce, []⟩,
   ⟨"sch1", "partIV/21", .inForce, []⟩,
   ⟨"sch1", "partIV/22", .inForce, []⟩,
   ⟨"sch1", "partIV", .inForce, [⟨"23", .inForce⟩, ⟨"24", .inForce⟩, ⟨"25", .inForce⟩, ⟨"26", .inForce⟩, ⟨"27", .inForce⟩, ⟨"28", .inForce⟩, ⟨"29", .inForce⟩, ⟨"30", .inForce⟩, ⟨"31", .inForce⟩]⟩,
   ⟨"sch1", "partIV/23", .inForce, []⟩,
   ⟨"sch1", "partIV/24", .inForce, []⟩,
   ⟨"sch1", "partIV/25", .inForce, []⟩,
   ⟨"sch1", "partIV/26", .inForce, []⟩,
   ⟨"sch1", "partIV/27", .inForce, []⟩,
   ⟨"sch1", "partIV/28", .inForce, []⟩,
   ⟨"sch1", "partIV/29", .inForce, []⟩,
   ⟨"sch1", "partIV/30", .inForce, []⟩,
   ⟨"sch1", "partIV/31", .inForce, []⟩,
   ⟨"sch1", "partV", .inForce, [⟨"32", .inForce⟩, ⟨"33", .inForce⟩, ⟨"34", .inForce⟩, ⟨"35", .inForce⟩, ⟨"36", .inForce⟩]⟩,
   ⟨"sch1", "partV/32", .inForce, []⟩,
   ⟨"sch1", "partV/33", .inForce, []⟩,
   ⟨"sch1", "partV/34", .inForce, []⟩,
   ⟨"sch1", "partV/35", .inForce, []⟩,
   ⟨"sch1", "partV/36", .inForce, []⟩,
   ⟨"sch1", "partVI", .inForce, [⟨"37", .inForce⟩, ⟨"38", .inForce⟩, ⟨"39", .inForce⟩]⟩,
   ⟨"sch1", "partVI/37", .inForce, []⟩,
   ⟨"sch1", "partVI/38", .inForce, []⟩,
   ⟨"sch1", "partVI/39", .inForce, []⟩,
   ⟨"sch1", "partVI", .inForce, [⟨"40", .inForce⟩, ⟨"41", .inForce⟩, ⟨"42", .inForce⟩, ⟨"43", .inForce⟩, ⟨"44", .inForce⟩]⟩,
   ⟨"sch1", "partVI/40", .inForce, []⟩,
   ⟨"sch1", "partVI/41", .inForce, []⟩,
   ⟨"sch1", "partVI/42", .inForce, []⟩,
   ⟨"sch1", "partVI/43", .inForce, []⟩,
   ⟨"sch1", "partVI/44", .inForce, []⟩,
   ⟨"sch1", "partVI", .inForce, [⟨"47", .inForce⟩, ⟨"48", .inForce⟩, ⟨"48A", .inForce⟩, ⟨"48B", .inForce⟩]⟩,
   ⟨"sch1", "partVI/47", .inForce, []⟩,
   ⟨"sch1", "partVI/48", .inForce, []⟩,
   ⟨"sch1", "partVI/48A", .inForce, []⟩,
   ⟨"sch1", "partVI/48B", .inForce, []⟩,
   ⟨"sch1", "partVI", .inForce, [⟨"49", .inForce⟩, ⟨"50", .inForce⟩, ⟨"51", .inForce⟩, ⟨"52", .inForce⟩, ⟨"53", .inForce⟩, ⟨"54", .inForce⟩, ⟨"55", .inForce⟩, ⟨"56", .inForce⟩, ⟨"57", .inForce⟩]⟩,
   ⟨"sch1", "partVI/49", .inForce, []⟩,
   ⟨"sch1", "partVI/50", .inForce, []⟩,
   ⟨"sch1", "partVI/51", .inForce, []⟩,
   ⟨"sch1", "partVI/52", .inForce, []⟩,
   ⟨"sch1", "partVI/53", .inForce, []⟩,
   ⟨"sch1", "partVI/54", .inForce, []⟩]
def instr_432_sections_1 : List Section :=
  [⟨"sch1", "partVI/55", .inForce, []⟩,
   ⟨"sch1", "partVI/56", .inForce, []⟩,
   ⟨"sch1", "partVI/57", .inForce, []⟩,
   ⟨"sch1", "partVI", .inForce, [⟨"58", .inForce⟩, ⟨"59", .inForce⟩, ⟨"60", .inForce⟩, ⟨"61", .inForce⟩, ⟨"62", .inForce⟩, ⟨"63", .inForce⟩, ⟨"64", .inForce⟩, ⟨"64A", .inForce⟩]⟩,
   ⟨"sch1", "partVI/58", .inForce, []⟩,
   ⟨"sch1", "partVI/59", .inForce, []⟩,
   ⟨"sch1", "partVI/60", .inForce, []⟩,
   ⟨"sch1", "partVI/61", .inForce, []⟩,
   ⟨"sch1", "partVI/62", .inForce, []⟩,
   ⟨"sch1", "partVI/63", .inForce, []⟩,
   ⟨"sch1", "partVI/64", .inForce, []⟩,
   ⟨"sch1", "partVI/64A", .inForce, []⟩,
   ⟨"sch1", "partVI", .inForce, [⟨"65", .inForce⟩, ⟨"66", .inForce⟩, ⟨"67", .inForce⟩, ⟨"68", .inForce⟩, ⟨"69", .inForce⟩, ⟨"70", .inForce⟩, ⟨"71", .inForce⟩, ⟨"72", .inForce⟩, ⟨"73", .inForce⟩]⟩,
   ⟨"sch1", "partVI/65", .inForce, []⟩,
   ⟨"sch1", "partVI/66", .inForce, []⟩,
   ⟨"sch1", "partVI/67", .inForce, []⟩,
   ⟨"sch1", "partVI/68", .inForce, []⟩,
   ⟨"sch1", "partVI/69", .inForce, []⟩,
   ⟨"sch1", "partVI/70", .inForce, []⟩,
   ⟨"sch1", "partVI/71", .inForce, []⟩,
   ⟨"sch1", "partVI/72", .inForce, []⟩,
   ⟨"sch1", "partVI/73", .inForce, []⟩,
   ⟨"sch1", "partVI", .inForce, [⟨"74", .inForce⟩, ⟨"75", .inForce⟩, ⟨"76", .inForce⟩, ⟨"77", .inForce⟩, ⟨"78", .inForce⟩, ⟨"79", .inForce⟩, ⟨"80", .inForce⟩, ⟨"81", .inForce⟩]⟩,
   ⟨"sch1", "partVI/74", .inForce, []⟩,
   ⟨"sch1", "partVI/75", .inForce, []⟩,
   ⟨"sch1", "partVI/76", .inForce, []⟩,
   ⟨"sch1", "partVI/77", .inForce, []⟩,
   ⟨"sch1", "partVI/78", .inForce, []⟩,
   ⟨"sch1", "partVI/79", .inForce, []⟩,
   ⟨"sch1", "partVI/80", .inForce, []⟩,
   ⟨"sch1", "partVI/81", .inForce, []⟩,
   ⟨"sch1", "partVI", .inForce, [⟨"82", .inForce⟩, ⟨"83", .inForce⟩, ⟨"84", .inForce⟩, ⟨"85", .inForce⟩, ⟨"86", .inForce⟩, ⟨"86/a", .inForce⟩, ⟨"86/b", .inForce⟩, ⟨"87", .inForce⟩, ⟨"88", .inForce⟩]⟩,
   ⟨"sch1", "partVI/82", .inForce, []⟩,
   ⟨"sch1", "partVI/83", .inForce, []⟩,
   ⟨"sch1", "partVI/84", .inForce, []⟩,
   ⟨"sch1", "partVI/85", .inForce, []⟩,
   ⟨"sch1", "partVI/86", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "partVI/87", .inForce, []⟩,
   ⟨"sch1", "partVI/88", .inForce, []⟩,
   ⟨"sch1", "partVI", .inForce, [⟨"89", .inForce⟩, ⟨"90", .inForce⟩, ⟨"91", .inForce⟩, ⟨"92", .inForce⟩, ⟨"93", .inForce⟩, ⟨"94", .inForce⟩, ⟨"95", .inForce⟩, ⟨"96", .inForce⟩, ⟨"97", .inForce⟩]⟩,
   ⟨"sch1", "partVI/89", .inForce, []⟩,
   ⟨"sch1", "partVI/90", .inForce, []⟩,
   ⟨"sch1", "partVI/91", .inForce, []⟩,
   ⟨"sch1", "partVI/92", .inForce, []⟩,
   ⟨"sch1", "partVI/93", .inForce, []⟩,
   ⟨"sch1", "partVI/94", .inForce, []⟩,
   ⟨"sch1", "partVI/95", .inForce, []⟩,
   ⟨"sch1", "partVI/96", .inForce, []⟩,
   ⟨"sch1", "partVI/97", .inForce, []⟩,
   ⟨"sch1", "partVI", .inForce, [⟨"98", .inForce⟩, ⟨"99", .inForce⟩, ⟨"100", .inForce⟩, ⟨"101", .inForce⟩, ⟨"102", .inForce⟩, ⟨"103", .inForce⟩]⟩,
   ⟨"sch1", "partVI/98", .inForce, []⟩,
   ⟨"sch1", "partVI/99", .inForce, []⟩,
   ⟨"sch1", "partVI/100", .inForce, []⟩,
   ⟨"sch1", "partVI/101", .inForce, []⟩,
   ⟨"sch1", "partVI/102", .inForce, []⟩,
   ⟨"sch1", "partVI/103", .inForce, []⟩,
   ⟨"sch1", "partVI", .inForce, [⟨"104", .inForce⟩, ⟨"105", .inForce⟩, ⟨"106", .inForce⟩, ⟨"107", .inForce⟩, ⟨"108", .inForce⟩, ⟨"109", .inForce⟩, ⟨"110", .inForce⟩, ⟨"112", .inForce⟩]⟩,
   ⟨"sch1", "partVI/104", .inForce, []⟩,
   ⟨"sch1", "partVI/105", .inForce, []⟩,
   ⟨"sch1", "partVI/106", .inForce, []⟩,
   ⟨"sch1", "partVI/107", .inForce, []⟩,
   ⟨"sch1", "partVI/108", .inForce, []⟩,
   ⟨"sch1", "partVI/109", .inForce, []⟩,
   ⟨"sch1", "partVI/110", .inForce, []⟩,
   ⟨"sch1", "partVI/112", .inForce, []⟩,
   ⟨"sch1", "partVI", .inForce, [⟨"113", .inForce⟩, ⟨"114", .inForce⟩, ⟨"115", .inForce⟩]⟩,
   ⟨"sch1", "partVI/113", .inForce, []⟩,
   ⟨"sch1", "partVI/114", .inForce, []⟩,
   ⟨"sch1", "partVI/115", .inForce, []⟩,
   ⟨"sch1", "partVII", .inForce, [⟨"116", .inForce⟩, ⟨"117", .inForce⟩, ⟨"118", .inForce⟩, ⟨"119", .inForce⟩, ⟨"120", .inForce⟩]⟩,
   ⟨"sch1", "partVII/116", .inForce, []⟩,
   ⟨"sch1", "partVII/117", .inForce, []⟩,
   ⟨"sch1", "partVII/118", .inForce, []⟩,
   ⟨"sch1", "partVII/119", .inForce, []⟩,
   ⟨"sch1", "partVII/120", .inForce, []⟩,
   ⟨"sch1", "partVIII", .inForce, [⟨"121", .inForce⟩]⟩,
   ⟨"sch1", "partVIII/121", .inForce, []⟩,
   ⟨"sch1", "partVIII", .inForce, [⟨"122", .inForce⟩, ⟨"123", .inForce⟩, ⟨"124", .inForce⟩, ⟨"125", .inForce⟩]⟩,
   ⟨"sch1", "partVIII/122", .inForce, []⟩,
   ⟨"sch1", "partVIII/123", .inForce, []⟩,
   ⟨"sch1", "partVIII/124", .inForce, []⟩,
   ⟨"sch1", "partVIII/125", .inForce, []⟩,
   ⟨"sch1", "partVIII", .inForce, [⟨"126", .inForce⟩, ⟨"127", .inForce⟩, ⟨"128", .inForce⟩, ⟨"129", .inForce⟩, ⟨"130", .inForce⟩, ⟨"131", .inForce⟩, ⟨"132", .inForce⟩, ⟨"132/expl", .inForce⟩, ⟨"132/a", .inForce⟩, ⟨"132/b", .inForce⟩]⟩,
   ⟨"sch1", "partVIII/126", .inForce, []⟩,
   ⟨"sch1", "partVIII/127", .inForce, []⟩,
   ⟨"sch1", "partVIII/128", .inForce, []⟩,
   ⟨"sch1", "partVIII/129", .inForce, []⟩,
   ⟨"sch1", "partVIII/130", .inForce, []⟩,
   ⟨"sch1", "partVIII/131", .inForce, []⟩,
   ⟨"sch1", "partVIII/132", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "partVIII", .inForce, [⟨"c", .inForce⟩, ⟨"134", .inForce⟩, ⟨"134A", .inForce⟩, ⟨"134B", .inForce⟩]⟩,
   ⟨"sch1", "partVIII/c", .inForce, []⟩,
   ⟨"sch1", "partVIII/134", .inForce, []⟩,
   ⟨"sch1", "partVIII/134A", .inForce, []⟩,
   ⟨"sch1", "partVIII/134B", .inForce, []⟩,
   ⟨"sch1", "partVIII", .inForce, [⟨"134C", .inForce⟩, ⟨"135", .inForce⟩, ⟨"136", .inForce⟩, ⟨"137", .inForce⟩, ⟨"138", .inForce⟩, ⟨"139", .inForce⟩]⟩,
   ⟨"sch1", "partVIII/134C", .inForce, []⟩,
   ⟨"sch1", "partVIII/135", .inForce, []⟩,
   ⟨"sch1", "partVIII/136", .inForce, []⟩,
   ⟨"sch1", "partVIII/137", .inForce, []⟩,
   ⟨"sch1", "partVIII/138", .inForce, []⟩,
   ⟨"sch1", "partVIII/139", .inForce, []⟩,
   ⟨"sch1", "partVIII", .inForce, [⟨"140", .inForce⟩, ⟨"141", .inForce⟩, ⟨"142", .inForce⟩, ⟨"143", .inForce⟩]⟩,
   ⟨"sch1", "partVIII/140", .inForce, []⟩,
   ⟨"sch1", "partVIII/141", .inForce, []⟩,
   ⟨"sch1", "partVIII/142", .inForce, []⟩,
   ⟨"sch1", "partVIII/143", .inForce, []⟩,
   ⟨"sch1", "partIX", .inForce, [⟨"145", .inForce⟩]⟩,
   ⟨"sch1", "partIX/145", .inForce, []⟩,
   ⟨"sch1", "partIX", .inForce, [⟨"146", .inForce⟩, ⟨"146A", .inForce⟩]⟩,
   ⟨"sch1", "partIX/146", .inForce, []⟩,
   ⟨"sch1", "partIX/146A", .inForce, []⟩,
   ⟨"sch1", "partX", .inForce, [⟨"147", .inForce⟩, ⟨"148", .inForce⟩]⟩,
   ⟨"sch1", "partX/147", .inForce, []⟩,
   ⟨"sch1", "partX/148", .inForce, []⟩,
   ⟨"sch1", "partX", .inForce, [⟨"149", .inForce⟩, ⟨"150", .inForce⟩, ⟨"151", .inForce⟩, ⟨"152", .inForce⟩, ⟨"153", .inForce⟩, ⟨"154", .inForce⟩, ⟨"155", .inForce⟩, ⟨"156", .inForce⟩, ⟨"157", .inForce⟩, ⟨"158", .inForce⟩, ⟨"159", .inForce⟩, ⟨"orderXXXVII", .inForce⟩]⟩,
   ⟨"sch1", "partX/149", .inForce, []⟩,
   ⟨"sch1", "partX/150", .inForce, []⟩,
   ⟨"sch1", "partX/151", .inForce, []⟩,
   ⟨"sch1", "partX/152", .inForce, []⟩,
   ⟨"sch1", "partX/153", .inForce, []⟩,
   ⟨"sch1", "partX/154", .inForce, []⟩,
   ⟨"sch1", "partX/155", .inForce, []⟩,
   ⟨"sch1", "partX/156", .inForce, []⟩,
   ⟨"sch1", "partX/157", .inForce, []⟩,
   ⟨"sch1", "partX/158", .inForce, []⟩,
   ⟨"sch1", "partX/159", .inForce, []⟩]
def instr_432_sections_2 : List Section :=
  [⟨"sch1", "partX/orderXXXVII", .inForce, [⟨"160", .inForce⟩, ⟨"161", .inForce⟩, ⟨"162", .inForce⟩, ⟨"163", .inForce⟩, ⟨"164", .inForce⟩, ⟨"165", .inForce⟩, ⟨"166", .inForce⟩, ⟨"167", .inForce⟩, ⟨"168", .inForce⟩, ⟨"169", .inForce⟩, ⟨"170", .inForce⟩, ⟨"171", .inForce⟩, ⟨"172", .inForce⟩, ⟨"173", .inForce⟩, ⟨"174", .inForce⟩, ⟨"175", .inForce⟩, ⟨"176", .inForce⟩, ⟨"177", .inForce⟩, ⟨"178", .inForce⟩, ⟨"179", .inForce⟩, ⟨"180", .inForce⟩, ⟨"181", .inForce⟩, ⟨"183", .inForce⟩]⟩,
   ⟨"sch1", "partX/orderXXXVII/160", .inForce, []⟩,
   ⟨"sch1", "partX/orderXXXVII/161", .inForce, []⟩,
   ⟨"sch1", "partX/orderXXXVII/162", .inForce, []⟩,
   ⟨"sch1", "partX/orderXXXVII/163", .inForce, []⟩,
   ⟨"sch1", "partX/orderXXXVII/164", .inForce, []⟩,
   ⟨"sch1", "partX/orderXXXVII/165", .inForce, []⟩,
   ⟨"sch1", "partX/orderXXXVII/166", .inForce, []⟩,
   ⟨"sch1", "partX/orderXXXVII/167", .inForce, []⟩,
   ⟨"sch1", "partX/orderXXXVII/168", .inForce, []⟩,
   ⟨"sch1", "partX/orderXXXVII/169", .inForce, []⟩,
   ⟨"sch1", "partX/orderXXXVII/170", .inForce, []⟩,
   ⟨"sch1", "partX/orderXXXVII/171", .inForce, []⟩,
   ⟨"sch1", "partX/orderXXXVII/172", .inForce, []⟩,
   ⟨"sch1", "partX/orderXXXVII/173", .inForce, []⟩,
   ⟨"sch1", "partX/orderXXXVII/174", .inForce, []⟩,
   ⟨"sch1", "partX/orderXXXVII/175", .inForce, []⟩,
   ⟨"sch1", "partX/orderXXXVII/176", .inForce, []⟩,
   ⟨"sch1", "partX/orderXXXVII/177", .inForce, []⟩,
   ⟨"sch1", "partX/orderXXXVII/178", .inForce, []⟩,
   ⟨"sch1", "partX/orderXXXVII/179", .inForce, []⟩,
   ⟨"sch1", "partX/orderXXXVII/180", .inForce, []⟩,
   ⟨"sch1", "partX/orderXXXVII/181", .inForce, []⟩,
   ⟨"sch1", "partX/orderXXXVII/183", .inForce, []⟩]
def instr_432_sections : List Section :=
  instr_432_sections_0 ++ (instr_432_sections_1 ++ (instr_432_sections_2))
def instr_432_defs : List String :=
  ["applicant", "bond", "defendant", "easement", "foreign country", "plaintiff"]
def instr_432_internalRefs : List InternalRef :=
  [⟨"body:1", "31", "", 30, 0, "body"⟩, ⟨"body:3", "4", "", 3, 0, "body"⟩, ⟨"body:3", "25", "", 24, 2, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:8", "6", "", 5, 7, "body"⟩, ⟨"body:8", "7", "", 6, 2, "body"⟩, ⟨"body:8", "6", "", 5, 7, "body"⟩, ⟨"body:8", "6", "", 5, 7, "body"⟩, ⟨"body:8", "6", "", 5, 7, "body"⟩, ⟨"body:12", "12", "2", 11, 1, "body"⟩, ⟨"body:12", "12", "3", 11, 2, "body"⟩, ⟨"body:12", "12", "4", 11, 3, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "2", 16, 1, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:21", "19", "", 18, 3, "body"⟩, ⟨"body:21", "20", "", 19, 4, "body"⟩, ⟨"body:22", "22", "1", 21, 0, "body"⟩, ⟨"body:26", "26", "1", 25, 0, "body"⟩, ⟨"body:29", "3", "", 2, 1, "body"⟩, ⟨"body:29", "4", "", 3, 0, "body"⟩, ⟨"body:29", "9", "", 8, 1, "body"⟩, ⟨"body:29", "18", "", 17, 2, "body"⟩, ⟨"body:29", "22", "", 21, 2, "body"⟩, ⟨"body:29", "26", "", 25, 5, "body"⟩, ⟨"body:29", "27", "", 26, 0, "body"⟩, ⟨"body:29", "2", "", 1, 17, "body"⟩, ⟨"sch1:partX/159", "128", "2/f", 254, 0, "body"⟩]
def instr_432_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXVI-1881", 561), ("body:2", "ACT-XXVI-1881", 561), ("body:6", "ACT-V-1908", 165), ("body:29", "ACT-V-1882", 163), ("sch1:partI/1", "ACT-XXIII-1863", 521), ("sch1:partIII/3", "ACT-I-1877", 1), ("sch1:partIV/5", "ACT-V-1908", 165), ("sch1:partIV/1", "ACT-V-1908", 165), ("sch1:partIV", "ACT-V-1908", 165), ("sch1:partIV/20", "ACT-XII-1855", 300), ("sch1:partIV/21", "ACT-XIII-1855", 318), ("sch1:partVI/43", "ACT-XXXIX-1925", 630), ("sch1:partVI/43", "ACT-XXXIX-1925", 630), ("sch1:partVI/47", "ACT-V-1898", 164), ("sch1:partVI/64A", "ACT-V-1908", 165), ("sch1:partVII/117", "ACT-V-1908", 165), ("sch1:partX/154", "ACT-V-1898", 164), ("sch1:partX/orderXXXVII", "ACT-V-1908", 165), ("sch1:partX/orderXXXVII/181", "ACT-V-1908", 165)]
def instr_432_defRefs : List (String × String × Nat) :=
  []
def instr_432 : Instr :=
  { code := "ACT-IX-1908",
    title := "Limitation Act, 1908",
    year := 1908,
    sections := instr_432_sections,
    defs := instr_432_defs,
    internalRefs := instr_432_internalRefs,
    externalRefs := instr_432_externalRefs,
    defRefs := instr_432_defRefs }
theorem instr_432_missing_sec : internalMissingSectionFaults instr_432 = [("sch1:partX/159", "128")] := by decide +kernel
theorem instr_432_omitted_sec : internalOmittedSectionFaults instr_432 = [("body:1", "31")] := by decide +kernel
theorem instr_432_missing_sub : internalMissingSubFaults instr_432 = [] := by decide +kernel
theorem instr_432_omitted_sub : internalOmittedSubFaults instr_432 = [] := by decide +kernel
theorem instr_432_external : externalFaults statuteIndex statuteIndexTree instr_432 = [] := by decide +kernel
theorem instr_432_defrefs : defRefFaults instr_432 = [] := by decide +kernel
theorem instr_432_dup_secs : duplicateSectionKeys instr_432 = ["sch1:partIV", "sch1:partIV", "sch1:partIV", "sch1:partIV", "sch1:partIV", "sch1:partVI", "sch1:partVI", "sch1:partVI", "sch1:partVI", "sch1:partVI", "sch1:partVI", "sch1:partVI", "sch1:partVI", "sch1:partVI", "sch1:partVI", "sch1:partVI", "sch1:partVIII", "sch1:partVIII", "sch1:partVIII", "sch1:partVIII", "sch1:partVIII", "sch1:partIX", "sch1:partX"] := by decide +kernel
def instr_432_dup_subs_expected_0 : List (String × String) := []
theorem instr_432_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_432_sections_0, [], [], [], []⟩ = instr_432_dup_subs_expected_0 := by decide +kernel
def instr_432_dup_subs_expected_1 : List (String × String) := []
theorem instr_432_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_432_sections_1, [], [], [], []⟩ = instr_432_dup_subs_expected_1 := by decide +kernel
def instr_432_dup_subs_expected_2 : List (String × String) := []
theorem instr_432_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_432_sections_2, [], [], [], []⟩ = instr_432_dup_subs_expected_2 := by decide +kernel
theorem instr_432_dup_subs : duplicateSubPaths instr_432 = instr_432_dup_subs_expected_0 ++ (instr_432_dup_subs_expected_1 ++ (instr_432_dup_subs_expected_2)) := ((splitDupSub instr_432_sections_0 (instr_432_sections_1 ++ (instr_432_sections_2))).trans (appEq instr_432_dup_subs_0 ((splitDupSub instr_432_sections_1 (instr_432_sections_2)).trans (appEq instr_432_dup_subs_1 instr_432_dup_subs_2))))
theorem instr_432_body_gaps : bodySectionGaps instr_432 = [] := by decide +kernel

-- ACT-XV-2017: Limited Liability Partnership Act, 2017
def instr_433_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:advocate", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Appellate Bench", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:body corporate", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/d/iii", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:business", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:chartered accountant", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:cost and management accountant", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:designated partner", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:financial year", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:foreign limited liability partnership", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:limited liability partnership", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:limited liability partnership agreement", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/p/i", .inForce⟩, ⟨"1/p/ii", .inForce⟩, ⟨"1/p/iii", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:Ordinance", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"7/e", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_433_sections_1 : List Section :=
  [⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "9", .inForce, []⟩,
   ⟨"sch1", "10", .inForce, []⟩,
   ⟨"sch1", "11", .inForce, []⟩,
   ⟨"sch2", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"sch2", "2", .inForce, []⟩,
   ⟨"sch2", "3", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch2", "4", .inForce, []⟩,
   ⟨"sch2", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch2", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch2", "7", .inForce, []⟩,
   ⟨"sch2", "8", .inForce, []⟩,
   ⟨"sch2", "9", .inForce, []⟩,
   ⟨"sch2", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch2", "11", .inForce, []⟩,
   ⟨"sch2", "12", .inForce, []⟩,
   ⟨"sch2", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch2", "14", .inForce, []⟩,
   ⟨"sch2", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch2", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch3", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch3", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch3", "3", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch3", "4", .inForce, []⟩,
   ⟨"sch3", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch3", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch3", "7", .inForce, []⟩,
   ⟨"sch3", "8", .inForce, []⟩,
   ⟨"sch3", "9", .inForce, []⟩,
   ⟨"sch3", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch3", "11", .inForce, []⟩,
   ⟨"sch3", "12", .inForce, []⟩,
   ⟨"sch3", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch3", "14", .inForce, []⟩,
   ⟨"sch3", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_433_sections : List Section :=
  instr_433_sections_0 ++ (instr_433_sections_1)
def instr_433_defs : List String :=
  ["advocate", "Appellate Bench", "body corporate", "business", "chartered accountant", "Commission", "cost and management accountant", "Court", "designated partner", "financial year", "foreign limited liability partnership", "limited liability partnership", "limited liability partnership agreement", "Ordinance", "prescribed", "Registrar"]
def instr_433_internalRefs : List InternalRef :=
  [⟨"body:2", "10", "", 9, 16, "body"⟩, ⟨"body:4", "4", "7", 3, 11, "body"⟩, ⟨"body:4", "4", "8", 3, 14, "body"⟩, ⟨"body:4", "4", "5", 3, 9, "body"⟩, ⟨"body:5", "5", "2", 4, 6, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "2", 4, 6, "body"⟩, ⟨"body:7", "5", "1/b", 4, 2, "body"⟩, ⟨"body:7", "5", "1/c", 4, 4, "body"⟩, ⟨"body:7", "5", "1/d", 4, 5, "body"⟩, ⟨"body:7", "7", "1/b", 6, 2, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:11", "8", "", 7, 11, "body"⟩, ⟨"body:11", "9", "", 8, 7, "body"⟩, ⟨"body:11", "10", "", 9, 16, "body"⟩, ⟨"body:13", "13", "6", 12, 10, "body"⟩, ⟨"body:14", "14", "1/a", 13, 1, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "2", 13, 4, "body"⟩, ⟨"body:16", "15", "3", 14, 4, "body"⟩, ⟨"body:16", "15", "3", 14, 4, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:20", "20", "2", 19, 1, "body"⟩, ⟨"body:23", "23", "2", 22, 7, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:28", "28", "1", 27, 0, "body"⟩, ⟨"body:43", "43", "1", 42, 0, "body"⟩, ⟨"body:44", "44", "1", 43, 0, "body"⟩, ⟨"body:45", "44", "", 43, 11, "body"⟩, ⟨"body:46", "44", "5", 43, 6, "body"⟩, ⟨"body:48", "48", "1", 47, 0, "body"⟩, ⟨"body:48", "48", "1", 47, 0, "body"⟩, ⟨"body:49", "48", "", 47, 7, "body"⟩, ⟨"body:51", "51", "1", 50, 0, "body"⟩, ⟨"body:51", "51", "1", 50, 0, "body"⟩, ⟨"body:53", "53", "2", 52, 1, "body"⟩, ⟨"body:53", "53", "1", 52, 0, "body"⟩]
def instr_433_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXV-1973", 638), ("body:2", "ACT-XLII-1997", 389), ("body:2", "ORD-X-1961", 775), ("body:2", "ACT-XLII-1997", 389), ("body:2", "ACT-XIV-1966", 342), ("body:2", "ACT-IX-1932", 109), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "ACT-XLII-1997", 389), ("body:32", "ACT-IX-1932", 109), ("body:41", "ACT-XLII-1997", 389), ("body:46", "ACT-V-1908", 165), ("body:46", "ACT-XLV-1860", 399), ("body:46", "ACT-XLV-1860", 399), ("body:46", "ACT-V-1908", 165), ("body:46", "ACT-XLV-1860", 399), ("body:48", "ACT-XLII-1997", 389), ("body:49", "ACT-XLII-1997", 389), ("body:49", "ACT-V-1908", 165), ("body:49", "ACT-V-1908", 165), ("body:50", "ACT-V-1898", 164), ("sch2:3", "ACT-IX-1932", 109), ("sch2:6", "ACT-IX-1932", 109), ("sch3:1", "Companies Ordinance, 1984", 962), ("sch3:3", "Companies Ordinance, 1984", 962)]
def instr_433_defRefs : List (String × String × Nat) :=
  [("body:38", "limited liability partnership", 11), ("body:38", "limited liability partnership", 11)]
def instr_433 : Instr :=
  { code := "ACT-XV-2017",
    title := "Limited Liability Partnership Act, 2017",
    year := 2017,
    sections := instr_433_sections,
    defs := instr_433_defs,
    internalRefs := instr_433_internalRefs,
    externalRefs := instr_433_externalRefs,
    defRefs := instr_433_defRefs }
theorem instr_433_missing_sec : internalMissingSectionFaults instr_433 = [] := by decide +kernel
theorem instr_433_omitted_sec : internalOmittedSectionFaults instr_433 = [] := by decide +kernel
theorem instr_433_missing_sub : internalMissingSubFaults instr_433 = [] := by decide +kernel
theorem instr_433_omitted_sub : internalOmittedSubFaults instr_433 = [] := by decide +kernel
theorem instr_433_external : externalFaults statuteIndex statuteIndexTree instr_433 = [("body:2", "Companies Ordinance, 1984"), ("sch3:1", "Companies Ordinance, 1984"), ("sch3:3", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_433_defrefs : defRefFaults instr_433 = [] := by decide +kernel
theorem instr_433_dup_secs : duplicateSectionKeys instr_433 = [] := by decide +kernel
def instr_433_dup_subs_expected_0 : List (String × String) := [("body:2", "1/a"), ("body:2", "1/b"), ("body:2", "1/c")]
theorem instr_433_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_433_sections_0, [], [], [], []⟩ = instr_433_dup_subs_expected_0 := by decide +kernel
def instr_433_dup_subs_expected_1 : List (String × String) := []
theorem instr_433_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_433_sections_1, [], [], [], []⟩ = instr_433_dup_subs_expected_1 := by decide +kernel
theorem instr_433_dup_subs : duplicateSubPaths instr_433 = instr_433_dup_subs_expected_0 ++ (instr_433_dup_subs_expected_1) := ((splitDupSub instr_433_sections_0 (instr_433_sections_1)).trans (appEq instr_433_dup_subs_0 instr_433_dup_subs_1))
theorem instr_433_body_gaps : bodySectionGaps instr_433 = [] := by decide +kernel

-- ORD-CIII-2002: Listed Companies (Substantial Acquisition of Voting Shares and Takes-Overs) Ordinance, 2002
def instr_434_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:acquirer", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:control", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:financial institution", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:listed company", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:manager to the offer", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:offer period", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:person acting in concert", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/l", .omitted⟩, ⟨"1/m", .inForce⟩, ⟨"def:public announcement", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:public offer", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:relative", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:voting shares", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:target company", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .omitted⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/j", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/prov", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .omitted⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .omitted⟩, ⟨"1/i", .omitted⟩, ⟨"1/j", .omitted⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "29A", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "29B", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩]
def instr_434_defs : List String :=
  ["acquirer", "Commission", "control", "financial institution", "listed company", "manager to the offer", "offer period", "person acting in concert", "prescribed", "public announcement", "public offer", "relative", "voting shares", "target company"]
def instr_434_internalRefs : List InternalRef :=
  [⟨"body:2", "7", "", 6, 2, "body"⟩, ⟨"body:2", "5", "", 4, 4, "body"⟩, ⟨"body:2", "6", "", 5, 4, "body"⟩, ⟨"body:2", "8", "", 7, 2, "body"⟩, ⟨"body:3", "3", "2", 2, 18, "body"⟩, ⟨"body:3", "3", "2/j", 2, 19, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "2", 3, 1, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "4", "", 3, 6, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:8", "5", "", 4, 4, "body"⟩, ⟨"body:8", "6", "", 5, 4, "body"⟩, ⟨"body:8", "9", "3", 8, 2, "body"⟩, ⟨"body:8", "5", "", 4, 4, "body"⟩, ⟨"body:8", "6", "", 5, 4, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:13", "20", "1", 19, 0, "body"⟩, ⟨"body:14", "13", "3/b", 12, 5, "body"⟩, ⟨"body:14", "14", "6", 13, 10, "body"⟩, ⟨"body:14", "14", "9", 13, 13, "body"⟩, ⟨"body:14", "14", "9", 13, 13, "body"⟩, ⟨"body:14", "14", "12", 13, 16, "body"⟩, ⟨"body:14", "14", "17", 13, 21, "body"⟩, ⟨"body:15", "19", "", 18, 4, "body"⟩, ⟨"body:15", "9", "", 8, 5, "body"⟩, ⟨"body:16", "19", "3", 18, 2, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:16", "16", "4", 15, 4, "body"⟩, ⟨"body:16", "16", "6", 15, 9, "body"⟩, ⟨"body:16", "16", "7/a", 15, 11, "body"⟩, ⟨"body:17", "19", "3", 18, 2, "body"⟩, ⟨"body:17", "17", "a", 16, 1, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:20", "19", "", 18, 4, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:22", "21", "", 20, 3, "body"⟩, ⟨"body:26", "18", "", 17, 7, "body"⟩, ⟨"body:26", "26", "3", 25, 2, "body"⟩, ⟨"body:29A", "29A", "1", 29, 0, "body"⟩]
def instr_434_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLII-1997", 389), ("body:2", "ORD-LVII-1962", 726), ("body:2", "Securities and Exchange Ordinance, 1969", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:3", "Companies Ordinance, 1984", 962), ("body:3", "ORD-LII-2000", 714), ("body:14", "Companies Ordinance, 1984", 962), ("body:14", "Companies Ordinance, 1984", 962), ("body:14", "Companies Ordinance, 1984", 962), ("body:14", "Companies Ordinance, 1984", 962), ("body:14", "Companies Ordinance, 1984", 962), ("body:27", "ACT-XLII-1997", 389), ("body:30", "Companies Ordinance, 1984", 962)]
def instr_434_defRefs : List (String × String × Nat) :=
  []
def instr_434 : Instr :=
  { code := "ORD-CIII-2002",
    title := "Listed Companies (Substantial Acquisition of Voting Shares and Takes-Overs) Ordinance, 2002",
    year := 2002,
    sections := instr_434_sections,
    defs := instr_434_defs,
    internalRefs := instr_434_internalRefs,
    externalRefs := instr_434_externalRefs,
    defRefs := instr_434_defRefs }
theorem instr_434_missing_sec : internalMissingSectionFaults instr_434 = [] := by decide +kernel
theorem instr_434_omitted_sec : internalOmittedSectionFaults instr_434 = [] := by decide +kernel
theorem instr_434_missing_sub : internalMissingSubFaults instr_434 = [] := by decide +kernel
theorem instr_434_omitted_sub : internalOmittedSubFaults instr_434 = [] := by decide +kernel
theorem instr_434_external : externalFaults statuteIndex statuteIndexTree instr_434 = [("body:2", "Securities and Exchange Ordinance, 1969"), ("body:2", "Companies Ordinance, 1984"), ("body:3", "Companies Ordinance, 1984"), ("body:14", "Companies Ordinance, 1984"), ("body:14", "Companies Ordinance, 1984"), ("body:14", "Companies Ordinance, 1984"), ("body:14", "Companies Ordinance, 1984"), ("body:14", "Companies Ordinance, 1984"), ("body:30", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_434_defrefs : defRefFaults instr_434 = [] := by decide +kernel
theorem instr_434_dup_secs : duplicateSectionKeys instr_434 = [] := by decide +kernel
theorem instr_434_dup_subs : duplicateSubPaths instr_434 = [] := by decide +kernel
theorem instr_434_body_gaps : bodySectionGaps instr_434 = [] := by decide +kernel

-- ORD-XXVII-1985: Literacy Ordinance, 1985
def instr_435_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:literate person", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:driving licence", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:arms licence", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:authority", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩]
def instr_435_defs : List String :=
  ["literate person", "driving licence", "arms licence", "authority"]
def instr_435_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "", 2, 3, "body"⟩]
def instr_435_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XX-1974", 487), ("body:2", "ORD-XIX-1965", 807), ("body:2", "ORD-XX-1965", 855)]
def instr_435_defRefs : List (String × String × Nat) :=
  []
def instr_435 : Instr :=
  { code := "ORD-XXVII-1985",
    title := "Literacy Ordinance, 1985",
    year := 1985,
    sections := instr_435_sections,
    defs := instr_435_defs,
    internalRefs := instr_435_internalRefs,
    externalRefs := instr_435_externalRefs,
    defRefs := instr_435_defRefs }
theorem instr_435_missing_sec : internalMissingSectionFaults instr_435 = [] := by decide +kernel
theorem instr_435_omitted_sec : internalOmittedSectionFaults instr_435 = [] := by decide +kernel
theorem instr_435_missing_sub : internalMissingSubFaults instr_435 = [] := by decide +kernel
theorem instr_435_omitted_sub : internalOmittedSubFaults instr_435 = [] := by decide +kernel
theorem instr_435_external : externalFaults statuteIndex statuteIndexTree instr_435 = [] := by decide +kernel
theorem instr_435_defrefs : defRefFaults instr_435 = [] := by decide +kernel
theorem instr_435_dup_secs : duplicateSectionKeys instr_435 = [] := by decide +kernel
theorem instr_435_dup_subs : duplicateSubPaths instr_435 = [] := by decide +kernel
theorem instr_435_body_gaps : bodySectionGaps instr_435 = [] := by decide +kernel

-- ACT-XLII-1973: Loans for Agricultural, Commercial and Industrial Purposes Act, 1973
def instr_436_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"def:bank", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"def:designated agency", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:land", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Loans or advances", .inForce⟩, ⟨"da", .inForce⟩, ⟨"def:pass book", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5A", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩]⟩,
   ⟨"body", "6", .omitted, []⟩]
def instr_436_defs : List String :=
  ["bank", "designated agency", "land", "Loans or advances", "pass book", "prescribed"]
def instr_436_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "4", 3, 3, "body"⟩, ⟨"body:4", "4", "4", 3, 3, "body"⟩, ⟨"body:4", "4", "5", 3, 4, "body"⟩, ⟨"body:4", "4", "5", 3, 4, "body"⟩]
def instr_436_externalRefs : List (String × String × Nat) :=
  [("body:3", "Banking Tribunals Ordinance, 1984", 962), ("body:3", "ACT-XVII-1967", 452), ("body:3", "Banking Tribunals Ordinance, 1984", 962), ("body:3", "ACT-XVII-1967", 452), ("body:4", "ACT-I-1890", 4), ("body:5", "Land Reforms Regulation, 1972", 962)]
def instr_436_defRefs : List (String × String × Nat) :=
  []
def instr_436 : Instr :=
  { code := "ACT-XLII-1973",
    title := "Loans for Agricultural, Commercial and Industrial Purposes Act, 1973",
    year := 1973,
    sections := instr_436_sections,
    defs := instr_436_defs,
    internalRefs := instr_436_internalRefs,
    externalRefs := instr_436_externalRefs,
    defRefs := instr_436_defRefs }
theorem instr_436_missing_sec : internalMissingSectionFaults instr_436 = [] := by decide +kernel
theorem instr_436_omitted_sec : internalOmittedSectionFaults instr_436 = [] := by decide +kernel
theorem instr_436_missing_sub : internalMissingSubFaults instr_436 = [] := by decide +kernel
theorem instr_436_omitted_sub : internalOmittedSubFaults instr_436 = [] := by decide +kernel
theorem instr_436_external : externalFaults statuteIndex statuteIndexTree instr_436 = [("body:3", "Banking Tribunals Ordinance, 1984"), ("body:3", "Banking Tribunals Ordinance, 1984"), ("body:5", "Land Reforms Regulation, 1972")] := by decide +kernel
theorem instr_436_defrefs : defRefFaults instr_436 = [] := by decide +kernel
theorem instr_436_dup_secs : duplicateSectionKeys instr_436 = [] := by decide +kernel
theorem instr_436_dup_subs : duplicateSubPaths instr_436 = [] := by decide +kernel
theorem instr_436_body_gaps : bodySectionGaps instr_436 = [] := by decide +kernel

-- ACT-IX-1914: Local Authorities Loans Act, 1914
def instr_437_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:local authority", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"def:work", .inForce⟩, ⟨"def:the appropriate Government", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"1/xii", .inForce⟩, ⟨"1/xiii", .inForce⟩, ⟨"1/xiv", .inForce⟩, ⟨"1/xv", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "8", .omitted, []⟩,
   ⟨"body", "9", .repealed, []⟩]
def instr_437_defs : List String :=
  ["local authority", "prescribed", "work", "the appropriate Government"]
def instr_437_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1/ii", 2, 2, "body"⟩, ⟨"body:3", "3", "1/iii", 2, 3, "body"⟩, ⟨"body:3", "3", "1/v", 2, 5, "body"⟩, ⟨"body:3", "3", "1/v", 2, 5, "body"⟩]
def instr_437_externalRefs : List (String × String × Nat) :=
  [("body:6", "ACT-XXXIII-1956", 617)]
def instr_437_defRefs : List (String × String × Nat) :=
  []
def instr_437 : Instr :=
  { code := "ACT-IX-1914",
    title := "Local Authorities Loans Act, 1914",
    year := 1914,
    sections := instr_437_sections,
    defs := instr_437_defs,
    internalRefs := instr_437_internalRefs,
    externalRefs := instr_437_externalRefs,
    defRefs := instr_437_defRefs }
theorem instr_437_missing_sec : internalMissingSectionFaults instr_437 = [] := by decide +kernel
theorem instr_437_omitted_sec : internalOmittedSectionFaults instr_437 = [] := by decide +kernel
theorem instr_437_missing_sub : internalMissingSubFaults instr_437 = [] := by decide +kernel
theorem instr_437_omitted_sub : internalOmittedSubFaults instr_437 = [] := by decide +kernel
theorem instr_437_external : externalFaults statuteIndex statuteIndexTree instr_437 = [] := by decide +kernel
theorem instr_437_defrefs : defRefFaults instr_437 = [] := by decide +kernel
theorem instr_437_dup_secs : duplicateSectionKeys instr_437 = [] := by decide +kernel
theorem instr_437_dup_subs : duplicateSubPaths instr_437 = [] := by decide +kernel
theorem instr_437_body_gaps : bodySectionGaps instr_437 = [] := by decide +kernel

-- ACT-I-1919: Local Authorities Pensions and Gratuities Act, 1919
def instr_438_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:officer", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_438_defs : List String :=
  ["officer"]
def instr_438_internalRefs : List InternalRef :=
  []
def instr_438_externalRefs : List (String × String × Nat) :=
  []
def instr_438_defRefs : List (String × String × Nat) :=
  []
def instr_438 : Instr :=
  { code := "ACT-I-1919",
    title := "Local Authorities Pensions and Gratuities Act, 1919",
    year := 1919,
    sections := instr_438_sections,
    defs := instr_438_defs,
    internalRefs := instr_438_internalRefs,
    externalRefs := instr_438_externalRefs,
    defRefs := instr_438_defRefs }
theorem instr_438_missing_sec : internalMissingSectionFaults instr_438 = [] := by decide +kernel
theorem instr_438_omitted_sec : internalOmittedSectionFaults instr_438 = [] := by decide +kernel
theorem instr_438_missing_sub : internalMissingSubFaults instr_438 = [] := by decide +kernel
theorem instr_438_omitted_sub : internalOmittedSubFaults instr_438 = [] := by decide +kernel
theorem instr_438_external : externalFaults statuteIndex statuteIndexTree instr_438 = [] := by decide +kernel
theorem instr_438_defrefs : defRefFaults instr_438 = [] := by decide +kernel
theorem instr_438_dup_secs : duplicateSectionKeys instr_438 = [] := by decide +kernel
theorem instr_438_dup_subs : duplicateSubPaths instr_438 = [] := by decide +kernel
theorem instr_438_body_gaps : bodySectionGaps instr_438 = [] := by decide +kernel

-- ACT-XVIII-1921: Maintenance Orders Enforcement Act, 1921
def instr_439_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:Court of summary jurisdiction", .inForce⟩, ⟨"def:dependants", .inForce⟩, ⟨"def:maintenance order", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"def:Proper authority", .inForce⟩, ⟨"def:reciprocating territory", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩]
def instr_439_defs : List String :=
  ["Court of summary jurisdiction", "dependants", "maintenance order", "prescribed", "Proper authority", "reciprocating territory"]
def instr_439_internalRefs : List InternalRef :=
  [⟨"body:7", "7", "1", 6, 0, "body"⟩]
def instr_439_externalRefs : List (String × String × Nat) :=
  []
def instr_439_defRefs : List (String × String × Nat) :=
  []
def instr_439 : Instr :=
  { code := "ACT-XVIII-1921",
    title := "Maintenance Orders Enforcement Act, 1921",
    year := 1921,
    sections := instr_439_sections,
    defs := instr_439_defs,
    internalRefs := instr_439_internalRefs,
    externalRefs := instr_439_externalRefs,
    defRefs := instr_439_defRefs }
theorem instr_439_missing_sec : internalMissingSectionFaults instr_439 = [] := by decide +kernel
theorem instr_439_omitted_sec : internalOmittedSectionFaults instr_439 = [] := by decide +kernel
theorem instr_439_missing_sub : internalMissingSubFaults instr_439 = [] := by decide +kernel
theorem instr_439_omitted_sub : internalOmittedSubFaults instr_439 = [] := by decide +kernel
theorem instr_439_external : externalFaults statuteIndex statuteIndexTree instr_439 = [] := by decide +kernel
theorem instr_439_defrefs : defRefFaults instr_439 = [] := by decide +kernel
theorem instr_439_dup_secs : duplicateSectionKeys instr_439 = [] := by decide +kernel
theorem instr_439_dup_subs : duplicateSubPaths instr_439 = [] := by decide +kernel
theorem instr_439_body_gaps : bodySectionGaps instr_439 = [] := by decide +kernel

-- ACT-IX-1875: Majority Act, 1875
def instr_440_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩]
def instr_440_defs : List String :=
  []
def instr_440_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "", 2, 0, "body"⟩, ⟨"body:4", "3", "", 2, 0, "body"⟩]
def instr_440_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-V-1908", 165), ("body:3", "ACT-XXXIX-1925", 630)]
def instr_440_defRefs : List (String × String × Nat) :=
  []
def instr_440 : Instr :=
  { code := "ACT-IX-1875",
    title := "Majority Act, 1875",
    year := 1875,
    sections := instr_440_sections,
    defs := instr_440_defs,
    internalRefs := instr_440_internalRefs,
    externalRefs := instr_440_externalRefs,
    defRefs := instr_440_defRefs }
theorem instr_440_missing_sec : internalMissingSectionFaults instr_440 = [] := by decide +kernel
theorem instr_440_omitted_sec : internalOmittedSectionFaults instr_440 = [] := by decide +kernel
theorem instr_440_missing_sub : internalMissingSubFaults instr_440 = [] := by decide +kernel
theorem instr_440_omitted_sub : internalOmittedSubFaults instr_440 = [] := by decide +kernel
theorem instr_440_external : externalFaults statuteIndex statuteIndexTree instr_440 = [] := by decide +kernel
theorem instr_440_defrefs : defRefFaults instr_440 = [] := by decide +kernel
theorem instr_440_dup_secs : duplicateSectionKeys instr_440 = [] := by decide +kernel
theorem instr_440_dup_subs : duplicateSubPaths instr_440 = [] := by decide +kernel
theorem instr_440_body_gaps : bodySectionGaps instr_440 = [] := by decide +kernel

-- ACT-LXIV-1975: Malaria Eradication Board (Repeal) Act, 1975
def instr_441_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_441_defs : List String :=
  []
def instr_441_internalRefs : List InternalRef :=
  [⟨"body:2", "2", "2", 1, 1, "body"⟩]
def instr_441_externalRefs : List (String × String × Nat) :=
  [("body:2", "Malaria Eradication Board Ordinance, 1961", 962)]
def instr_441_defRefs : List (String × String × Nat) :=
  []
def instr_441 : Instr :=
  { code := "ACT-LXIV-1975",
    title := "Malaria Eradication Board (Repeal) Act, 1975",
    year := 1975,
    sections := instr_441_sections,
    defs := instr_441_defs,
    internalRefs := instr_441_internalRefs,
    externalRefs := instr_441_externalRefs,
    defRefs := instr_441_defRefs }
theorem instr_441_missing_sec : internalMissingSectionFaults instr_441 = [] := by decide +kernel
theorem instr_441_omitted_sec : internalOmittedSectionFaults instr_441 = [] := by decide +kernel
theorem instr_441_missing_sub : internalMissingSubFaults instr_441 = [] := by decide +kernel
theorem instr_441_omitted_sub : internalOmittedSubFaults instr_441 = [] := by decide +kernel
theorem instr_441_external : externalFaults statuteIndex statuteIndexTree instr_441 = [("body:2", "Malaria Eradication Board Ordinance, 1961")] := by decide +kernel
theorem instr_441_defrefs : defRefFaults instr_441 = [] := by decide +kernel
theorem instr_441_dup_secs : duplicateSectionKeys instr_441 = [] := by decide +kernel
theorem instr_441_dup_subs : duplicateSubPaths instr_441 = [] := by decide +kernel
theorem instr_441_body_gaps : bodySectionGaps instr_441 = [] := by decide +kernel

-- ORD-II-1979: Managed Cement Establishments (Payment to Corporation) Ordinance, 1979
def instr_442_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Corporation", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:unit", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩]
def instr_442_defs : List String :=
  ["Corporation", "unit"]
def instr_442_internalRefs : List InternalRef :=
  []
def instr_442_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Act, 1913", 962), ("body:2", "Economic Reforms Order, 1972", 962), ("body:2", "ACT-XXVIII-1974", 578), ("body:2", "ACT-VII-1975", 225), ("body:4", "Income-tax Ordinance, 1979", 962)]
def instr_442_defRefs : List (String × String × Nat) :=
  []
def instr_442 : Instr :=
  { code := "ORD-II-1979",
    title := "Managed Cement Establishments (Payment to Corporation) Ordinance, 1979",
    year := 1979,
    sections := instr_442_sections,
    defs := instr_442_defs,
    internalRefs := instr_442_internalRefs,
    externalRefs := instr_442_externalRefs,
    defRefs := instr_442_defRefs }
theorem instr_442_missing_sec : internalMissingSectionFaults instr_442 = [] := by decide +kernel
theorem instr_442_omitted_sec : internalOmittedSectionFaults instr_442 = [] := by decide +kernel
theorem instr_442_missing_sub : internalMissingSubFaults instr_442 = [] := by decide +kernel
theorem instr_442_omitted_sub : internalOmittedSubFaults instr_442 = [] := by decide +kernel
theorem instr_442_external : externalFaults statuteIndex statuteIndexTree instr_442 = [("body:2", "Companies Act, 1913"), ("body:2", "Economic Reforms Order, 1972"), ("body:4", "Income-tax Ordinance, 1979")] := by decide +kernel
theorem instr_442_defrefs : defRefFaults instr_442 = [] := by decide +kernel
theorem instr_442_dup_secs : duplicateSectionKeys instr_442 = [] := by decide +kernel
theorem instr_442_dup_subs : duplicateSubPaths instr_442 = [] := by decide +kernel
theorem instr_442_body_gaps : bodySectionGaps instr_442 = [] := by decide +kernel

-- ACT-V-1938: Manoeuvres, Field Firing and Artillery Practice Act, 1938
def instr_443_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"def:classification firing", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:classification range", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:field firing", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:notified area", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩]
def instr_443_defs : List String :=
  ["classification firing", "classification range", "field firing", "notified area"]
def instr_443_internalRefs : List InternalRef :=
  [⟨"body:2", "13", "", 13, 3, "body"⟩, ⟨"body:2", "2", "1", 1, 0, "body"⟩, ⟨"body:2", "2", "2", 1, 1, "body"⟩, ⟨"body:3", "2", "1", 1, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:5", "2", "", 1, 3, "body"⟩, ⟨"body:6", "5", "", 4, 0, "body"⟩, ⟨"body:6", "5", "", 4, 0, "body"⟩, ⟨"body:7", "2", "1", 1, 0, "body"⟩, ⟨"body:8", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "13", "", 13, 3, "body"⟩, ⟨"body:9", "9", "2", 8, 1, "body"⟩, ⟨"body:9", "9", "3", 8, 2, "body"⟩, ⟨"body:10", "9", "2", 8, 1, "body"⟩, ⟨"body:10", "3", "", 2, 5, "body"⟩, ⟨"body:10", "4", "", 3, 0, "body"⟩, ⟨"body:10", "3", "", 2, 5, "body"⟩, ⟨"body:10", "3", "2", 2, 4, "body"⟩, ⟨"body:10", "10", "2", 9, 4, "body"⟩, ⟨"body:10A", "10A", "1", 10, 0, "body"⟩, ⟨"body:11", "5", "", 4, 0, "body"⟩, ⟨"body:11", "6", "", 5, 7, "body"⟩, ⟨"body:11", "10A", "2", 10, 1, "body"⟩, ⟨"body:11", "13", "", 13, 3, "body"⟩, ⟨"body:12", "9", "2", 8, 1, "body"⟩, ⟨"body:12", "10A", "2", 10, 1, "body"⟩, ⟨"body:13", "2", "2", 1, 1, "body"⟩, ⟨"body:13", "9", "3", 8, 2, "body"⟩, ⟨"body:13", "6", "", 5, 7, "body"⟩, ⟨"body:13", "6", "", 5, 7, "body"⟩]
def instr_443_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-VII-1976", 226)]
def instr_443_defRefs : List (String × String × Nat) :=
  []
def instr_443 : Instr :=
  { code := "ACT-V-1938",
    title := "Manoeuvres, Field Firing and Artillery Practice Act, 1938",
    year := 1938,
    sections := instr_443_sections,
    defs := instr_443_defs,
    internalRefs := instr_443_internalRefs,
    externalRefs := instr_443_externalRefs,
    defRefs := instr_443_defRefs }
theorem instr_443_missing_sec : internalMissingSectionFaults instr_443 = [] := by decide +kernel
theorem instr_443_omitted_sec : internalOmittedSectionFaults instr_443 = [] := by decide +kernel
theorem instr_443_missing_sub : internalMissingSubFaults instr_443 = [] := by decide +kernel
theorem instr_443_omitted_sub : internalOmittedSubFaults instr_443 = [] := by decide +kernel
theorem instr_443_external : externalFaults statuteIndex statuteIndexTree instr_443 = [] := by decide +kernel
theorem instr_443_defrefs : defRefFaults instr_443 = [] := by decide +kernel
theorem instr_443_dup_secs : duplicateSectionKeys instr_443 = [] := by decide +kernel
theorem instr_443_dup_subs : duplicateSubPaths instr_443 = [] := by decide +kernel
theorem instr_443_body_gaps : bodySectionGaps instr_443 = [] := by decide +kernel

-- ACT-V-2018: Marine Insurance Act, 2018
def instr_444_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:freight", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:marine insurance", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:maritime perils", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:moveables", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:policy", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:ship", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, []⟩]
def instr_444_sections_1 : List Section :=
  [⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, []⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, []⟩,
   ⟨"body", "76", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "79", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "81", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "82", .inForce, []⟩,
   ⟨"body", "83", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, []⟩,
   ⟨"body", "85", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "86", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "87", .inForce, []⟩,
   ⟨"body", "88", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "89", .inForce, []⟩,
   ⟨"body", "90", .inForce, []⟩,
   ⟨"body", "91", .inForce, []⟩,
   ⟨"body", "92", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "93", .inForce, []⟩,
   ⟨"body", "94", .inForce, []⟩,
   ⟨"body", "95", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "96", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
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
def instr_444_sections : List Section :=
  instr_444_sections_0 ++ (instr_444_sections_1)
def instr_444_defs : List String :=
  ["Commission", "freight", "marine insurance", "maritime perils", "moveables", "policy", "ship"]
def instr_444_internalRefs : List InternalRef :=
  [⟨"body:6", "7", "", 6, 2, "body"⟩, ⟨"body:20", "19", "6/c", 18, 16, "body"⟩, ⟨"body:20", "19", "6/d", 18, 17, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:34", "34", "1", 33, 0, "body"⟩]
def instr_444_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLII-1997", 389), ("body:2", "Insurance Ordinance, 2000", 962), ("body:91", "ACT-IV-1882", 76), ("body:92", "ACT-IV-1882", 76), ("body:92", "ACT-IV-1882", 76)]
def instr_444_defRefs : List (String × String × Nat) :=
  []
def instr_444 : Instr :=
  { code := "ACT-V-2018",
    title := "Marine Insurance Act, 2018",
    year := 2018,
    sections := instr_444_sections,
    defs := instr_444_defs,
    internalRefs := instr_444_internalRefs,
    externalRefs := instr_444_externalRefs,
    defRefs := instr_444_defRefs }
theorem instr_444_missing_sec : internalMissingSectionFaults instr_444 = [] := by decide +kernel
theorem instr_444_omitted_sec : internalOmittedSectionFaults instr_444 = [] := by decide +kernel
theorem instr_444_missing_sub : internalMissingSubFaults instr_444 = [] := by decide +kernel
theorem instr_444_omitted_sub : internalOmittedSubFaults instr_444 = [] := by decide +kernel
theorem instr_444_external : externalFaults statuteIndex statuteIndexTree instr_444 = [("body:2", "Insurance Ordinance, 2000")] := by decide +kernel
theorem instr_444_defrefs : defRefFaults instr_444 = [] := by decide +kernel
theorem instr_444_dup_secs : duplicateSectionKeys instr_444 = [] := by decide +kernel
def instr_444_dup_subs_expected_0 : List (String × String) := []
theorem instr_444_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_444_sections_0, [], [], [], []⟩ = instr_444_dup_subs_expected_0 := by decide +kernel
def instr_444_dup_subs_expected_1 : List (String × String) := []
theorem instr_444_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_444_sections_1, [], [], [], []⟩ = instr_444_dup_subs_expected_1 := by decide +kernel
theorem instr_444_dup_subs : duplicateSubPaths instr_444 = instr_444_dup_subs_expected_0 ++ (instr_444_dup_subs_expected_1) := ((splitDupSub instr_444_sections_0 (instr_444_sections_1)).trans (appEq instr_444_dup_subs_0 instr_444_dup_subs_1))
theorem instr_444_body_gaps : bodySectionGaps instr_444 = [] := by decide +kernel

-- ACT-X-1994: Maritime Security Agency, Act, 1994
def instr_445_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Agency", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Commanding Officer", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Director-General", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:establishment", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:maritime interests of Pakistan", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:Maritime Zones", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:member of the staff", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:officer", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩]
def instr_445_defs : List String :=
  ["Agency", "Commanding Officer", "Director-General", "establishment", "maritime interests of Pakistan", "Maritime Zones", "member of the staff", "officer", "prescribed", "regulations", "rules"]
def instr_445_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 8, "body"⟩, ⟨"body:2", "3", "2", 2, 1, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:15", "16", "2", 15, 1, "body"⟩, ⟨"body:15", "16", "", 15, 4, "body"⟩, ⟨"body:15", "17", "", 16, 0, "body"⟩, ⟨"body:18", "18", "2/c", 17, 4, "body"⟩]
def instr_445_externalRefs : List (String × String × Nat) :=
  [("body:2", "Territorial Waters and Maritime Zones Act, 1976", 962), ("body:2", "ORD-XXXV-1961", 933), ("body:9", "ORD-XXXV-1961", 933), ("body:9", "ACT-XXXIX-1952", 632), ("body:9", "ACT-VI-1953", 199), ("body:9", "ACT-XIX-1923", 358), ("body:9", "ACT-LXXI-1973", 151), ("body:11", "ACT-IV-1969", 87), ("body:11", "ACT-XXXII-1975", 612), ("body:11", "ACT-V-1861", 161), ("body:11", "ACT-V-1898", 164), ("body:15", "Offences Against (Enforcement of Hudood) Ordinance, 1979", 962), ("body:15", "ORD-VII-1979", 765), ("body:15", "ORD-VIII-1979", 770), ("body:15", "ORD-XVIII-1980", 847), ("body:15", "PO-4-1979", 959), ("body:16", "ACT-XLV-1860", 399), ("body:16", "ACT-V-1898", 164), ("body:16", "ACT-XLV-1860", 399), ("body:16", "ACT-XLV-1860", 399)]
def instr_445_defRefs : List (String × String × Nat) :=
  []
def instr_445 : Instr :=
  { code := "ACT-X-1994",
    title := "Maritime Security Agency, Act, 1994",
    year := 1994,
    sections := instr_445_sections,
    defs := instr_445_defs,
    internalRefs := instr_445_internalRefs,
    externalRefs := instr_445_externalRefs,
    defRefs := instr_445_defRefs }
theorem instr_445_missing_sec : internalMissingSectionFaults instr_445 = [] := by decide +kernel
theorem instr_445_omitted_sec : internalOmittedSectionFaults instr_445 = [] := by decide +kernel
theorem instr_445_missing_sub : internalMissingSubFaults instr_445 = [] := by decide +kernel
theorem instr_445_omitted_sub : internalOmittedSubFaults instr_445 = [] := by decide +kernel
theorem instr_445_external : externalFaults statuteIndex statuteIndexTree instr_445 = [("body:2", "Territorial Waters and Maritime Zones Act, 1976"), ("body:15", "Offences Against (Enforcement of Hudood) Ordinance, 1979")] := by decide +kernel
theorem instr_445_defrefs : defRefFaults instr_445 = [] := by decide +kernel
theorem instr_445_dup_secs : duplicateSectionKeys instr_445 = [] := by decide +kernel
theorem instr_445_dup_subs : duplicateSubPaths instr_445 = [("body:2", "1/f")] := by decide +kernel
theorem instr_445_body_gaps : bodySectionGaps instr_445 = [] := by decide +kernel

-- ORD-LXXXIX-2002: Marketing Of Petroleum Products (Federal Control) (Repeal) Ordinance, 2002
def instr_446_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Act", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Board of Directors", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Board of Management", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Companies Ordinance", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:effective date", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Order", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:PSO", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:Managing Director", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:Monopolies Ordinance", .inForce⟩, ⟨"1/n", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_446_defs : List String :=
  ["Act", "Board", "Board of Directors", "Board of Management", "Companies Ordinance", "effective date", "Order", "PSO", "Managing Director", "Monopolies Ordinance"]
def instr_446_internalRefs : List InternalRef :=
  [⟨"body:1", "3", "", 2, 3, "body"⟩, ⟨"body:1", "7", "", 6, 3, "body"⟩, ⟨"body:2", "4", "", 3, 4, "body"⟩, ⟨"body:2", "3", "2", 2, 1, "body"⟩, ⟨"body:4", "6", "", 5, 1, "body"⟩, ⟨"body:5", "6", "", 5, 1, "body"⟩, ⟨"body:5", "6", "", 5, 1, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩]
def instr_446_externalRefs : List (String × String × Nat) :=
  [("body:2", "Marketing of Petroleum Products (Federal Control) Act, 1974", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Monopolies and Restrictive Trade Practices (Control and Prevention) Ordinance, 1970", 962), ("body:2", "ORD-LII-2000", 714), ("body:3", "ORD-LII-2000", 714)]
def instr_446_defRefs : List (String × String × Nat) :=
  []
def instr_446 : Instr :=
  { code := "ORD-LXXXIX-2002",
    title := "Marketing Of Petroleum Products (Federal Control) (Repeal) Ordinance, 2002",
    year := 2002,
    sections := instr_446_sections,
    defs := instr_446_defs,
    internalRefs := instr_446_internalRefs,
    externalRefs := instr_446_externalRefs,
    defRefs := instr_446_defRefs }
theorem instr_446_missing_sec : internalMissingSectionFaults instr_446 = [] := by decide +kernel
theorem instr_446_omitted_sec : internalOmittedSectionFaults instr_446 = [] := by decide +kernel
theorem instr_446_missing_sub : internalMissingSubFaults instr_446 = [] := by decide +kernel
theorem instr_446_omitted_sub : internalOmittedSubFaults instr_446 = [] := by decide +kernel
theorem instr_446_external : externalFaults statuteIndex statuteIndexTree instr_446 = [("body:2", "Marketing of Petroleum Products (Federal Control) Act, 1974"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Monopolies and Restrictive Trade Practices (Control and Prevention) Ordinance, 1970")] := by decide +kernel
theorem instr_446_defrefs : defRefFaults instr_446 = [] := by decide +kernel
theorem instr_446_dup_secs : duplicateSectionKeys instr_446 = [] := by decide +kernel
theorem instr_446_dup_subs : duplicateSubPaths instr_446 = [] := by decide +kernel
theorem instr_446_body_gaps : bodySectionGaps instr_446 = [] := by decide +kernel

-- ORD-III-1999: Marriage Functions (Ostentatious Displays) Ordinance, 1999
def instr_447_sections : List Section :=
  []
def instr_447_defs : List String :=
  []
def instr_447_internalRefs : List InternalRef :=
  []
def instr_447_externalRefs : List (String × String × Nat) :=
  []
def instr_447_defRefs : List (String × String × Nat) :=
  []
def instr_447 : Instr :=
  { code := "ORD-III-1999",
    title := "Marriage Functions (Ostentatious Displays) Ordinance, 1999",
    year := 1999,
    sections := instr_447_sections,
    defs := instr_447_defs,
    internalRefs := instr_447_internalRefs,
    externalRefs := instr_447_externalRefs,
    defRefs := instr_447_defRefs }
theorem instr_447_missing_sec : internalMissingSectionFaults instr_447 = [] := by decide +kernel
theorem instr_447_omitted_sec : internalOmittedSectionFaults instr_447 = [] := by decide +kernel
theorem instr_447_missing_sub : internalMissingSubFaults instr_447 = [] := by decide +kernel
theorem instr_447_omitted_sub : internalOmittedSubFaults instr_447 = [] := by decide +kernel
theorem instr_447_external : externalFaults statuteIndex statuteIndexTree instr_447 = [] := by decide +kernel
theorem instr_447_defrefs : defRefFaults instr_447 = [] := by decide +kernel
theorem instr_447_dup_secs : duplicateSectionKeys instr_447 = [] := by decide +kernel
theorem instr_447_dup_subs : duplicateSubPaths instr_447 = [] := by decide +kernel
theorem instr_447_body_gaps : bodySectionGaps instr_447 = [] := by decide +kernel

-- ORD-II-2000: Marriage Functions (Prohibition of Ostentatious Displays and Wasteful Expenses) Ordinance, 2000
def instr_448_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:marriage", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_448_defs : List String :=
  ["marriage"]
def instr_448_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "2", 2, 4, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:6", "3", "", 2, 5, "body"⟩, ⟨"body:6", "4", "", 3, 2, "body"⟩, ⟨"body:6", "5", "", 4, 0, "body"⟩]
def instr_448_externalRefs : List (String × String × Nat) :=
  [("body:7", "ACT-V-1898", 164)]
def instr_448_defRefs : List (String × String × Nat) :=
  []
def instr_448 : Instr :=
  { code := "ORD-II-2000",
    title := "Marriage Functions (Prohibition of Ostentatious Displays and Wasteful Expenses) Ordinance, 2000",
    year := 2000,
    sections := instr_448_sections,
    defs := instr_448_defs,
    internalRefs := instr_448_internalRefs,
    externalRefs := instr_448_externalRefs,
    defRefs := instr_448_defRefs }
theorem instr_448_missing_sec : internalMissingSectionFaults instr_448 = [] := by decide +kernel
theorem instr_448_omitted_sec : internalOmittedSectionFaults instr_448 = [] := by decide +kernel
theorem instr_448_missing_sub : internalMissingSubFaults instr_448 = [] := by decide +kernel
theorem instr_448_omitted_sub : internalOmittedSubFaults instr_448 = [] := by decide +kernel
theorem instr_448_external : externalFaults statuteIndex statuteIndexTree instr_448 = [] := by decide +kernel
theorem instr_448_defrefs : defRefFaults instr_448 = [] := by decide +kernel
theorem instr_448_dup_secs : duplicateSectionKeys instr_448 = [] := by decide +kernel
theorem instr_448_dup_subs : duplicateSubPaths instr_448 = [] := by decide +kernel
theorem instr_448_body_gaps : bodySectionGaps instr_448 = [] := by decide +kernel

-- ACT-II-1892: Marriages Validation Act, 1892
def instr_449_sections : List Section :=
  [⟨"body", "1", .repealed, []⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩]
def instr_449_defs : List String :=
  []
def instr_449_internalRefs : List InternalRef :=
  []
def instr_449_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XV-1872", 411), ("body:3", "ACT-XV-1872", 411), ("body:5", "ACT-XV-1872", 411), ("body:5", "Indian Marriage Act 1865", 962)]
def instr_449_defRefs : List (String × String × Nat) :=
  []
def instr_449 : Instr :=
  { code := "ACT-II-1892",
    title := "Marriages Validation Act, 1892",
    year := 1892,
    sections := instr_449_sections,
    defs := instr_449_defs,
    internalRefs := instr_449_internalRefs,
    externalRefs := instr_449_externalRefs,
    defRefs := instr_449_defRefs }
theorem instr_449_missing_sec : internalMissingSectionFaults instr_449 = [] := by decide +kernel
theorem instr_449_omitted_sec : internalOmittedSectionFaults instr_449 = [] := by decide +kernel
theorem instr_449_missing_sub : internalMissingSubFaults instr_449 = [] := by decide +kernel
theorem instr_449_omitted_sub : internalOmittedSubFaults instr_449 = [] := by decide +kernel
theorem instr_449_external : externalFaults statuteIndex statuteIndexTree instr_449 = [("body:5", "Indian Marriage Act 1865")] := by decide +kernel
theorem instr_449_defrefs : defRefFaults instr_449 = [] := by decide +kernel
theorem instr_449_dup_secs : duplicateSectionKeys instr_449 = [] := by decide +kernel
theorem instr_449_dup_subs : duplicateSubPaths instr_449 = [] := by decide +kernel
theorem instr_449_body_gaps : bodySectionGaps instr_449 = [] := by decide +kernel

-- ACT-III-1874: Married Women's Property Act, 1874
def instr_450_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .repealed, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩]
def instr_450_defs : List String :=
  []
def instr_450_internalRefs : List InternalRef :=
  [⟨"body:6", "2", "", 1, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩]
def instr_450_externalRefs : List (String × String × Nat) :=
  [("body:6", "ACT-II-1913", 29), ("body:7", "ACT-XXXIX-1925", 630)]
def instr_450_defRefs : List (String × String × Nat) :=
  []
def instr_450 : Instr :=
  { code := "ACT-III-1874",
    title := "Married Women's Property Act, 1874",
    year := 1874,
    sections := instr_450_sections,
    defs := instr_450_defs,
    internalRefs := instr_450_internalRefs,
    externalRefs := instr_450_externalRefs,
    defRefs := instr_450_defRefs }
theorem instr_450_missing_sec : internalMissingSectionFaults instr_450 = [] := by decide +kernel
theorem instr_450_omitted_sec : internalOmittedSectionFaults instr_450 = [] := by decide +kernel
theorem instr_450_missing_sub : internalMissingSubFaults instr_450 = [] := by decide +kernel
theorem instr_450_omitted_sub : internalOmittedSubFaults instr_450 = [] := by decide +kernel
theorem instr_450_external : externalFaults statuteIndex statuteIndexTree instr_450 = [] := by decide +kernel
theorem instr_450_defrefs : defRefFaults instr_450 = [] := by decide +kernel
theorem instr_450_dup_secs : duplicateSectionKeys instr_450 = [] := by decide +kernel
theorem instr_450_dup_subs : duplicateSubPaths instr_450 = [] := by decide +kernel
theorem instr_450_body_gaps : bodySectionGaps instr_450 = [] := by decide +kernel

-- ACT-VI-1989: Martial Law Regulation No. 60 (Repeal) Act, 1989
def instr_451_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩]
def instr_451_defs : List String :=
  []
def instr_451_internalRefs : List InternalRef :=
  []
def instr_451_externalRefs : List (String × String × Nat) :=
  []
def instr_451_defRefs : List (String × String × Nat) :=
  []
def instr_451 : Instr :=
  { code := "ACT-VI-1989",
    title := "Martial Law Regulation No. 60 (Repeal) Act, 1989",
    year := 1989,
    sections := instr_451_sections,
    defs := instr_451_defs,
    internalRefs := instr_451_internalRefs,
    externalRefs := instr_451_externalRefs,
    defRefs := instr_451_defRefs }
theorem instr_451_missing_sec : internalMissingSectionFaults instr_451 = [] := by decide +kernel
theorem instr_451_omitted_sec : internalOmittedSectionFaults instr_451 = [] := by decide +kernel
theorem instr_451_missing_sub : internalMissingSubFaults instr_451 = [] := by decide +kernel
theorem instr_451_omitted_sub : internalOmittedSubFaults instr_451 = [] := by decide +kernel
theorem instr_451_external : externalFaults statuteIndex statuteIndexTree instr_451 = [] := by decide +kernel
theorem instr_451_defrefs : defRefFaults instr_451 = [] := by decide +kernel
theorem instr_451_dup_secs : duplicateSectionKeys instr_451 = [] := by decide +kernel
theorem instr_451_dup_subs : duplicateSubPaths instr_451 = [] := by decide +kernel
theorem instr_451_body_gaps : bodySectionGaps instr_451 = [] := by decide +kernel

-- ACT-XXXI-2023: Maternity and Paternity Leave Act, 2023
def instr_452_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:employee", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:establishment", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:employer", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩]
def instr_452_defs : List String :=
  ["employee", "establishment", "employer", "prescribed"]
def instr_452_internalRefs : List InternalRef :=
  []
def instr_452_externalRefs : List (String × String × Nat) :=
  []
def instr_452_defRefs : List (String × String × Nat) :=
  []
def instr_452 : Instr :=
  { code := "ACT-XXXI-2023",
    title := "Maternity and Paternity Leave Act, 2023",
    year := 2023,
    sections := instr_452_sections,
    defs := instr_452_defs,
    internalRefs := instr_452_internalRefs,
    externalRefs := instr_452_externalRefs,
    defRefs := instr_452_defRefs }
theorem instr_452_missing_sec : internalMissingSectionFaults instr_452 = [] := by decide +kernel
theorem instr_452_omitted_sec : internalOmittedSectionFaults instr_452 = [] := by decide +kernel
theorem instr_452_missing_sub : internalMissingSubFaults instr_452 = [] := by decide +kernel
theorem instr_452_omitted_sub : internalOmittedSubFaults instr_452 = [] := by decide +kernel
theorem instr_452_external : externalFaults statuteIndex statuteIndexTree instr_452 = [] := by decide +kernel
theorem instr_452_defrefs : defRefFaults instr_452 = [] := by decide +kernel
theorem instr_452_dup_secs : duplicateSectionKeys instr_452 = [] := by decide +kernel
theorem instr_452_dup_subs : duplicateSubPaths instr_452 = [] := by decide +kernel
theorem instr_452_body_gaps : bodySectionGaps instr_452 = [] := by decide +kernel

-- ACT-II-1889: Measures of Length Act, 1889
def instr_453_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩]
def instr_453_defs : List String :=
  []
def instr_453_internalRefs : List InternalRef :=
  []
def instr_453_externalRefs : List (String × String × Nat) :=
  []
def instr_453_defRefs : List (String × String × Nat) :=
  []
def instr_453 : Instr :=
  { code := "ACT-II-1889",
    title := "Measures of Length Act, 1889",
    year := 1889,
    sections := instr_453_sections,
    defs := instr_453_defs,
    internalRefs := instr_453_internalRefs,
    externalRefs := instr_453_externalRefs,
    defRefs := instr_453_defRefs }
theorem instr_453_missing_sec : internalMissingSectionFaults instr_453 = [] := by decide +kernel
theorem instr_453_omitted_sec : internalOmittedSectionFaults instr_453 = [] := by decide +kernel
theorem instr_453_missing_sub : internalMissingSubFaults instr_453 = [] := by decide +kernel
theorem instr_453_omitted_sub : internalOmittedSubFaults instr_453 = [] := by decide +kernel
theorem instr_453_external : externalFaults statuteIndex statuteIndexTree instr_453 = [] := by decide +kernel
theorem instr_453_defrefs : defRefFaults instr_453 = [] := by decide +kernel
theorem instr_453_dup_secs : duplicateSectionKeys instr_453 = [] := by decide +kernel
theorem instr_453_dup_subs : duplicateSubPaths instr_453 = [] := by decide +kernel
theorem instr_453_body_gaps : bodySectionGaps instr_453 = [] := by decide +kernel

-- ORD-XXVI-1982: Medical and Dental Degrees Ordinance, 1982
def instr_454_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:scientific Medical and Dental System", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩]
def instr_454_defs : List String :=
  ["scientific Medical and Dental System"]
def instr_454_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "", 2, 0, "body"⟩, ⟨"body:5", "4", "", 3, 0, "body"⟩, ⟨"body:6", "3", "", 2, 0, "body"⟩]
def instr_454_externalRefs : List (String × String × Nat) :=
  [("body:9", "ACT-V-1898", 164), ("body:10", "Medical Degrees Act, 1916", 962)]
def instr_454_defRefs : List (String × String × Nat) :=
  []
def instr_454 : Instr :=
  { code := "ORD-XXVI-1982",
    title := "Medical and Dental Degrees Ordinance, 1982",
    year := 1982,
    sections := instr_454_sections,
    defs := instr_454_defs,
    internalRefs := instr_454_internalRefs,
    externalRefs := instr_454_externalRefs,
    defRefs := instr_454_defRefs }
theorem instr_454_missing_sec : internalMissingSectionFaults instr_454 = [] := by decide +kernel
theorem instr_454_omitted_sec : internalOmittedSectionFaults instr_454 = [] := by decide +kernel
theorem instr_454_missing_sub : internalMissingSubFaults instr_454 = [] := by decide +kernel
theorem instr_454_omitted_sub : internalOmittedSubFaults instr_454 = [] := by decide +kernel
theorem instr_454_external : externalFaults statuteIndex statuteIndexTree instr_454 = [("body:10", "Medical Degrees Act, 1916")] := by decide +kernel
theorem instr_454_defrefs : defRefFaults instr_454 = [] := by decide +kernel
theorem instr_454_dup_secs : duplicateSectionKeys instr_454 = [] := by decide +kernel
theorem instr_454_dup_subs : duplicateSubPaths instr_454 = [] := by decide +kernel
theorem instr_454_body_gaps : bodySectionGaps instr_454 = [] := by decide +kernel

-- ORD-XIII-1961: Medical Colleges (Governing Bodies) Ordinance, 1961
def instr_455_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Governing Body", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Medical College", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:member", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_455_defs : List String :=
  ["Chairman", "Governing Body", "Medical College", "member"]
def instr_455_internalRefs : List InternalRef :=
  [⟨"body:5", "5", "1", 4, 0, "body"⟩]
def instr_455_externalRefs : List (String × String × Nat) :=
  []
def instr_455_defRefs : List (String × String × Nat) :=
  []
def instr_455 : Instr :=
  { code := "ORD-XIII-1961",
    title := "Medical Colleges (Governing Bodies) Ordinance, 1961",
    year := 1961,
    sections := instr_455_sections,
    defs := instr_455_defs,
    internalRefs := instr_455_internalRefs,
    externalRefs := instr_455_externalRefs,
    defRefs := instr_455_defRefs }
theorem instr_455_missing_sec : internalMissingSectionFaults instr_455 = [] := by decide +kernel
theorem instr_455_omitted_sec : internalOmittedSectionFaults instr_455 = [] := by decide +kernel
theorem instr_455_missing_sub : internalMissingSubFaults instr_455 = [] := by decide +kernel
theorem instr_455_omitted_sub : internalOmittedSubFaults instr_455 = [] := by decide +kernel
theorem instr_455_external : externalFaults statuteIndex statuteIndexTree instr_455 = [] := by decide +kernel
theorem instr_455_defrefs : defRefFaults instr_455 = [] := by decide +kernel
theorem instr_455_dup_secs : duplicateSectionKeys instr_455 = [] := by decide +kernel
theorem instr_455_dup_subs : duplicateSubPaths instr_455 = [] := by decide +kernel
theorem instr_455_body_gaps : bodySectionGaps instr_455 = [] := by decide +kernel

-- ACT-XVI-1992: Medical Officers (Regularization of Appointments) Act, 1992
def instr_456_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:Medical Officers", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩]
def instr_456_defs : List String :=
  ["Medical Officers"]
def instr_456_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "3", 2, 2, "body"⟩]
def instr_456_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-LXXI-1973", 151), ("body:3", "ORD-XLV-1977", 826)]
def instr_456_defRefs : List (String × String × Nat) :=
  []
def instr_456 : Instr :=
  { code := "ACT-XVI-1992",
    title := "Medical Officers (Regularization of Appointments) Act, 1992",
    year := 1992,
    sections := instr_456_sections,
    defs := instr_456_defs,
    internalRefs := instr_456_internalRefs,
    externalRefs := instr_456_externalRefs,
    defRefs := instr_456_defRefs }
theorem instr_456_missing_sec : internalMissingSectionFaults instr_456 = [] := by decide +kernel
theorem instr_456_omitted_sec : internalOmittedSectionFaults instr_456 = [] := by decide +kernel
theorem instr_456_missing_sub : internalMissingSubFaults instr_456 = [] := by decide +kernel
theorem instr_456_omitted_sub : internalOmittedSubFaults instr_456 = [] := by decide +kernel
theorem instr_456_external : externalFaults statuteIndex statuteIndexTree instr_456 = [] := by decide +kernel
theorem instr_456_defrefs : defRefFaults instr_456 = [] := by decide +kernel
theorem instr_456_dup_secs : duplicateSectionKeys instr_456 = [] := by decide +kernel
theorem instr_456_dup_subs : duplicateSubPaths instr_456 = [] := by decide +kernel
theorem instr_456_body_gaps : bodySectionGaps instr_456 = [] := by decide +kernel

-- ORD-IV-1960: Medical Qualifications (Information) Ordinance, 1960
def instr_457_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:Director-General", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch3", "1", .inForce, []⟩,
   ⟨"sch3", "2", .inForce, []⟩,
   ⟨"sch3", "3", .inForce, []⟩,
   ⟨"sch3", "4", .inForce, []⟩,
   ⟨"sch3", "5", .inForce, []⟩,
   ⟨"sch3", "6", .inForce, []⟩,
   ⟨"sch3", "7", .inForce, []⟩,
   ⟨"sch3", "8", .inForce, []⟩,
   ⟨"sch3", "9", .inForce, []⟩,
   ⟨"sch3", "10", .inForce, []⟩,
   ⟨"sch3", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch3", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch3", "13", .inForce, []⟩,
   ⟨"sch3", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩]
def instr_457_defs : List String :=
  ["Director-General"]
def instr_457_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "", 2, 0, "body"⟩]
def instr_457_externalRefs : List (String × String × Nat) :=
  []
def instr_457_defRefs : List (String × String × Nat) :=
  []
def instr_457 : Instr :=
  { code := "ORD-IV-1960",
    title := "Medical Qualifications (Information) Ordinance, 1960",
    year := 1960,
    sections := instr_457_sections,
    defs := instr_457_defs,
    internalRefs := instr_457_internalRefs,
    externalRefs := instr_457_externalRefs,
    defRefs := instr_457_defRefs }
theorem instr_457_missing_sec : internalMissingSectionFaults instr_457 = [] := by decide +kernel
theorem instr_457_omitted_sec : internalOmittedSectionFaults instr_457 = [] := by decide +kernel
theorem instr_457_missing_sub : internalMissingSubFaults instr_457 = [] := by decide +kernel
theorem instr_457_omitted_sub : internalOmittedSubFaults instr_457 = [] := by decide +kernel
theorem instr_457_external : externalFaults statuteIndex statuteIndexTree instr_457 = [] := by decide +kernel
theorem instr_457_defrefs : defRefFaults instr_457 = [] := by decide +kernel
theorem instr_457_dup_secs : duplicateSectionKeys instr_457 = [] := by decide +kernel
theorem instr_457_dup_subs : duplicateSubPaths instr_457 = [] := by decide +kernel
theorem instr_457_body_gaps : bodySectionGaps instr_457 = [] := by decide +kernel

-- ACT-XXXIV-2020: Medical Tribunal Act, 2020.
def instr_458_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Bench", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:members", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Tribunal", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/prov", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩]
def instr_458_defs : List String :=
  ["Bench", "Chairman", "members", "prescribed", "Registrar", "regulations", "rules", "Tribunal"]
def instr_458_internalRefs : List InternalRef :=
  [⟨"body:8", "6", "1", 5, 0, "body"⟩]
def instr_458_externalRefs : List (String × String × Nat) :=
  [("body:6", "Pakistan Nursing Council Act, 1973", 962), ("body:6", "Pakistan Health Research Council Act, 2016", 962), ("body:6", "Ayurvedic and Homeopathic Practitioners Act, 1965", 962), ("body:6", "ACT-XI-1967", 286), ("body:6", "Pakistan Medical and Dental Ordinance, 1962", 962), ("body:6", "Pakistan Medical Commission Ordinance, 2019", 962), ("body:6", "Pakistan Medical and Dental Ordinance, 1962", 962), ("body:6", "Pakistan Medical Commission Ordinance, 2019", 962), ("body:6", "Pakistan Nursing Council Act, 1973", 962), ("body:6", "Pakistan Health Research Council Act, 2016", 962), ("body:6", "Ayurvedic and Homeopathic Practitioners Act, 1965", 962), ("body:6", "ACT-XI-1967", 286), ("body:6", "Pakistan Medical and Dental Ordinance, 1962", 962), ("body:6", "Pakistan Medical Commission Ordinance, 2019", 962), ("body:6", "Pakistan Nursing Council Act, 1973", 962), ("body:6", "Pakistan Health Research Council Act, 2016", 962), ("body:6", "Ayurvedic and Homeopathic Practitioners Act, 1965", 962), ("body:6", "ACT-XI-1967", 286), ("body:6", "ACT-V-1898", 164), ("body:6", "ACT-V-1908", 165), ("body:6", "ACT-V-1908", 165), ("body:6", "ACT-V-1898", 164), ("body:6", "Pakistan Penal Code, 1898", 962), ("body:6", "Pakistan Penal Code, 1898", 962), ("body:6", "ACT-V-1898", 164), ("body:6", "ACT-V-1898", 164), ("body:7", "ACT-XIX-2017", 374), ("body:7", "Registration Act, 1860", 962), ("body:7", "ACT-VII-1925", 220), ("body:7", "ACT-II-1882", 23), ("body:8", "Pakistan Medical and Dental Council Ordinance, 1962", 962), ("body:8", "Pakistan Medical Commission Ordinance, 2019", 962), ("body:8", "Pakistan Nursing Council Act, 1973", 962), ("body:8", "Pakistan Health Research Council Act, 2016", 962), ("body:8", "Ayurvedic and Homeopathic Practitioners Act, 1965", 962), ("body:8", "ACT-XI-1967", 286), ("body:8", "Pakistan Medical and Dental Council Ordinance, 1962", 962), ("body:8", "Pakistan Medical Commission Ordinance, 2019", 962), ("body:8", "Pakistan Nursing Council Act, 1973", 962), ("body:8", "Pakistan Health Research Council Act, 2016", 962), ("body:8", "Ayurvedic and Homeopathic Practitioners Act, 1965", 962), ("body:8", "ACT-XI-1967", 286), ("body:11", "ACT-IX-1908", 106), ("body:11", "ACT-IX-1908", 106), ("body:16", "Medical Tribunal Ordinance, 2019", 962)]
def instr_458_defRefs : List (String × String × Nat) :=
  []
def instr_458 : Instr :=
  { code := "ACT-XXXIV-2020",
    title := "Medical Tribunal Act, 2020.",
    year := 2020,
    sections := instr_458_sections,
    defs := instr_458_defs,
    internalRefs := instr_458_internalRefs,
    externalRefs := instr_458_externalRefs,
    defRefs := instr_458_defRefs }
theorem instr_458_missing_sec : internalMissingSectionFaults instr_458 = [] := by decide +kernel
theorem instr_458_omitted_sec : internalOmittedSectionFaults instr_458 = [] := by decide +kernel
theorem instr_458_missing_sub : internalMissingSubFaults instr_458 = [] := by decide +kernel
theorem instr_458_omitted_sub : internalOmittedSubFaults instr_458 = [] := by decide +kernel
theorem instr_458_external : externalFaults statuteIndex statuteIndexTree instr_458 = [("body:6", "Pakistan Nursing Council Act, 1973"), ("body:6", "Pakistan Health Research Council Act, 2016"), ("body:6", "Ayurvedic and Homeopathic Practitioners Act, 1965"), ("body:6", "Pakistan Medical and Dental Ordinance, 1962"), ("body:6", "Pakistan Medical Commission Ordinance, 2019"), ("body:6", "Pakistan Medical and Dental Ordinance, 1962"), ("body:6", "Pakistan Medical Commission Ordinance, 2019"), ("body:6", "Pakistan Nursing Council Act, 1973"), ("body:6", "Pakistan Health Research Council Act, 2016"), ("body:6", "Ayurvedic and Homeopathic Practitioners Act, 1965"), ("body:6", "Pakistan Medical and Dental Ordinance, 1962"), ("body:6", "Pakistan Medical Commission Ordinance, 2019"), ("body:6", "Pakistan Nursing Council Act, 1973"), ("body:6", "Pakistan Health Research Council Act, 2016"), ("body:6", "Ayurvedic and Homeopathic Practitioners Act, 1965"), ("body:6", "Pakistan Penal Code, 1898"), ("body:6", "Pakistan Penal Code, 1898"), ("body:7", "Registration Act, 1860"), ("body:8", "Pakistan Medical and Dental Council Ordinance, 1962"), ("body:8", "Pakistan Medical Commission Ordinance, 2019"), ("body:8", "Pakistan Nursing Council Act, 1973"), ("body:8", "Pakistan Health Research Council Act, 2016"), ("body:8", "Ayurvedic and Homeopathic Practitioners Act, 1965"), ("body:8", "Pakistan Medical and Dental Council Ordinance, 1962"), ("body:8", "Pakistan Medical Commission Ordinance, 2019"), ("body:8", "Pakistan Nursing Council Act, 1973"), ("body:8", "Pakistan Health Research Council Act, 2016"), ("body:8", "Ayurvedic and Homeopathic Practitioners Act, 1965"), ("body:16", "Medical Tribunal Ordinance, 2019")] := by decide +kernel
theorem instr_458_defrefs : defRefFaults instr_458 = [] := by decide +kernel
theorem instr_458_dup_secs : duplicateSectionKeys instr_458 = [] := by decide +kernel
theorem instr_458_dup_subs : duplicateSubPaths instr_458 = [] := by decide +kernel
theorem instr_458_body_gaps : bodySectionGaps instr_458 = [] := by decide +kernel

-- ACT-XX-2023: Members of Majlis-e-Shoora (Parliament) Immunities and Privileges Act, 2023
def instr_459_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Assembly", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Senate", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:session", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Speaker", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩]
def instr_459_defs : List String :=
  ["Assembly", "Chairman", "member", "Senate", "session", "Speaker"]
def instr_459_internalRefs : List InternalRef :=
  [⟨"body:7", "7", "1", 6, 0, "body"⟩]
def instr_459_externalRefs : List (String × String × Nat) :=
  []
def instr_459_defRefs : List (String × String × Nat) :=
  []
def instr_459 : Instr :=
  { code := "ACT-XX-2023",
    title := "Members of Majlis-e-Shoora (Parliament) Immunities and Privileges Act, 2023",
    year := 2023,
    sections := instr_459_sections,
    defs := instr_459_defs,
    internalRefs := instr_459_internalRefs,
    externalRefs := instr_459_externalRefs,
    defRefs := instr_459_defRefs }
theorem instr_459_missing_sec : internalMissingSectionFaults instr_459 = [] := by decide +kernel
theorem instr_459_omitted_sec : internalOmittedSectionFaults instr_459 = [] := by decide +kernel
theorem instr_459_missing_sub : internalMissingSubFaults instr_459 = [] := by decide +kernel
theorem instr_459_omitted_sub : internalOmittedSubFaults instr_459 = [] := by decide +kernel
theorem instr_459_external : externalFaults statuteIndex statuteIndexTree instr_459 = [] := by decide +kernel
theorem instr_459_defrefs : defRefFaults instr_459 = [] := by decide +kernel
theorem instr_459_dup_secs : duplicateSectionKeys instr_459 = [] := by decide +kernel
theorem instr_459_dup_subs : duplicateSubPaths instr_459 = [] := by decide +kernel
theorem instr_459_body_gaps : bodySectionGaps instr_459 = [] := by decide +kernel

-- ACT-XXVII-1974: Members of Parliament (Salaries and Allowances) Act, 1974
def instr_460_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Assembly", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:committee", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:House", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Joint sitting", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Leader of the House", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Leader of the Opposition", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:members", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"g/ii", .inForce⟩, ⟨"g/iii", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:session", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:year", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "4A", .inForce, []⟩,
   ⟨"body", "4B", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2A/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"4", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "11A", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"e/iii", .inForce⟩, ⟨"e/iv", .inForce⟩, ⟨"f", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "14A", .inForce, []⟩,
   ⟨"body", "14B", .inForce, []⟩,
   ⟨"body", "14C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "15", .omitted, []⟩]
def instr_460_defs : List String :=
  ["Assembly", "committee", "House", "Joint sitting", "Leader of the House", "Leader of the Opposition", "members", "session", "year"]
def instr_460_internalRefs : List InternalRef :=
  [⟨"body:4", "9", "", 10, 0, "body"⟩, ⟨"body:6", "4", "", 3, 6, "body"⟩, ⟨"body:6", "9", "", 10, 0, "body"⟩, ⟨"body:7", "4", "", 3, 6, "body"⟩, ⟨"body:7", "9", "", 10, 0, "body"⟩, ⟨"body:7", "6", "", 7, 4, "body"⟩, ⟨"body:10", "10", "1", 11, 0, "body"⟩, ⟨"body:10", "10", "1", 11, 0, "body"⟩, ⟨"body:10", "10", "2", 11, 2, "body"⟩, ⟨"body:10", "10", "1", 11, 0, "body"⟩, ⟨"body:10", "10", "2A", 11, 3, "body"⟩, ⟨"body:10", "10", "1", 11, 0, "body"⟩, ⟨"body:10", "10", "2A", 11, 3, "body"⟩]
def instr_460_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:13", "ACT-LXII-1975", 141)]
def instr_460_defRefs : List (String × String × Nat) :=
  []
def instr_460 : Instr :=
  { code := "ACT-XXVII-1974",
    title := "Members of Parliament (Salaries and Allowances) Act, 1974",
    year := 1974,
    sections := instr_460_sections,
    defs := instr_460_defs,
    internalRefs := instr_460_internalRefs,
    externalRefs := instr_460_externalRefs,
    defRefs := instr_460_defRefs }
theorem instr_460_missing_sec : internalMissingSectionFaults instr_460 = [] := by decide +kernel
theorem instr_460_omitted_sec : internalOmittedSectionFaults instr_460 = [] := by decide +kernel
theorem instr_460_missing_sub : internalMissingSubFaults instr_460 = [] := by decide +kernel
theorem instr_460_omitted_sub : internalOmittedSubFaults instr_460 = [] := by decide +kernel
theorem instr_460_external : externalFaults statuteIndex statuteIndexTree instr_460 = [("body:2", "the Constitution")] := by decide +kernel
theorem instr_460_defrefs : defRefFaults instr_460 = [] := by decide +kernel
theorem instr_460_dup_secs : duplicateSectionKeys instr_460 = [] := by decide +kernel
theorem instr_460_dup_subs : duplicateSubPaths instr_460 = [("body:10", "2A")] := by decide +kernel
theorem instr_460_body_gaps : bodySectionGaps instr_460 = [] := by decide +kernel

-- ACT-XIX-1976: Members of Parliament and Provincial Assemblies (Exemption of Advisers from Disqualification) Act, 1976
def instr_461_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "3", .omitted, []⟩]
def instr_461_defs : List String :=
  []
def instr_461_internalRefs : List InternalRef :=
  []
def instr_461_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962)]
def instr_461_defRefs : List (String × String × Nat) :=
  []
def instr_461 : Instr :=
  { code := "ACT-XIX-1976",
    title := "Members of Parliament and Provincial Assemblies (Exemption of Advisers from Disqualification) Act, 1976",
    year := 1976,
    sections := instr_461_sections,
    defs := instr_461_defs,
    internalRefs := instr_461_internalRefs,
    externalRefs := instr_461_externalRefs,
    defRefs := instr_461_defRefs }
theorem instr_461_missing_sec : internalMissingSectionFaults instr_461 = [] := by decide +kernel
theorem instr_461_omitted_sec : internalOmittedSectionFaults instr_461 = [] := by decide +kernel
theorem instr_461_missing_sub : internalMissingSubFaults instr_461 = [] := by decide +kernel
theorem instr_461_omitted_sub : internalOmittedSubFaults instr_461 = [] := by decide +kernel
theorem instr_461_external : externalFaults statuteIndex statuteIndexTree instr_461 = [("body:2", "the Constitution"), ("body:2", "the Constitution")] := by decide +kernel
theorem instr_461_defrefs : defRefFaults instr_461 = [] := by decide +kernel
theorem instr_461_dup_secs : duplicateSectionKeys instr_461 = [] := by decide +kernel
theorem instr_461_dup_subs : duplicateSubPaths instr_461 = [] := by decide +kernel
theorem instr_461_body_gaps : bodySectionGaps instr_461 = [] := by decide +kernel

-- ACT-XLII-2016: Members of the Election Commission (Salary, Allowances, Perks and Privileges) Act, 2016
def instr_462_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:Member", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩]
def instr_462_defs : List String :=
  ["Member"]
def instr_462_internalRefs : List InternalRef :=
  []
def instr_462_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:4", "ACT-XIX-1925", 359)]
def instr_462_defRefs : List (String × String × Nat) :=
  []
def instr_462 : Instr :=
  { code := "ACT-XLII-2016",
    title := "Members of the Election Commission (Salary, Allowances, Perks and Privileges) Act, 2016",
    year := 2016,
    sections := instr_462_sections,
    defs := instr_462_defs,
    internalRefs := instr_462_internalRefs,
    externalRefs := instr_462_externalRefs,
    defRefs := instr_462_defRefs }
theorem instr_462_missing_sec : internalMissingSectionFaults instr_462 = [] := by decide +kernel
theorem instr_462_omitted_sec : internalOmittedSectionFaults instr_462 = [] := by decide +kernel
theorem instr_462_missing_sub : internalMissingSubFaults instr_462 = [] := by decide +kernel
theorem instr_462_omitted_sub : internalOmittedSubFaults instr_462 = [] := by decide +kernel
theorem instr_462_external : externalFaults statuteIndex statuteIndexTree instr_462 = [("body:2", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_462_defrefs : defRefFaults instr_462 = [] := by decide +kernel
theorem instr_462_dup_secs : duplicateSectionKeys instr_462 = [] := by decide +kernel
theorem instr_462_dup_subs : duplicateSubPaths instr_462 = [] := by decide +kernel
theorem instr_462_body_gaps : bodySectionGaps instr_462 = [] := by decide +kernel

-- ORD-IX-1963: Members Of The National Assembly (Exemption From Preventive Detention And Personal Appearance) Ordinance, 1963
def instr_463_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Assembly", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:session", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_463_defs : List String :=
  ["Assembly", "Member", "session"]
def instr_463_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "3", "", 2, 4, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩]
def instr_463_externalRefs : List (String × String × Nat) :=
  []
def instr_463_defRefs : List (String × String × Nat) :=
  []
def instr_463 : Instr :=
  { code := "ORD-IX-1963",
    title := "Members Of The National Assembly (Exemption From Preventive Detention And Personal Appearance) Ordinance, 1963",
    year := 1963,
    sections := instr_463_sections,
    defs := instr_463_defs,
    internalRefs := instr_463_internalRefs,
    externalRefs := instr_463_externalRefs,
    defRefs := instr_463_defRefs }
theorem instr_463_missing_sec : internalMissingSectionFaults instr_463 = [] := by decide +kernel
theorem instr_463_omitted_sec : internalOmittedSectionFaults instr_463 = [] := by decide +kernel
theorem instr_463_missing_sub : internalMissingSubFaults instr_463 = [] := by decide +kernel
theorem instr_463_omitted_sub : internalOmittedSubFaults instr_463 = [] := by decide +kernel
theorem instr_463_external : externalFaults statuteIndex statuteIndexTree instr_463 = [] := by decide +kernel
theorem instr_463_defrefs : defRefFaults instr_463 = [] := by decide +kernel
theorem instr_463_dup_secs : duplicateSectionKeys instr_463 = [] := by decide +kernel
theorem instr_463_dup_subs : duplicateSubPaths instr_463 = [] := by decide +kernel
theorem instr_463_body_gaps : bodySectionGaps instr_463 = [] := by decide +kernel

-- ORD-VIII-2001: Mental Health Ordinance, 2001
def instr_464_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:approved psychiatrist", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Court of Protection", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:health facility", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:hospital management", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:informed consent", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:Magistrate", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:medical officer", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:medical practitioner", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:mental disorder", .inForce⟩, ⟨"1/m/i", .inForce⟩, ⟨"def:mental impairment", .inForce⟩, ⟨"1/m/ii", .inForce⟩, ⟨"def:severe personality disorder", .inForce⟩, ⟨"1/m/iii", .inForce⟩, ⟨"def:severe mental impairment", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:mentally disordered prisoner", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:minor", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:patient", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:place of safety", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:psychiatric facility", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"def:psychiatrist", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"def:relative", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/w", .inForce⟩, ⟨"def:specialized psychiatric treatments", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"def:treatment of mentally disordered person", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"7/e", .inForce⟩, ⟨"7/f", .inForce⟩, ⟨"7/g", .inForce⟩, ⟨"7/h", .inForce⟩, ⟨"7/i", .inForce⟩, ⟨"7/j", .inForce⟩, ⟨"7/k", .inForce⟩, ⟨"7/l", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iii/a", .inForce⟩, ⟨"iii/b", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_464_sections_1 : List Section :=
  [⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩]
def instr_464_sections : List Section :=
  instr_464_sections_0 ++ (instr_464_sections_1)
def instr_464_defs : List String :=
  ["approved psychiatrist", "Authority", "Court of Protection", "Court", "Government", "health facility", "hospital management", "informed consent", "Magistrate", "medical officer", "medical practitioner", "mental disorder", "mental impairment", "severe personality disorder", "severe mental impairment", "mentally disordered prisoner", "minor", "patient", "place of safety", "prescribed", "psychiatric facility", "psychiatrist", "relative", "rules", "specialized psychiatric treatments", "treatment of mentally disordered person"]
def instr_464_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 25, "body"⟩, ⟨"body:2", "2", "1/m/i", 1, 26, "body"⟩, ⟨"body:2", "2", "1/m/ii", 1, 28, "body"⟩, ⟨"body:2", "2", "1/m/iii", 1, 30, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "7", 2, 11, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:9", "10", "", 9, 9, "body"⟩, ⟨"body:9", "11", "", 10, 11, "body"⟩, ⟨"body:9", "12", "", 11, 5, "body"⟩, ⟨"body:9", "13", "", 12, 2, "body"⟩, ⟨"body:10", "10", "4", 9, 6, "body"⟩, ⟨"body:10", "10", "2", 9, 1, "body"⟩, ⟨"body:10", "10", "3", 9, 5, "body"⟩, ⟨"body:10", "10", "2", 9, 1, "body"⟩, ⟨"body:11", "9", "4/b", 8, 3, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩, ⟨"body:12", "11", "", 10, 11, "body"⟩, ⟨"body:12", "11", "", 10, 11, "body"⟩, ⟨"body:12", "17", "", 16, 11, "body"⟩, ⟨"body:14", "51", "", 50, 3, "body"⟩, ⟨"body:15", "15", "3", 14, 2, "body"⟩, ⟨"body:16", "12", "", 11, 5, "body"⟩, ⟨"body:16", "11", "", 10, 11, "body"⟩, ⟨"body:16", "10", "", 9, 9, "body"⟩, ⟨"body:16", "11", "", 10, 11, "body"⟩, ⟨"body:16", "12", "", 11, 5, "body"⟩, ⟨"body:16", "10", "", 9, 9, "body"⟩, ⟨"body:16", "11", "", 10, 11, "body"⟩, ⟨"body:16", "12", "", 11, 5, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "2/a", 16, 9, "body"⟩, ⟨"body:18", "17", "1/e", 16, 5, "body"⟩, ⟨"body:18", "12", "iii", 11, 2, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:18", "18", "2", 17, 1, "body"⟩, ⟨"body:20", "10", "", 9, 9, "body"⟩, ⟨"body:20", "11", "", 10, 11, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:20", "20", "5", 19, 8, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:25", "10", "", 9, 9, "body"⟩, ⟨"body:25", "11", "", 10, 11, "body"⟩, ⟨"body:28", "28", "1", 27, 0, "body"⟩, ⟨"body:30", "30", "1/d", 29, 4, "body"⟩, ⟨"body:30", "30", "1/e", 29, 5, "body"⟩, ⟨"body:31", "30", "3", 29, 8, "body"⟩, ⟨"body:33", "32", "", 31, 0, "body"⟩, ⟨"body:36", "36", "1", 35, 0, "body"⟩, ⟨"body:37", "37", "1", 36, 0, "body"⟩, ⟨"body:37", "37", "3", 36, 2, "body"⟩, ⟨"body:41", "41", "1", 40, 0, "body"⟩, ⟨"body:45", "45", "1", 44, 0, "body"⟩, ⟨"body:48", "48", "1", 47, 0, "body"⟩, ⟨"body:51", "51", "2", 50, 1, "body"⟩, ⟨"body:52", "52", "1", 51, 0, "body"⟩, ⟨"body:52", "52", "2", 51, 1, "body"⟩, ⟨"body:52", "52", "3", 51, 2, "body"⟩, ⟨"body:54", "54", "1", 53, 0, "body"⟩]
def instr_464_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:2", "ACT-V-1898", 164), ("body:2", "ACT-III-1900", 50), ("body:2", "ACT-XXXIX-1952", 632), ("body:2", "ACT-VI-1953", 199), ("body:42", "ACT-IX-1932", 109), ("body:54", "ACT-V-1898", 164), ("body:54", "ACT-V-1898", 164), ("body:54", "ACT-XXXIX-1952", 632), ("body:54", "ACT-VI-1953", 199), ("body:54", "ORD-XXXV-1961", 933), ("body:61", "Lunacy Act, 1912", 962), ("body:61", "Lunacy Act, 1912", 962)]
def instr_464_defRefs : List (String × String × Nat) :=
  []
def instr_464 : Instr :=
  { code := "ORD-VIII-2001",
    title := "Mental Health Ordinance, 2001",
    year := 2001,
    sections := instr_464_sections,
    defs := instr_464_defs,
    internalRefs := instr_464_internalRefs,
    externalRefs := instr_464_externalRefs,
    defRefs := instr_464_defRefs }
theorem instr_464_missing_sec : internalMissingSectionFaults instr_464 = [] := by decide +kernel
theorem instr_464_omitted_sec : internalOmittedSectionFaults instr_464 = [] := by decide +kernel
theorem instr_464_missing_sub : internalMissingSubFaults instr_464 = [] := by decide +kernel
theorem instr_464_omitted_sub : internalOmittedSubFaults instr_464 = [] := by decide +kernel
theorem instr_464_external : externalFaults statuteIndex statuteIndexTree instr_464 = [("body:61", "Lunacy Act, 1912"), ("body:61", "Lunacy Act, 1912")] := by decide +kernel
theorem instr_464_defrefs : defRefFaults instr_464 = [] := by decide +kernel
theorem instr_464_dup_secs : duplicateSectionKeys instr_464 = [] := by decide +kernel
def instr_464_dup_subs_expected_0 : List (String × String) := []
theorem instr_464_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_464_sections_0, [], [], [], []⟩ = instr_464_dup_subs_expected_0 := by decide +kernel
def instr_464_dup_subs_expected_1 : List (String × String) := [("body:54", "1"), ("body:54", "2")]
theorem instr_464_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_464_sections_1, [], [], [], []⟩ = instr_464_dup_subs_expected_1 := by decide +kernel
theorem instr_464_dup_subs : duplicateSubPaths instr_464 = instr_464_dup_subs_expected_0 ++ (instr_464_dup_subs_expected_1) := ((splitDupSub instr_464_sections_0 (instr_464_sections_1)).trans (appEq instr_464_dup_subs_0 instr_464_dup_subs_1))
theorem instr_464_body_gaps : bodySectionGaps instr_464 = [55] := by decide +kernel

-- ACT-IV-1889: Merchandise Marks Act, 1889
def instr_465_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:trade mark", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:trade description", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:goods", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:name", .inForce⟩]⟩,
   ⟨"body", "3", .repealed, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .repealed, []⟩,
   ⟨"body", "11", .repealed, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩]
def instr_465_defs : List String :=
  ["trade mark", "trade description", "goods", "name"]
def instr_465_internalRefs : List InternalRef :=
  [⟨"body:5A", "7", "", 7, 5, "body"⟩, ⟨"body:8", "6", "", 6, 0, "body"⟩, ⟨"body:9", "7", "", 7, 5, "body"⟩, ⟨"body:9", "8", "", 8, 4, "body"⟩, ⟨"body:12", "12", "1", 12, 0, "body"⟩, ⟨"body:16", "16", "1", 16, 0, "body"⟩, ⟨"body:18", "14", "", 14, 2, "body"⟩, ⟨"body:19", "12", "", 12, 2, "body"⟩, ⟨"body:20", "20", "1", 20, 0, "body"⟩, ⟨"body:20", "20", "1", 20, 0, "body"⟩, ⟨"body:20", "20", "2", 20, 1, "body"⟩, ⟨"body:20", "20", "1", 20, 0, "body"⟩, ⟨"body:20", "20", "2", 20, 1, "body"⟩, ⟨"body:20", "20", "1", 20, 0, "body"⟩, ⟨"body:20", "20", "2", 20, 1, "body"⟩, ⟨"body:20", "20", "3", 20, 2, "body"⟩, ⟨"body:20", "20", "4", 20, 3, "body"⟩]
def instr_465_externalRefs : List (String × String × Nat) :=
  [("body:2", "Trade Marks Act, 1940", 962), ("body:5A", "ACT-X-1897", 260), ("body:5A", "ACT-IV-1969", 87), ("body:8", "ACT-XLV-1860", 399), ("body:8", "ACT-XLV-1860", 399), ("body:9", "ACT-XLV-1860", 399), ("body:9", "ACT-XLV-1860", 399), ("body:12", "ACT-XXV-1934", 550), ("body:13", "ACT-IV-1969", 87), ("body:14", "ACT-XLV-1860", 399), ("body:19", "ACT-IV-1969", 87), ("body:22", "ACT-XLV-1860", 399)]
def instr_465_defRefs : List (String × String × Nat) :=
  []
def instr_465 : Instr :=
  { code := "ACT-IV-1889",
    title := "Merchandise Marks Act, 1889",
    year := 1889,
    sections := instr_465_sections,
    defs := instr_465_defs,
    internalRefs := instr_465_internalRefs,
    externalRefs := instr_465_externalRefs,
    defRefs := instr_465_defRefs }
theorem instr_465_missing_sec : internalMissingSectionFaults instr_465 = [] := by decide +kernel
theorem instr_465_omitted_sec : internalOmittedSectionFaults instr_465 = [] := by decide +kernel
theorem instr_465_missing_sub : internalMissingSubFaults instr_465 = [] := by decide +kernel
theorem instr_465_omitted_sub : internalOmittedSubFaults instr_465 = [] := by decide +kernel
theorem instr_465_external : externalFaults statuteIndex statuteIndexTree instr_465 = [("body:2", "Trade Marks Act, 1940")] := by decide +kernel
theorem instr_465_defrefs : defRefFaults instr_465 = [] := by decide +kernel
theorem instr_465_dup_secs : duplicateSectionKeys instr_465 = [] := by decide +kernel
theorem instr_465_dup_subs : duplicateSubPaths instr_465 = [("body:7", "b"), ("body:7", "c")] := by decide +kernel
theorem instr_465_body_gaps : bodySectionGaps instr_465 = [] := by decide +kernel

-- ACT-XI-1855: Mesne Profits and Improvements Act, 1855
def instr_466_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .omitted, []⟩]
def instr_466_defs : List String :=
  []
def instr_466_internalRefs : List InternalRef :=
  []
def instr_466_externalRefs : List (String × String × Nat) :=
  []
def instr_466_defRefs : List (String × String × Nat) :=
  []
def instr_466 : Instr :=
  { code := "ACT-XI-1855",
    title := "Mesne Profits and Improvements Act, 1855",
    year := 1855,
    sections := instr_466_sections,
    defs := instr_466_defs,
    internalRefs := instr_466_internalRefs,
    externalRefs := instr_466_externalRefs,
    defRefs := instr_466_defRefs }
theorem instr_466_missing_sec : internalMissingSectionFaults instr_466 = [] := by decide +kernel
theorem instr_466_omitted_sec : internalOmittedSectionFaults instr_466 = [] := by decide +kernel
theorem instr_466_missing_sub : internalMissingSubFaults instr_466 = [] := by decide +kernel
theorem instr_466_omitted_sub : internalOmittedSubFaults instr_466 = [] := by decide +kernel
theorem instr_466_external : externalFaults statuteIndex statuteIndexTree instr_466 = [] := by decide +kernel
theorem instr_466_defrefs : defRefFaults instr_466 = [] := by decide +kernel
theorem instr_466_dup_secs : duplicateSectionKeys instr_466 = [] := by decide +kernel
theorem instr_466_dup_subs : duplicateSubPaths instr_466 = [] := by decide +kernel
theorem instr_466_body_gaps : bodySectionGaps instr_466 = [] := by decide +kernel

-- ACT-I-1889: Metal Tokens Act, 1889
def instr_467_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:issue", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .repealed, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .repealed, []⟩]
def instr_467_defs : List String :=
  ["issue"]
def instr_467_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "3", "", 2, 0, "body"⟩, ⟨"body:5", "4", "", 3, 7, "body"⟩]
def instr_467_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-V-1898", 164), ("body:6", "ACT-IV-1969", 87), ("body:6", "ACT-IV-1969", 87), ("body:6", "ACT-IV-1969", 87), ("body:8", "ACT-XLV-1860", 399)]
def instr_467_defRefs : List (String × String × Nat) :=
  []
def instr_467 : Instr :=
  { code := "ACT-I-1889",
    title := "Metal Tokens Act, 1889",
    year := 1889,
    sections := instr_467_sections,
    defs := instr_467_defs,
    internalRefs := instr_467_internalRefs,
    externalRefs := instr_467_externalRefs,
    defRefs := instr_467_defRefs }
theorem instr_467_missing_sec : internalMissingSectionFaults instr_467 = [] := by decide +kernel
theorem instr_467_omitted_sec : internalOmittedSectionFaults instr_467 = [] := by decide +kernel
theorem instr_467_missing_sub : internalMissingSubFaults instr_467 = [] := by decide +kernel
theorem instr_467_omitted_sub : internalOmittedSubFaults instr_467 = [] := by decide +kernel
theorem instr_467_external : externalFaults statuteIndex statuteIndexTree instr_467 = [] := by decide +kernel
theorem instr_467_defrefs : defRefFaults instr_467 = [] := by decide +kernel
theorem instr_467_dup_secs : duplicateSectionKeys instr_467 = [] := by decide +kernel
theorem instr_467_dup_subs : duplicateSubPaths instr_467 = [] := by decide +kernel
theorem instr_467_body_gaps : bodySectionGaps instr_467 = [] := by decide +kernel

-- ORD-LV-2001: Microfinance Institutions Ordinance, 2001
def instr_468_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:auditor", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Banking Companies Ordinance", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:company", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:customer", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:deposit", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:depositor", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:license", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:microfinance institution", .inForce⟩, ⟨"i/ia", .inForce⟩, ⟨"def:microfinance bank", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:microfinance services", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:poor persons", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:specified area", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:State Bank", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/y", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "13A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22B", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22D", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "26A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_468_defs : List String :=
  ["auditor", "Banking Companies Ordinance", "company", "customer", "deposit", "depositor", "license", "member", "microfinance institution", "microfinance bank", "microfinance services", "poor persons", "prescribed", "specified area", "State Bank"]
def instr_468_internalRefs : List InternalRef :=
  [⟨"body:2", "6", "", 5, 27, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:7", "7", "4", 6, 3, "body"⟩, ⟨"body:8", "8", "3", 7, 2, "body"⟩, ⟨"body:13A", "12", "2", 11, 1, "body"⟩, ⟨"body:13A", "13", "2", 36, 0, "body"⟩, ⟨"body:13A", "13A", "1/a", 12, 1, "body"⟩, ⟨"body:13A", "13A", "1/b", 12, 2, "body"⟩, ⟨"body:13A", "13A", "1", 12, 0, "body"⟩, ⟨"body:13A", "13A", "1", 12, 0, "body"⟩, ⟨"body:13A", "13A", "5", 12, 9, "body"⟩, ⟨"body:16", "16", "2", 15, 1, "body"⟩, ⟨"body:18", "18", "1/a", 17, 8, "body"⟩, ⟨"body:20", "4", "", 3, 0, "body"⟩, ⟨"body:20", "22", "", 21, 6, "body"⟩, ⟨"body:20", "20", "a", 19, 0, "body"⟩, ⟨"body:21", "21", "3", 20, 2, "body"⟩, ⟨"body:22", "22", "1", 21, 0, "body"⟩, ⟨"body:22A", "22A", "1", 22, 0, "body"⟩, ⟨"body:22A", "22A", "1", 22, 0, "body"⟩, ⟨"body:22A", "22A", "2", 22, 5, "body"⟩, ⟨"body:22A", "22A", "1", 22, 0, "body"⟩, ⟨"body:22B", "22A", "1", 22, 0, "body"⟩, ⟨"body:22B", "22A", "2", 22, 5, "body"⟩, ⟨"body:22B", "22A", "3", 22, 11, "body"⟩, ⟨"body:22B", "22A", "4", 22, 12, "body"⟩, ⟨"body:22B", "22A", "5", 22, 15, "body"⟩, ⟨"body:22B", "22B", "1", 23, 0, "body"⟩, ⟨"body:22B", "22B", "1", 23, 0, "body"⟩, ⟨"body:22B", "22B", "3", 23, 4, "body"⟩, ⟨"body:22C", "22A", "", 22, 16, "body"⟩, ⟨"body:22C", "22B", "", 23, 6, "body"⟩, ⟨"body:22C", "22A", "", 22, 16, "body"⟩, ⟨"body:22C", "22B", "", 23, 6, "body"⟩, ⟨"body:22C", "22A", "", 22, 16, "body"⟩, ⟨"body:22C", "22B", "", 23, 6, "body"⟩, ⟨"body:22C", "22C", "2", 24, 1, "body"⟩, ⟨"body:22D", "22A", "", 22, 16, "body"⟩, ⟨"body:32", "32", "2", 35, 1, "body"⟩, ⟨"body:32", "32", "1", 35, 0, "body"⟩]
def instr_468_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LVII-1962", 726), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "State Bank Act, 1956", 962), ("body:3", "Bank of Pakistan Act, 1956", 962), ("body:28", "ACT-V-1898", 164)]
def instr_468_defRefs : List (String × String × Nat) :=
  [("body:5", "microfinance bank", 9)]
def instr_468 : Instr :=
  { code := "ORD-LV-2001",
    title := "Microfinance Institutions Ordinance, 2001",
    year := 2001,
    sections := instr_468_sections,
    defs := instr_468_defs,
    internalRefs := instr_468_internalRefs,
    externalRefs := instr_468_externalRefs,
    defRefs := instr_468_defRefs }
theorem instr_468_missing_sec : internalMissingSectionFaults instr_468 = [("body:13A", "13")] := by decide +kernel
theorem instr_468_omitted_sec : internalOmittedSectionFaults instr_468 = [] := by decide +kernel
theorem instr_468_missing_sub : internalMissingSubFaults instr_468 = [("body:18", "18", "1/a")] := by decide +kernel
theorem instr_468_omitted_sub : internalOmittedSubFaults instr_468 = [] := by decide +kernel
theorem instr_468_external : externalFaults statuteIndex statuteIndexTree instr_468 = [("body:2", "Companies Ordinance, 1984"), ("body:2", "State Bank Act, 1956"), ("body:3", "Bank of Pakistan Act, 1956")] := by decide +kernel
theorem instr_468_defrefs : defRefFaults instr_468 = [] := by decide +kernel
theorem instr_468_dup_secs : duplicateSectionKeys instr_468 = [] := by decide +kernel
theorem instr_468_dup_subs : duplicateSubPaths instr_468 = [("body:1", "2"), ("body:18", "1")] := by decide +kernel
theorem instr_468_body_gaps : bodySectionGaps instr_468 = [13, 26] := by decide +kernel

-- ORD-XVII-1962: Military College of Engineering, Risalpur (Degree) Ordinance, 1962
def instr_469_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:Academic Board", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:College", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:Commandant", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:Controlling Authority", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩]
def instr_469_defs : List String :=
  ["Academic Board", "College", "Commandant", "Controlling Authority"]
def instr_469_internalRefs : List InternalRef :=
  []
def instr_469_externalRefs : List (String × String × Nat) :=
  []
def instr_469_defRefs : List (String × String × Nat) :=
  []
def instr_469 : Instr :=
  { code := "ORD-XVII-1962",
    title := "Military College of Engineering, Risalpur (Degree) Ordinance, 1962",
    year := 1962,
    sections := instr_469_sections,
    defs := instr_469_defs,
    internalRefs := instr_469_internalRefs,
    externalRefs := instr_469_externalRefs,
    defRefs := instr_469_defRefs }
theorem instr_469_missing_sec : internalMissingSectionFaults instr_469 = [] := by decide +kernel
theorem instr_469_omitted_sec : internalOmittedSectionFaults instr_469 = [] := by decide +kernel
theorem instr_469_missing_sub : internalMissingSubFaults instr_469 = [] := by decide +kernel
theorem instr_469_omitted_sub : internalOmittedSubFaults instr_469 = [] := by decide +kernel
theorem instr_469_external : externalFaults statuteIndex statuteIndexTree instr_469 = [] := by decide +kernel
theorem instr_469_defrefs : defRefFaults instr_469 = [] := by decide +kernel
theorem instr_469_dup_secs : duplicateSectionKeys instr_469 = [] := by decide +kernel
theorem instr_469_dup_subs : duplicateSubPaths instr_469 = [] := by decide +kernel
theorem instr_469_body_gaps : bodySectionGaps instr_469 = [] := by decide +kernel

-- ACT-IV-1923: Mines Act, 1923
def instr_470_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .omitted, []⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"cc", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Inspector", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:mine", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:qualified medical practitioner", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:bye-laws", .inForce⟩, ⟨"jj", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:serious bodily injury", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:week", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9A", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/e/i", .inForce⟩, ⟨"1/e/ii", .inForce⟩, ⟨"1/e/iii", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "17A", .inForce, []⟩,
   ⟨"body", "17B", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "18A", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"1B/prov", .inForce⟩, ⟨"1B/a", .inForce⟩, ⟨"1B/b", .inForce⟩, ⟨"1B/c", .inForce⟩, ⟨"1B/d", .inForce⟩, ⟨"1B/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "22A", .inForce, []⟩,
   ⟨"body", "22B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "22C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22D", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "23A", .inForce, []⟩,
   ⟨"body", "23B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "25A", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "26A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "26B", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "28A", .inForce, []⟩,
   ⟨"body", "28B", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩]⟩,
   ⟨"body", "28C", .inForce, []⟩,
   ⟨"body", "28D", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "28E", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "28F", .inForce, []⟩,
   ⟨"body", "28G", .inForce, []⟩]
def instr_470_sections_1 : List Section :=
  [⟨"body", "29", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"hh", .inForce⟩, ⟨"hh/i", .inForce⟩, ⟨"hh/ii", .inForce⟩, ⟨"j", .inForce⟩, ⟨"jj", .inForce⟩, ⟨"jjj", .inForce⟩, ⟨"k", .inForce⟩, ⟨"kk", .inForce⟩, ⟨"l", .inForce⟩, ⟨"ll", .inForce⟩, ⟨"lll", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"nn", .inForce⟩, ⟨"o", .inForce⟩, ⟨"oo", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"qq", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩, ⟨"u", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"a", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"aaa", .inForce⟩, ⟨"b", .inForce⟩, ⟨"bb", .inForce⟩, ⟨"bbb", .inForce⟩, ⟨"bbbb", .inForce⟩, ⟨"c", .inForce⟩, ⟨"cc", .inForce⟩, ⟨"ccc", .inForce⟩, ⟨"cccc", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"ee", .inForce⟩, ⟨"f", .inForce⟩, ⟨"ff", .inForce⟩, ⟨"fff", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "30A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "31A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/d/i", .inForce⟩, ⟨"4/d/ii", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "40A", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .repealed, []⟩]
def instr_470_sections : List Section :=
  instr_470_sections_0 ++ (instr_470_sections_1)
def instr_470_defs : List String :=
  ["Inspector", "mine", "prescribed", "qualified medical practitioner", "bye-laws", "serious bodily injury", "week"]
def instr_470_internalRefs : List InternalRef :=
  [⟨"body:4", "19", "", 22, 8, "body"⟩, ⟨"body:4", "33", "", 56, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:9", "7", "", 6, 1, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:10", "10", "1/e/i", 10, 6, "body"⟩, ⟨"body:10", "10", "1/e/i", 10, 6, "body"⟩, ⟨"body:10", "10", "1/e/ii", 10, 7, "body"⟩, ⟨"body:11", "11", "1/c", 11, 3, "body"⟩, ⟨"body:12", "10", "", 10, 12, "body"⟩, ⟨"body:12", "11", "", 11, 9, "body"⟩, ⟨"body:12", "10", "", 10, 12, "body"⟩, ⟨"body:12", "11", "", 11, 9, "body"⟩, ⟨"body:13", "10", "", 10, 12, "body"⟩, ⟨"body:13", "11", "", 11, 9, "body"⟩, ⟨"body:14", "14", "1", 14, 0, "body"⟩, ⟨"body:15", "15", "1", 15, 0, "body"⟩, ⟨"body:19", "19", "3", 22, 2, "body"⟩, ⟨"body:19", "19", "4", 22, 3, "body"⟩, ⟨"body:19", "19", "5", 22, 4, "body"⟩, ⟨"body:19", "19", "6", 22, 5, "body"⟩, ⟨"body:19", "19", "2", 22, 1, "body"⟩, ⟨"body:19", "19", "2", 22, 1, "body"⟩, ⟨"body:19", "19", "3", 22, 2, "body"⟩, ⟨"body:19", "19", "1", 22, 0, "body"⟩, ⟨"body:19", "19", "2", 22, 1, "body"⟩, ⟨"body:19", "19", "3", 22, 2, "body"⟩, ⟨"body:19", "19", "1", 22, 0, "body"⟩, ⟨"body:19", "19", "2", 22, 1, "body"⟩, ⟨"body:19", "19", "3", 22, 2, "body"⟩, ⟨"body:19", "19", "5", 22, 4, "body"⟩, ⟨"body:19", "19", "1", 22, 0, "body"⟩, ⟨"body:20", "20", "1", 23, 0, "body"⟩, ⟨"body:20", "20", "1", 23, 0, "body"⟩, ⟨"body:20", "20", "1", 23, 0, "body"⟩, ⟨"body:20", "20", "2", 23, 16, "body"⟩, ⟨"body:20A", "20A", "1", 24, 0, "body"⟩, ⟨"body:20A", "20A", "1", 24, 0, "body"⟩, ⟨"body:20A", "20A", "4", 24, 3, "body"⟩, ⟨"body:20A", "20A", "1", 24, 0, "body"⟩, ⟨"body:22", "11", "", 11, 9, "body"⟩, ⟨"body:22", "21", "", 25, 4, "body"⟩, ⟨"body:22C", "28", "1", 42, 0, "body"⟩, ⟨"body:23B", "23B", "1", 33, 0, "body"⟩, ⟨"body:23B", "23B", "1", 33, 0, "body"⟩, ⟨"body:24", "22B", "", 28, 4, "body"⟩, ⟨"body:24", "22C", "", 29, 3, "body"⟩, ⟨"body:24", "23B", "4", 33, 3, "body"⟩, ⟨"body:24", "23C", "", 34, 5, "body"⟩, ⟨"body:25", "19", "", 22, 8, "body"⟩, ⟨"body:25", "22A", "", 27, 0, "body"⟩, ⟨"body:25", "22B", "", 28, 4, "body"⟩, ⟨"body:25", "22C", "", 29, 3, "body"⟩, ⟨"body:25", "23", "", 31, 0, "body"⟩, ⟨"body:25", "23B", "4", 33, 3, "body"⟩, ⟨"body:25", "22A", "", 27, 0, "body"⟩, ⟨"body:25", "22B", "", 28, 4, "body"⟩, ⟨"body:25", "22C", "", 29, 3, "body"⟩, ⟨"body:25", "22A", "", 27, 0, "body"⟩, ⟨"body:25", "22B", "", 28, 4, "body"⟩, ⟨"body:25", "22C", "", 29, 3, "body"⟩, ⟨"body:25", "25", "4", 36, 4, "body"⟩, ⟨"body:27", "27", "1", 41, 0, "body"⟩, ⟨"body:28", "28", "1", 42, 0, "body"⟩, ⟨"body:28", "28", "1", 42, 0, "body"⟩, ⟨"body:28B", "28E", "", 47, 2, "body"⟩, ⟨"body:28B", "28B", "1", 44, 0, "body"⟩, ⟨"body:28B", "28B", "1", 44, 0, "body"⟩, ⟨"body:28F", "28B", "", 44, 14, "body"⟩, ⟨"body:29", "20A", "1", 24, 0, "body"⟩, ⟨"body:29", "14", "", 14, 2, "body"⟩, ⟨"body:30", "20", "2", 23, 16, "body"⟩, ⟨"body:30", "21", "", 25, 4, "body"⟩, ⟨"body:30", "23B", "", 33, 4, "body"⟩, ⟨"body:30", "26", "", 38, 0, "body"⟩, ⟨"body:30", "26B", "", 40, 1, "body"⟩, ⟨"body:30", "24", "", 35, 0, "body"⟩, ⟨"body:30", "26A", "", 39, 2, "body"⟩, ⟨"body:30", "28", "", 42, 9, "body"⟩, ⟨"body:30", "32", "", 55, 17, "body"⟩, ⟨"body:30", "33", "", 56, 0, "body"⟩, ⟨"body:30A", "30A", "a", 52, 0, "body"⟩, ⟨"body:30A", "30A", "a", 52, 0, "body"⟩, ⟨"body:31", "29", "", 50, 31, "body"⟩, ⟨"body:31", "30", "bb", 51, 4, "body"⟩, ⟨"body:31", "30", "bbb", 51, 5, "body"⟩, ⟨"body:31", "31", "1", 53, 0, "body"⟩, ⟨"body:31", "31", "2", 53, 1, "body"⟩, ⟨"body:31", "31", "3A", 53, 3, "body"⟩, ⟨"body:31A", "31", "1", 53, 0, "body"⟩, ⟨"body:31A", "31", "2", 53, 1, "body"⟩, ⟨"body:31A", "31", "3", 53, 2, "body"⟩, ⟨"body:31A", "29", "", 50, 31, "body"⟩, ⟨"body:31A", "31A", "i", 54, 1, "body"⟩, ⟨"body:31A", "31A", "k", 54, 1, "body"⟩, ⟨"body:31A", "31A", "l", 54, 1, "body"⟩, ⟨"body:31A", "31A", "m", 54, 1, "body"⟩, ⟨"body:31A", "31A", "n", 54, 1, "body"⟩, ⟨"body:31A", "31A", "o", 54, 1, "body"⟩, ⟨"body:31A", "31A", "p", 54, 1, "body"⟩, ⟨"body:31A", "31A", "q", 54, 1, "body"⟩, ⟨"body:31A", "31A", "r", 54, 1, "body"⟩, ⟨"body:31A", "31A", "s", 54, 1, "body"⟩, ⟨"body:32", "32", "2", 55, 1, "body"⟩, ⟨"body:32", "32", "1", 55, 0, "body"⟩, ⟨"body:34", "7", "", 6, 1, "body"⟩, ⟨"body:37", "25", "", 36, 8, "body"⟩, ⟨"body:38", "20", "1", 23, 0, "body"⟩, ⟨"body:38", "20", "2", 23, 16, "body"⟩, ⟨"body:40", "40", "1", 63, 0, "body"⟩, ⟨"body:42", "21", "", 25, 4, "body"⟩, ⟨"body:44", "44", "1", 68, 0, "body"⟩, ⟨"body:46", "26", "", 38, 0, "body"⟩, ⟨"body:46", "23C", "", 34, 5, "body"⟩, ⟨"body:46", "22B", "", 28, 4, "body"⟩, ⟨"body:46", "22C", "", 29, 3, "body"⟩, ⟨"body:46", "25A", "", 37, 9, "body"⟩]
def instr_470_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-XLV-1860", 399), ("body:9", "ACT-VIII-1923", 244), ("body:12", "ACT-V-1908", 165), ("body:12", "Pakistan Penal Code", 962), ("body:14", "Mines (Amendment) Ordinance, 1973", 962), ("body:19", "ACT-V-1898", 164), ("body:21", "ACT-V-1908", 165), ("body:21", "ACT-XLV-1860", 399), ("body:28A", "Mines (Amendment) Ordinance, 1973", 962), ("body:29", "ACT-IV-1884", 77), ("body:29", "ACT-IX-1910", 107), ("body:29", "Railways Act, 1890", 962), ("body:30", "ACT-IX-1890", 104), ("body:31", "ACT-X-1897", 260), ("body:40A", "ACT-V-1898", 164)]
def instr_470_defRefs : List (String × String × Nat) :=
  []
def instr_470 : Instr :=
  { code := "ACT-IV-1923",
    title := "Mines Act, 1923",
    year := 1923,
    sections := instr_470_sections,
    defs := instr_470_defs,
    internalRefs := instr_470_internalRefs,
    externalRefs := instr_470_externalRefs,
    defRefs := instr_470_defRefs }
theorem instr_470_missing_sec : internalMissingSectionFaults instr_470 = [] := by decide +kernel
theorem instr_470_omitted_sec : internalOmittedSectionFaults instr_470 = [] := by decide +kernel
theorem instr_470_missing_sub : internalMissingSubFaults instr_470 = [("body:31A", "31A", "i"), ("body:31A", "31A", "k"), ("body:31A", "31A", "l"), ("body:31A", "31A", "m"), ("body:31A", "31A", "n"), ("body:31A", "31A", "o"), ("body:31A", "31A", "p"), ("body:31A", "31A", "q"), ("body:31A", "31A", "r"), ("body:31A", "31A", "s")] := by decide +kernel
theorem instr_470_omitted_sub : internalOmittedSubFaults instr_470 = [] := by decide +kernel
theorem instr_470_external : externalFaults statuteIndex statuteIndexTree instr_470 = [("body:12", "Pakistan Penal Code"), ("body:14", "Mines (Amendment) Ordinance, 1973"), ("body:28A", "Mines (Amendment) Ordinance, 1973"), ("body:29", "Railways Act, 1890")] := by decide +kernel
theorem instr_470_defrefs : defRefFaults instr_470 = [] := by decide +kernel
theorem instr_470_dup_secs : duplicateSectionKeys instr_470 = [] := by decide +kernel
def instr_470_dup_subs_expected_0 : List (String × String) := []
theorem instr_470_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_470_sections_0, [], [], [], []⟩ = instr_470_dup_subs_expected_0 := by decide +kernel
def instr_470_dup_subs_expected_1 : List (String × String) := []
theorem instr_470_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_470_sections_1, [], [], [], []⟩ = instr_470_dup_subs_expected_1 := by decide +kernel
theorem instr_470_dup_subs : duplicateSubPaths instr_470 = instr_470_dup_subs_expected_0 ++ (instr_470_dup_subs_expected_1) := ((splitDupSub instr_470_sections_0 (instr_470_sections_1)).trans (appEq instr_470_dup_subs_0 instr_470_dup_subs_1))
theorem instr_470_body_gaps : bodySectionGaps instr_470 = [] := by decide +kernel

-- ACT-XIX-1941: Mines Maternity Benefit Act, 1941
def instr_471_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"al", .omitted⟩, ⟨"a", .inForce⟩, ⟨"def:child", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:manager", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:maternity benefit", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩]
def instr_471_defs : List String :=
  ["child", "manager", "maternity benefit", "prescribed"]
def instr_471_internalRefs : List InternalRef :=
  [⟨"body:2", "5", "", 4, 4, "body"⟩, ⟨"body:3", "3", "2/b", 2, 3, "body"⟩, ⟨"body:3", "3", "2/c", 2, 4, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "2", 3, 2, "body"⟩, ⟨"body:5", "3", "2/a", 2, 2, "body"⟩, ⟨"body:5", "15", "", 14, 9, "body"⟩, ⟨"body:5", "5", "2", 4, 2, "body"⟩, ⟨"body:6", "15", "", 14, 9, "body"⟩, ⟨"body:7", "4", "1", 3, 0, "body"⟩, ⟨"body:7", "4", "2", 3, 2, "body"⟩, ⟨"body:7", "4", "", 3, 5, "body"⟩, ⟨"body:7", "9", "2", 8, 1, "body"⟩, ⟨"body:8", "4", "1", 3, 0, "body"⟩, ⟨"body:8", "4", "2", 3, 2, "body"⟩, ⟨"body:8", "7", "", 6, 1, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "1A", 7, 1, "body"⟩, ⟨"body:9", "8", "1", 7, 0, "body"⟩, ⟨"body:9", "8", "1A", 7, 1, "body"⟩, ⟨"body:9", "8", "1", 7, 0, "body"⟩, ⟨"body:9", "8", "1A", 7, 1, "body"⟩, ⟨"body:9", "7", "", 6, 1, "body"⟩, ⟨"body:10", "3", "1", 2, 0, "body"⟩, ⟨"body:11", "9", "2", 8, 1, "body"⟩, ⟨"body:12", "4", "1", 3, 0, "body"⟩, ⟨"body:12", "3", "1", 2, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:15", "4", "", 3, 5, "body"⟩, ⟨"body:15", "7", "", 6, 1, "body"⟩, ⟨"body:15", "4", "", 3, 5, "body"⟩, ⟨"body:15", "7", "", 6, 1, "body"⟩, ⟨"body:15", "8", "", 7, 7, "body"⟩, ⟨"body:15", "9", "", 8, 2, "body"⟩, ⟨"body:15", "11", "", 10, 2, "body"⟩, ⟨"body:15", "14", "1", 13, 0, "body"⟩]
def instr_471_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1923", 82), ("body:2", "ACT-IV-1923", 82)]
def instr_471_defRefs : List (String × String × Nat) :=
  []
def instr_471 : Instr :=
  { code := "ACT-XIX-1941",
    title := "Mines Maternity Benefit Act, 1941",
    year := 1941,
    sections := instr_471_sections,
    defs := instr_471_defs,
    internalRefs := instr_471_internalRefs,
    externalRefs := instr_471_externalRefs,
    defRefs := instr_471_defRefs }
theorem instr_471_missing_sec : internalMissingSectionFaults instr_471 = [] := by decide +kernel
theorem instr_471_omitted_sec : internalOmittedSectionFaults instr_471 = [] := by decide +kernel
theorem instr_471_missing_sub : internalMissingSubFaults instr_471 = [] := by decide +kernel
theorem instr_471_omitted_sub : internalOmittedSubFaults instr_471 = [] := by decide +kernel
theorem instr_471_external : externalFaults statuteIndex statuteIndexTree instr_471 = [] := by decide +kernel
theorem instr_471_defrefs : defRefFaults instr_471 = [] := by decide +kernel
theorem instr_471_dup_secs : duplicateSectionKeys instr_471 = [] := by decide +kernel
theorem instr_471_dup_subs : duplicateSubPaths instr_471 = [] := by decide +kernel
theorem instr_471_body_gaps : bodySectionGaps instr_471 = [] := by decide +kernel

-- ORD-XX-1969: Minimum Wages for Unskilled Workers Ordinance, 1969.
def instr_472_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:apprentice", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:commercial establishment", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:employer", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:industrial area", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:industrial establishment", .inForce⟩, ⟨"f/i", .inForce⟩, ⟨"f/ii", .inForce⟩, ⟨"f/iii", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:wages", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:unskilled worker", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:worker", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩]
def instr_472_defs : List String :=
  ["apprentice", "commercial establishment", "employer", "Government", "industrial area", "industrial establishment", "wages", "unskilled worker", "worker"]
def instr_472_internalRefs : List InternalRef :=
  [⟨"body:6", "5", "", 4, 1, "body"⟩]
def instr_472_externalRefs : List (String × String × Nat) :=
  [("body:1", "the Constitution", 962), ("body:3", "Employees Cost of Living (Relief) Act, 1973", 962), ("body:3", "West Pakistan Minimum Wages for Unskilled Workers (Amendment) Ordinance, 2001", 962)]
def instr_472_defRefs : List (String × String × Nat) :=
  []
def instr_472 : Instr :=
  { code := "ORD-XX-1969",
    title := "Minimum Wages for Unskilled Workers Ordinance, 1969.",
    year := 1969,
    sections := instr_472_sections,
    defs := instr_472_defs,
    internalRefs := instr_472_internalRefs,
    externalRefs := instr_472_externalRefs,
    defRefs := instr_472_defRefs }
theorem instr_472_missing_sec : internalMissingSectionFaults instr_472 = [] := by decide +kernel
theorem instr_472_omitted_sec : internalOmittedSectionFaults instr_472 = [] := by decide +kernel
theorem instr_472_missing_sub : internalMissingSubFaults instr_472 = [] := by decide +kernel
theorem instr_472_omitted_sub : internalOmittedSubFaults instr_472 = [] := by decide +kernel
theorem instr_472_external : externalFaults statuteIndex statuteIndexTree instr_472 = [("body:1", "the Constitution"), ("body:3", "Employees Cost of Living (Relief) Act, 1973"), ("body:3", "West Pakistan Minimum Wages for Unskilled Workers (Amendment) Ordinance, 2001")] := by decide +kernel
theorem instr_472_defrefs : defRefFaults instr_472 = [] := by decide +kernel
theorem instr_472_dup_secs : duplicateSectionKeys instr_472 = [] := by decide +kernel
theorem instr_472_dup_subs : duplicateSubPaths instr_472 = [] := by decide +kernel
theorem instr_472_body_gaps : bodySectionGaps instr_472 = [] := by decide +kernel

-- ORD-XXXIX-1961: Minimum Wages Ordinance, 1961
def instr_473_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:employer", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:factory", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:wages", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"8/d", .inForce⟩, ⟨"8/e", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:worker", .inForce⟩, ⟨"9/i", .inForce⟩, ⟨"9/ii", .inForce⟩, ⟨"9/iii", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/a/iv", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .omitted, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .omitted, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .omitted, []⟩]
def instr_473_defs : List String :=
  ["Board", "Council", "employer", "factory", "wages", "worker"]
def instr_473_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 12, "body"⟩, ⟨"body:2", "8", "", 7, 0, "body"⟩, ⟨"body:3", "5", "", 4, 10, "body"⟩, ⟨"body:3", "17", "", 16, 11, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "4", "", 3, 2, "body"⟩, ⟨"body:6", "5", "", 4, 10, "body"⟩, ⟨"body:6", "6", "1/b", 5, 2, "body"⟩, ⟨"body:6", "6", "2", 5, 3, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "3", 5, 6, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "3", 5, 6, "body"⟩, ⟨"body:6", "6", "2", 5, 3, "body"⟩, ⟨"body:7", "6", "", 5, 10, "body"⟩, ⟨"body:7", "4", "", 3, 2, "body"⟩, ⟨"body:7", "5", "", 4, 10, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:12", "12", "2", 11, 1, "body"⟩, ⟨"body:17", "16", "", 15, 0, "body"⟩, ⟨"body:17", "3", "5", 2, 11, "body"⟩]
def instr_473_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXV-1934", 550), ("body:2", "ACT-XXV-1934", 550), ("body:2", "Relations Ordinance, 1969", 962), ("body:2", "ACT-IV-1936", 84), ("body:2", "ORD-XXXIX-1960", 926), ("body:9", "ACT-IV-1936", 84), ("body:13", "ACT-V-1908", 165), ("body:14", "ACT-XLV-1860", 399)]
def instr_473_defRefs : List (String × String × Nat) :=
  []
def instr_473 : Instr :=
  { code := "ORD-XXXIX-1961",
    title := "Minimum Wages Ordinance, 1961",
    year := 1961,
    sections := instr_473_sections,
    defs := instr_473_defs,
    internalRefs := instr_473_internalRefs,
    externalRefs := instr_473_externalRefs,
    defRefs := instr_473_defRefs }
theorem instr_473_missing_sec : internalMissingSectionFaults instr_473 = [] := by decide +kernel
theorem instr_473_omitted_sec : internalOmittedSectionFaults instr_473 = [("body:2", "8"), ("body:17", "16")] := by decide +kernel
theorem instr_473_missing_sub : internalMissingSubFaults instr_473 = [] := by decide +kernel
theorem instr_473_omitted_sub : internalOmittedSubFaults instr_473 = [] := by decide +kernel
theorem instr_473_external : externalFaults statuteIndex statuteIndexTree instr_473 = [("body:2", "Relations Ordinance, 1969")] := by decide +kernel
theorem instr_473_defrefs : defRefFaults instr_473 = [] := by decide +kernel
theorem instr_473_dup_secs : duplicateSectionKeys instr_473 = [] := by decide +kernel
theorem instr_473_dup_subs : duplicateSubPaths instr_473 = [] := by decide +kernel
theorem instr_473_body_gaps : bodySectionGaps instr_473 = [] := by decide +kernel

-- ORD-XXXI-1980: Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980
def instr_474_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"1/ab", .inForce⟩, ⟨"def:modaraba", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Modaraba Certificate", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:modaraba company", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Modaraba Fund", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:Tribunal", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "18A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/ii/a", .inForce⟩, ⟨"1/ii/b", .inForce⟩, ⟨"1/ii/c", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/xiv", .inForce⟩, ⟨"2/xv", .inForce⟩, ⟨"2/xvi", .inForce⟩]⟩,
   ⟨"body", "41A", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41B", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩]
def instr_474_defs : List String :=
  ["Commission", "modaraba", "Modaraba Certificate", "modaraba company", "Modaraba Fund", "prescribed", "Registrar", "rules", "Tribunal"]
def instr_474_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 0, "body"⟩, ⟨"body:2", "24", "", 24, 2, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:8", "4", "", 3, 0, "body"⟩, ⟨"body:11", "10", "", 9, 0, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "2", 13, 4, "body"⟩, ⟨"body:18A", "18A", "1", 18, 0, "body"⟩, ⟨"body:19", "19", "1/b", 19, 2, "body"⟩, ⟨"body:19", "19", "1/b", 19, 2, "body"⟩, ⟨"body:19", "19", "1", 19, 0, "body"⟩, ⟨"body:19", "19", "4", 19, 6, "body"⟩, ⟨"body:20", "20", "1", 20, 0, "body"⟩, ⟨"body:21", "21", "1", 21, 0, "body"⟩, ⟨"body:21", "21", "1", 21, 0, "body"⟩, ⟨"body:21", "21", "1", 21, 0, "body"⟩, ⟨"body:22", "22", "1/a", 22, 1, "body"⟩, ⟨"body:22", "22", "1/b", 22, 2, "body"⟩, ⟨"body:22", "22", "2", 22, 3, "body"⟩, ⟨"body:23", "22", "", 22, 5, "body"⟩, ⟨"body:23", "23", "1", 23, 0, "body"⟩, ⟨"body:23", "23", "2", 23, 7, "body"⟩, ⟨"body:27", "20", "", 20, 8, "body"⟩, ⟨"body:29", "30", "", 30, 7, "body"⟩, ⟨"body:30", "30", "1", 30, 0, "body"⟩, ⟨"body:31", "4", "", 3, 0, "body"⟩, ⟨"body:31", "10", "", 9, 0, "body"⟩, ⟨"body:31", "13", "", 12, 8, "body"⟩, ⟨"body:31", "14", "", 13, 6, "body"⟩, ⟨"body:31", "16", "", 15, 1, "body"⟩, ⟨"body:31", "17", "", 16, 4, "body"⟩, ⟨"body:31", "31", "1", 31, 0, "body"⟩, ⟨"body:32", "31", "1", 31, 0, "body"⟩, ⟨"body:32", "32", "1", 32, 0, "body"⟩, ⟨"body:33", "31", "1", 31, 0, "body"⟩, ⟨"body:33", "32", "", 32, 5, "body"⟩, ⟨"body:33", "32", "", 32, 5, "body"⟩, ⟨"body:33", "32", "", 32, 5, "body"⟩, ⟨"body:34", "32", "", 32, 5, "body"⟩, ⟨"body:35", "31", "2", 31, 1, "body"⟩, ⟨"body:38", "17", "1", 16, 0, "body"⟩, ⟨"body:38", "17", "3", 16, 3, "body"⟩, ⟨"body:41A", "41A", "1", 42, 0, "body"⟩]
def instr_474_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLII-1997", 389), ("body:2", "Companies Act, 1913", 962), ("body:5", "Companies Act, 1913", 962), ("body:13", "ACT-XXXIII-1956", 617), ("body:15", "ORD-X-1961", 775), ("body:15", "Companies Act, 1913", 962), ("body:21", "ACT-V-1908", 165), ("body:25", "ACT-V-1908", 165), ("body:25", "ACT-V-1898", 164), ("body:25", "ACT-XLV-1860", 399), ("body:25", "ACT-XLV-1860", 399), ("body:25", "ACT-V-1898", 164), ("body:25", "ACT-V-1898", 164), ("body:26", "ACT-V-1908", 165), ("body:34", "ACT-V-1908", 165), ("body:37", "Income Tax Ordinance, 1979", 962), ("body:42", "Companies Act, 1913", 962)]
def instr_474_defRefs : List (String × String × Nat) :=
  []
def instr_474 : Instr :=
  { code := "ORD-XXXI-1980",
    title := "Modaraba Companies and Modaraba (Floatation and Control) Ordinance, 1980",
    year := 1980,
    sections := instr_474_sections,
    defs := instr_474_defs,
    internalRefs := instr_474_internalRefs,
    externalRefs := instr_474_externalRefs,
    defRefs := instr_474_defRefs }
theorem instr_474_missing_sec : internalMissingSectionFaults instr_474 = [] := by decide +kernel
theorem instr_474_omitted_sec : internalOmittedSectionFaults instr_474 = [] := by decide +kernel
theorem instr_474_missing_sub : internalMissingSubFaults instr_474 = [] := by decide +kernel
theorem instr_474_omitted_sub : internalOmittedSubFaults instr_474 = [] := by decide +kernel
theorem instr_474_external : externalFaults statuteIndex statuteIndexTree instr_474 = [("body:2", "Companies Act, 1913"), ("body:5", "Companies Act, 1913"), ("body:15", "Companies Act, 1913"), ("body:37", "Income Tax Ordinance, 1979"), ("body:42", "Companies Act, 1913")] := by decide +kernel
theorem instr_474_defrefs : defRefFaults instr_474 = [] := by decide +kernel
theorem instr_474_dup_secs : duplicateSectionKeys instr_474 = [] := by decide +kernel
theorem instr_474_dup_subs : duplicateSubPaths instr_474 = [] := by decide +kernel
theorem instr_474_body_gaps : bodySectionGaps instr_474 = [] := by decide +kernel

-- ORD-XLIII-1979: Motion Pictures Ordinance, 1979
def instr_475_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:cinematograph", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:film", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:place", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_475_defs : List String :=
  ["Board", "cinematograph", "film", "place", "prescribed"]
def instr_475_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:8", "5", "", 4, 3, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "2", 7, 1, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "2", 7, 1, "body"⟩, ⟨"body:9", "5", "", 4, 3, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:13", "13", "2", 12, 1, "body"⟩, ⟨"body:16", "8", "4", 7, 3, "body"⟩, ⟨"body:17", "8", "", 7, 6, "body"⟩, ⟨"body:17", "9", "", 8, 5, "body"⟩, ⟨"body:18", "5", "", 4, 3, "body"⟩, ⟨"body:18", "13", "4", 12, 6, "body"⟩, ⟨"body:18", "13", "", 12, 8, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:18", "18", "2", 17, 4, "body"⟩, ⟨"body:18", "18", "2", 17, 4, "body"⟩, ⟨"body:19", "7", "", 6, 4, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩]
def instr_475_externalRefs : List (String × String × Nat) :=
  [("body:9", "Censorship of Films Act, 1963", 962), ("body:9", "Censorship of Films Act, 1963", 962), ("body:16", "Pakistan Penal Code", 962), ("body:18", "ACT-V-1898", 164), ("body:21", "ACT-X-1897", 260)]
def instr_475_defRefs : List (String × String × Nat) :=
  []
def instr_475 : Instr :=
  { code := "ORD-XLIII-1979",
    title := "Motion Pictures Ordinance, 1979",
    year := 1979,
    sections := instr_475_sections,
    defs := instr_475_defs,
    internalRefs := instr_475_internalRefs,
    externalRefs := instr_475_externalRefs,
    defRefs := instr_475_defRefs }
theorem instr_475_missing_sec : internalMissingSectionFaults instr_475 = [] := by decide +kernel
theorem instr_475_omitted_sec : internalOmittedSectionFaults instr_475 = [] := by decide +kernel
theorem instr_475_missing_sub : internalMissingSubFaults instr_475 = [] := by decide +kernel
theorem instr_475_omitted_sub : internalOmittedSubFaults instr_475 = [] := by decide +kernel
theorem instr_475_external : externalFaults statuteIndex statuteIndexTree instr_475 = [("body:9", "Censorship of Films Act, 1963"), ("body:9", "Censorship of Films Act, 1963"), ("body:16", "Pakistan Penal Code")] := by decide +kernel
theorem instr_475_defrefs : defRefFaults instr_475 = [] := by decide +kernel
theorem instr_475_dup_secs : duplicateSectionKeys instr_475 = [] := by decide +kernel
theorem instr_475_dup_subs : duplicateSubPaths instr_475 = [] := by decide +kernel
theorem instr_475_body_gaps : bodySectionGaps instr_475 = [] := by decide +kernel

-- ORD-V-1942: Motor Vehicles (Drivers) Ordinance, 1942
def instr_476_sections : List Section :=
  []
def instr_476_defs : List String :=
  []
def instr_476_internalRefs : List InternalRef :=
  []
def instr_476_externalRefs : List (String × String × Nat) :=
  []
def instr_476_defRefs : List (String × String × Nat) :=
  []
def instr_476 : Instr :=
  { code := "ORD-V-1942",
    title := "Motor Vehicles (Drivers) Ordinance, 1942",
    year := 1942,
    sections := instr_476_sections,
    defs := instr_476_defs,
    internalRefs := instr_476_internalRefs,
    externalRefs := instr_476_externalRefs,
    defRefs := instr_476_defRefs }
theorem instr_476_missing_sec : internalMissingSectionFaults instr_476 = [] := by decide +kernel
theorem instr_476_omitted_sec : internalOmittedSectionFaults instr_476 = [] := by decide +kernel
theorem instr_476_missing_sub : internalMissingSubFaults instr_476 = [] := by decide +kernel
theorem instr_476_omitted_sub : internalOmittedSubFaults instr_476 = [] := by decide +kernel
theorem instr_476_external : externalFaults statuteIndex statuteIndexTree instr_476 = [] := by decide +kernel
theorem instr_476_defrefs : defRefFaults instr_476 = [] := by decide +kernel
theorem instr_476_dup_secs : duplicateSectionKeys instr_476 = [] := by decide +kernel
theorem instr_476_dup_subs : duplicateSubPaths instr_476 = [] := by decide +kernel
theorem instr_476_body_gaps : bodySectionGaps instr_476 = [] := by decide +kernel

-- ACT-IV-1939: Motor Vehicles Act, 1939
def instr_477_sections : List Section :=
  [⟨"body", "92", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"body", "93", .inForce, [⟨"a", .inForce⟩, ⟨"def:authorised insurer", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:certificate of insurance", .inForce⟩]⟩,
   ⟨"body", "94", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/vi", .inForce⟩]⟩,
   ⟨"body", "95", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "96", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/d/ii", .inForce⟩, ⟨"2/d/iii", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2A/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "97", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "98", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "99", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "100", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "101", .inForce, []⟩,
   ⟨"body", "102", .inForce, []⟩,
   ⟨"body", "103", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "104", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "105", .inForce, []⟩,
   ⟨"body", "106", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2A/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "107", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "108", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/cc", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/f/i", .inForce⟩, ⟨"1/f/ii", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "109", .inForce, []⟩,
   ⟨"body", "110", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "111", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩]⟩,
   ⟨"body", "125", .inForce, []⟩]
def instr_477_defs : List String :=
  ["authorised insurer", "certificate of insurance"]
def instr_477_internalRefs : List InternalRef :=
  [⟨"body:92", "92", "1/b", 0, 2, "body"⟩, ⟨"body:92", "92", "1/c", 0, 3, "body"⟩, ⟨"body:93", "95", "4", 3, 14, "body"⟩, ⟨"body:94", "94", "1", 2, 0, "body"⟩, ⟨"body:94", "94", "1", 2, 0, "body"⟩, ⟨"body:95", "108", "", 16, 13, "body"⟩, ⟨"body:95", "95", "2", 3, 10, "body"⟩, ⟨"body:95", "95", "1", 3, 0, "body"⟩, ⟨"body:96", "95", "4", 3, 14, "body"⟩, ⟨"body:96", "95", "1/b", 3, 2, "body"⟩, ⟨"body:96", "105", "", 13, 0, "body"⟩, ⟨"body:96", "95", "4", 3, 14, "body"⟩, ⟨"body:96", "95", "1/b", 3, 2, "body"⟩, ⟨"body:96", "96", "1", 4, 0, "body"⟩, ⟨"body:96", "96", "1", 4, 0, "body"⟩, ⟨"body:96", "96", "2", 4, 1, "body"⟩, ⟨"body:96", "96", "2/b", 4, 3, "body"⟩, ⟨"body:96", "96", "2", 4, 1, "body"⟩, ⟨"body:96", "96", "2A", 4, 12, "body"⟩, ⟨"body:96", "96", "1", 4, 0, "body"⟩, ⟨"body:96", "96", "2A", 4, 12, "body"⟩, ⟨"body:96", "96", "2", 4, 1, "body"⟩, ⟨"body:97", "97", "1/a", 5, 1, "body"⟩, ⟨"body:97", "97", "1/b", 5, 2, "body"⟩, ⟨"body:97", "97", "1", 5, 0, "body"⟩, ⟨"body:97", "97", "2", 5, 3, "body"⟩, ⟨"body:98", "95", "1/b", 3, 2, "body"⟩, ⟨"body:98", "97", "", 5, 8, "body"⟩, ⟨"body:98", "98", "2", 6, 1, "body"⟩, ⟨"body:99", "95", "1/b", 3, 2, "body"⟩, ⟨"body:100", "97", "", 5, 8, "body"⟩, ⟨"body:100", "98", "", 6, 4, "body"⟩, ⟨"body:100", "99", "", 7, 2, "body"⟩, ⟨"body:100", "97", "", 5, 8, "body"⟩, ⟨"body:100", "98", "", 6, 4, "body"⟩, ⟨"body:100", "99", "", 7, 2, "body"⟩, ⟨"body:101", "97", "1", 5, 0, "body"⟩, ⟨"body:101", "97", "2", 5, 3, "body"⟩, ⟨"body:101", "95", "1/b", 3, 2, "body"⟩, ⟨"body:101", "97", "", 5, 8, "body"⟩, ⟨"body:101", "98", "", 6, 4, "body"⟩, ⟨"body:101", "99", "", 7, 2, "body"⟩, ⟨"body:106", "89", "", 21, 0, "body"⟩, ⟨"body:106", "94", "", 2, 6, "body"⟩, ⟨"body:106", "94", "", 2, 6, "body"⟩, ⟨"body:106", "106", "1", 14, 0, "body"⟩, ⟨"body:106", "106", "2", 14, 1, "body"⟩, ⟨"body:106", "106", "1", 14, 0, "body"⟩, ⟨"body:107", "94", "", 2, 6, "body"⟩, ⟨"body:108", "95", "2", 3, 10, "body"⟩, ⟨"body:108", "95", "2", 3, 10, "body"⟩, ⟨"body:108", "108", "1/cc", 16, 4, "body"⟩, ⟨"body:111", "108", "", 16, 13, "body"⟩, ⟨"body:125", "94", "", 2, 6, "body"⟩, ⟨"body:125", "125", "", 20, 0, "body"⟩]
def instr_477_externalRefs : List (String × String × Nat) :=
  [("body:93", "Insurance Act, 1938", 962), ("body:95", "ACT-VIII-1923", 244), ("body:95", "ACT-VIII-1923", 244), ("body:96", "ACT-V-1908", 165), ("body:96", "Insurance Act, 1938", 962), ("body:102", "ACT-XXXIX-1925", 630), ("body:108", "ACT-II-1912", 28), ("body:108", "Insurance Act, 1938", 962), ("body:108", "Insurance Act, 1938", 962), ("body:108", "Insurance Act, 1938", 962), ("body:125", "ORD-XIX-1965", 807), ("body:125", "ORD-XIX-1965", 807)]
def instr_477_defRefs : List (String × String × Nat) :=
  []
def instr_477 : Instr :=
  { code := "ACT-IV-1939",
    title := "Motor Vehicles Act, 1939",
    year := 1939,
    sections := instr_477_sections,
    defs := instr_477_defs,
    internalRefs := instr_477_internalRefs,
    externalRefs := instr_477_externalRefs,
    defRefs := instr_477_defRefs }
theorem instr_477_missing_sec : internalMissingSectionFaults instr_477 = [("body:106", "89")] := by decide +kernel
theorem instr_477_omitted_sec : internalOmittedSectionFaults instr_477 = [] := by decide +kernel
theorem instr_477_missing_sub : internalMissingSubFaults instr_477 = [] := by decide +kernel
theorem instr_477_omitted_sub : internalOmittedSubFaults instr_477 = [] := by decide +kernel
theorem instr_477_external : externalFaults statuteIndex statuteIndexTree instr_477 = [("body:93", "Insurance Act, 1938"), ("body:96", "Insurance Act, 1938"), ("body:108", "Insurance Act, 1938"), ("body:108", "Insurance Act, 1938"), ("body:108", "Insurance Act, 1938")] := by decide +kernel
theorem instr_477_defrefs : defRefFaults instr_477 = [] := by decide +kernel
theorem instr_477_dup_secs : duplicateSectionKeys instr_477 = [] := by decide +kernel
theorem instr_477_dup_subs : duplicateSubPaths instr_477 = [("body:95", "1/a"), ("body:95", "1/b"), ("body:96", "2/a"), ("body:96", "2/b"), ("body:96", "2/c")] := by decide +kernel
theorem instr_477_body_gaps : bodySectionGaps instr_477 = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] := by decide +kernel

-- ACT-VI-1942: Multi-unit Co-operative Societies Act, 1942
def instr_478_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "3A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩]
def instr_478_defs : List String :=
  []
def instr_478_internalRefs : List InternalRef :=
  [⟨"body:2", "2", "2", 1, 1, "body"⟩, ⟨"body:2", "2", "3", 1, 2, "body"⟩, ⟨"body:2", "2", "2", 1, 1, "body"⟩, ⟨"body:3", "3", "2", 2, 1, "body"⟩, ⟨"body:3", "3", "3", 2, 2, "body"⟩, ⟨"body:3", "3", "2", 2, 1, "body"⟩, ⟨"body:3A", "3A", "2", 3, 1, "body"⟩, ⟨"body:3A", "3A", "3", 3, 2, "body"⟩, ⟨"body:3A", "3A", "2", 3, 1, "body"⟩, ⟨"body:5", "2", "2", 1, 1, "body"⟩, ⟨"body:5", "3", "2", 2, 1, "body"⟩]
def instr_478_externalRefs : List (String × String × Nat) :=
  [("body:1", "ACT-II-1912", 28)]
def instr_478_defRefs : List (String × String × Nat) :=
  []
def instr_478 : Instr :=
  { code := "ACT-VI-1942",
    title := "Multi-unit Co-operative Societies Act, 1942",
    year := 1942,
    sections := instr_478_sections,
    defs := instr_478_defs,
    internalRefs := instr_478_internalRefs,
    externalRefs := instr_478_externalRefs,
    defRefs := instr_478_defRefs }
theorem instr_478_missing_sec : internalMissingSectionFaults instr_478 = [] := by decide +kernel
theorem instr_478_omitted_sec : internalOmittedSectionFaults instr_478 = [] := by decide +kernel
theorem instr_478_missing_sub : internalMissingSubFaults instr_478 = [] := by decide +kernel
theorem instr_478_omitted_sub : internalOmittedSubFaults instr_478 = [] := by decide +kernel
theorem instr_478_external : externalFaults statuteIndex statuteIndexTree instr_478 = [] := by decide +kernel
theorem instr_478_defrefs : defRefFaults instr_478 = [] := by decide +kernel
theorem instr_478_dup_secs : duplicateSectionKeys instr_478 = [] := by decide +kernel
theorem instr_478_dup_subs : duplicateSubPaths instr_478 = [] := by decide +kernel
theorem instr_478_body_gaps : bodySectionGaps instr_478 = [] := by decide +kernel

-- ACT-XI-1881: Municipal Taxation Act, 1881
def instr_479_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3A", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩]
def instr_479_defs : List String :=
  []
def instr_479_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "", 2, 2, "body"⟩, ⟨"body:5", "3A", "", 3, 0, "body"⟩]
def instr_479_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XXXIX-1952", 632), ("body:3", "ORD-XXXV-1961", 933), ("body:3", "ACT-VI-1953", 199)]
def instr_479_defRefs : List (String × String × Nat) :=
  []
def instr_479 : Instr :=
  { code := "ACT-XI-1881",
    title := "Municipal Taxation Act, 1881",
    year := 1881,
    sections := instr_479_sections,
    defs := instr_479_defs,
    internalRefs := instr_479_internalRefs,
    externalRefs := instr_479_externalRefs,
    defRefs := instr_479_defRefs }
theorem instr_479_missing_sec : internalMissingSectionFaults instr_479 = [] := by decide +kernel
theorem instr_479_omitted_sec : internalOmittedSectionFaults instr_479 = [] := by decide +kernel
theorem instr_479_missing_sub : internalMissingSubFaults instr_479 = [] := by decide +kernel
theorem instr_479_omitted_sub : internalOmittedSubFaults instr_479 = [] := by decide +kernel
theorem instr_479_external : externalFaults statuteIndex statuteIndexTree instr_479 = [] := by decide +kernel
theorem instr_479_defrefs : defRefFaults instr_479 = [] := by decide +kernel
theorem instr_479_dup_secs : duplicateSectionKeys instr_479 = [] := by decide +kernel
theorem instr_479_dup_subs : duplicateSubPaths instr_479 = [] := by decide +kernel
theorem instr_479_body_gaps : bodySectionGaps instr_479 = [] := by decide +kernel

-- ORD-VIII-1961: Muslim Family Laws Ordinance, 1961
def instr_480_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Arbitration Council", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Union Council", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Ward", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/expl", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/seegha", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .omitted, []⟩,
   ⟨"body", "13", .omitted, []⟩]
def instr_480_defs : List String :=
  ["Arbitration Council", "Chairman", "Prescribed", "Union Council", "Ward"]
def instr_480_internalRefs : List InternalRef :=
  [⟨"body:2", "11", "", 10, 3, "body"⟩, ⟨"body:4", "4", "2", 3, 1, "body"⟩, ⟨"body:4", "4", "2", 3, 1, "body"⟩, ⟨"body:4", "4", "3", 3, 4, "body"⟩, ⟨"body:5", "5", "3", 4, 2, "body"⟩, ⟨"body:5", "5", "5", 4, 4, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:7", "7", "1/a", 6, 2, "body"⟩, ⟨"body:7", "7", "1/b", 6, 4, "body"⟩, ⟨"body:7", "7", "5", 6, 11, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "3", 6, 9, "body"⟩, ⟨"body:8", "7", "", 6, 13, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "2", 8, 1, "body"⟩]
def instr_480_externalRefs : List (String × String × Nat) :=
  [("body:2", "Basic Democracies Order, 1959", 962), ("body:3", "ACT-X-1940", 265), ("body:3", "ACT-V-1908", 165), ("body:4", "ACT-X-1940", 265), ("body:4", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:7", "PO-X-1984", 961), ("body:7", "ACT-X-1940", 265), ("body:7", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_480_defRefs : List (String × String × Nat) :=
  []
def instr_480 : Instr :=
  { code := "ORD-VIII-1961",
    title := "Muslim Family Laws Ordinance, 1961",
    year := 1961,
    sections := instr_480_sections,
    defs := instr_480_defs,
    internalRefs := instr_480_internalRefs,
    externalRefs := instr_480_externalRefs,
    defRefs := instr_480_defRefs }
theorem instr_480_missing_sec : internalMissingSectionFaults instr_480 = [] := by decide +kernel
theorem instr_480_omitted_sec : internalOmittedSectionFaults instr_480 = [] := by decide +kernel
theorem instr_480_missing_sub : internalMissingSubFaults instr_480 = [] := by decide +kernel
theorem instr_480_omitted_sub : internalOmittedSubFaults instr_480 = [] := by decide +kernel
theorem instr_480_external : externalFaults statuteIndex statuteIndexTree instr_480 = [("body:2", "Basic Democracies Order, 1959"), ("body:4", "the Constitution of the Islamic Republic of Pakistan"), ("body:7", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_480_defrefs : defRefFaults instr_480 = [] := by decide +kernel
theorem instr_480_dup_secs : duplicateSectionKeys instr_480 = [] := by decide +kernel
theorem instr_480_dup_subs : duplicateSubPaths instr_480 = [] := by decide +kernel
theorem instr_480_body_gaps : bodySectionGaps instr_480 = [] := by decide +kernel

-- ACT-XLII-1923: Mussalman Wakaf Act, 1923
def instr_481_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:mutwalli", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:wakf", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/f/i", .inForce⟩, ⟨"1/f/ii", .inForce⟩, ⟨"1/f/iii", .inForce⟩, ⟨"1/f/iv", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩]
def instr_481_defs : List String :=
  ["Court", "mutwalli", "prescribed", "wakf"]
def instr_481_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1/c", 2, 3, "body"⟩, ⟨"body:3", "3", "3/a", 2, 14, "body"⟩, ⟨"body:3", "3", "3/b", 2, 15, "body"⟩, ⟨"body:4", "3", "", 2, 16, "body"⟩, ⟨"body:5", "3", "", 2, 16, "body"⟩, ⟨"body:6", "5", "", 4, 1, "body"⟩, ⟨"body:7", "3", "", 2, 16, "body"⟩, ⟨"body:7", "4", "", 3, 2, "body"⟩, ⟨"body:8", "3", "", 2, 16, "body"⟩, ⟨"body:8", "4", "", 3, 2, "body"⟩, ⟨"body:8", "5", "", 4, 1, "body"⟩, ⟨"body:9", "3", "", 2, 16, "body"⟩, ⟨"body:9", "4", "", 3, 2, "body"⟩, ⟨"body:9", "5", "", 4, 1, "body"⟩, ⟨"body:9", "6", "", 5, 2, "body"⟩, ⟨"body:10", "3", "", 2, 16, "body"⟩, ⟨"body:10", "4", "", 3, 2, "body"⟩, ⟨"body:10", "5", "", 4, 1, "body"⟩, ⟨"body:10", "6", "", 5, 2, "body"⟩, ⟨"body:11", "3", "1/g", 2, 11, "body"⟩, ⟨"body:11", "4", "1", 3, 0, "body"⟩, ⟨"body:11", "5", "", 4, 1, "body"⟩, ⟨"body:11", "6", "", 5, 2, "body"⟩, ⟨"body:11", "9", "", 8, 0, "body"⟩]
def instr_481_externalRefs : List (String × String × Nat) :=
  [("body:2", "Muslim Wakf Validating Act, 1913", 962), ("body:3", "ACT-VI-1913", 196), ("body:6", "Companies Act, 1913", 962), ("body:8", "ACT-V-1908", 165)]
def instr_481_defRefs : List (String × String × Nat) :=
  []
def instr_481 : Instr :=
  { code := "ACT-XLII-1923",
    title := "Mussalman Wakaf Act, 1923",
    year := 1923,
    sections := instr_481_sections,
    defs := instr_481_defs,
    internalRefs := instr_481_internalRefs,
    externalRefs := instr_481_externalRefs,
    defRefs := instr_481_defRefs }
theorem instr_481_missing_sec : internalMissingSectionFaults instr_481 = [] := by decide +kernel
theorem instr_481_omitted_sec : internalOmittedSectionFaults instr_481 = [] := by decide +kernel
theorem instr_481_missing_sub : internalMissingSubFaults instr_481 = [] := by decide +kernel
theorem instr_481_omitted_sub : internalOmittedSubFaults instr_481 = [] := by decide +kernel
theorem instr_481_external : externalFaults statuteIndex statuteIndexTree instr_481 = [("body:2", "Muslim Wakf Validating Act, 1913"), ("body:6", "Companies Act, 1913")] := by decide +kernel
theorem instr_481_defrefs : defRefFaults instr_481 = [] := by decide +kernel
theorem instr_481_dup_secs : duplicateSectionKeys instr_481 = [] := by decide +kernel
theorem instr_481_dup_subs : duplicateSubPaths instr_481 = [] := by decide +kernel
theorem instr_481_body_gaps : bodySectionGaps instr_481 = [] := by decide +kernel

-- ACT-VI-1913: Mussalman Wakf Validating Act, 1913
def instr_482_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩]
def instr_482_defs : List String :=
  []
def instr_482_internalRefs : List InternalRef :=
  []
def instr_482_externalRefs : List (String × String × Nat) :=
  []
def instr_482_defRefs : List (String × String × Nat) :=
  []
def instr_482 : Instr :=
  { code := "ACT-VI-1913",
    title := "Mussalman Wakf Validating Act, 1913",
    year := 1913,
    sections := instr_482_sections,
    defs := instr_482_defs,
    internalRefs := instr_482_internalRefs,
    externalRefs := instr_482_externalRefs,
    defRefs := instr_482_defRefs }
theorem instr_482_missing_sec : internalMissingSectionFaults instr_482 = [] := by decide +kernel
theorem instr_482_omitted_sec : internalOmittedSectionFaults instr_482 = [] := by decide +kernel
theorem instr_482_missing_sub : internalMissingSubFaults instr_482 = [] := by decide +kernel
theorem instr_482_omitted_sub : internalOmittedSubFaults instr_482 = [] := by decide +kernel
theorem instr_482_external : externalFaults statuteIndex statuteIndexTree instr_482 = [] := by decide +kernel
theorem instr_482_defrefs : defRefFaults instr_482 = [] := by decide +kernel
theorem instr_482_dup_secs : duplicateSectionKeys instr_482 = [] := by decide +kernel
theorem instr_482_dup_subs : duplicateSubPaths instr_482 = [] := by decide +kernel
theorem instr_482_body_gaps : bodySectionGaps instr_482 = [] := by decide +kernel

-- ACT-XXII-2020: Mutual Legal Assistance (Criminal Matters) Act, 2020
def instr_483_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:agreement", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:central authority", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:information system", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:data", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:electronic", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:computer system", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:confiscation", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:confiscation order", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:court", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:criminal matter", .inForce⟩, ⟨"k/i", .inForce⟩, ⟨"k/ii", .inForce⟩, ⟨"k/iii", .inForce⟩, ⟨"k/iv", .inForce⟩, ⟨"k/v", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:criminal offence", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:seizure", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:instrumentalities of crime", .inForce⟩, ⟨"n/i", .inForce⟩, ⟨"n/ii", .inForce⟩, ⟨"n/iii", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:money laundering", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:proceeds of crime", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:property", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩, ⟨"u", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/a/i", .inForce⟩, ⟨"3/a/ii", .inForce⟩, ⟨"3/a/iii", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/a", .inForce⟩, ⟨"10/b", .inForce⟩, ⟨"10/c", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/a", .inForce⟩, ⟨"11/b", .inForce⟩, ⟨"12", .inForce⟩, ⟨"12/a", .inForce⟩, ⟨"12/b", .inForce⟩, ⟨"12/b/i", .inForce⟩, ⟨"12/b/ii", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"14/a", .inForce⟩, ⟨"14/b", .inForce⟩, ⟨"14/c", .inForce⟩, ⟨"15", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .omitted⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩]
def instr_483_defs : List String :=
  ["agreement", "central authority", "information system", "data", "electronic", "computer system", "confiscation", "confiscation order", "court", "criminal matter", "criminal offence", "seizure", "instrumentalities of crime", "money laundering", "proceeds of crime", "property", "rules"]
def instr_483_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:8", "7", "", 6, 11, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:9", "8", "", 7, 11, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "5", 8, 16, "body"⟩, ⟨"body:9", "9", "6", 8, 20, "body"⟩, ⟨"body:9", "9", "8", 8, 22, "body"⟩, ⟨"body:9", "9", "2", 8, 4, "body"⟩, ⟨"body:9", "9", "2", 8, 4, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩, ⟨"body:12", "7", "f", 6, 5, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:13", "10", "", 9, 2, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:13", "13", "6", 12, 9, "body"⟩, ⟨"body:14", "14", "2", 13, 1, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "4/a", 13, 4, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:20", "20", "3", 19, 4, "body"⟩, ⟨"body:24", "25", "", 24, 0, "body"⟩]
def instr_483_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-VII-2010", 231), ("body:2", "ACT-XXVII-1997", 571), ("body:9", "ACT-V-1898", 164), ("body:16", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:24", "ACT-XXI-1972", 498), ("body:24", "ACT-XLII-1997", 389), ("body:24", "ORD-XVIII-1999", 848), ("body:24", "ORD-XXXVII-2002", 940), ("body:24", "ACT-VII-2010", 231), ("body:24", "ACT-XL-2016", 382), ("body:24", "ORD-XVIII-1999", 848), ("body:25", "ACT-IV-1969", 87)]
def instr_483_defRefs : List (String × String × Nat) :=
  []
def instr_483 : Instr :=
  { code := "ACT-XXII-2020",
    title := "Mutual Legal Assistance (Criminal Matters) Act, 2020",
    year := 2020,
    sections := instr_483_sections,
    defs := instr_483_defs,
    internalRefs := instr_483_internalRefs,
    externalRefs := instr_483_externalRefs,
    defRefs := instr_483_defRefs }
theorem instr_483_missing_sec : internalMissingSectionFaults instr_483 = [] := by decide +kernel
theorem instr_483_omitted_sec : internalOmittedSectionFaults instr_483 = [] := by decide +kernel
theorem instr_483_missing_sub : internalMissingSubFaults instr_483 = [] := by decide +kernel
theorem instr_483_omitted_sub : internalOmittedSubFaults instr_483 = [] := by decide +kernel
theorem instr_483_external : externalFaults statuteIndex statuteIndexTree instr_483 = [("body:16", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_483_defrefs : defRefFaults instr_483 = [] := by decide +kernel
theorem instr_483_dup_secs : duplicateSectionKeys instr_483 = [] := by decide +kernel
theorem instr_483_dup_subs : duplicateSubPaths instr_483 = [] := by decide +kernel
theorem instr_483_body_gaps : bodySectionGaps instr_483 = [] := by decide +kernel

-- ACT-VII-2013: My University Islamabad Act, 2013
def instr_484_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Affiliated institution", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Board of trustees", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:College", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:Constituent college", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Controller", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:Executive Committee", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:Officer", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:Patron", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:Professor Emeritus", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:Trust", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"xxxv", .inForce⟩, ⟨"xxxvi", .inForce⟩, ⟨"xxxvii", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"9/c", .inForce⟩, ⟨"9/d", .inForce⟩, ⟨"9/e", .inForce⟩, ⟨"9/f", .inForce⟩, ⟨"9/g", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩, ⟨"b/v", .inForce⟩, ⟨"b/vi", .inForce⟩, ⟨"b/vii", .inForce⟩, ⟨"b/viii", .inForce⟩, ⟨"b/ix", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩]
def instr_484_sections_1 : List Section :=
  [⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/k", .inForce⟩, ⟨"3/l", .inForce⟩, ⟨"3/m", .inForce⟩, ⟨"3/n", .inForce⟩, ⟨"3/n/i", .inForce⟩, ⟨"3/n/ii", .inForce⟩, ⟨"3/n/iii", .inForce⟩, ⟨"3/o", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"7/e", .inForce⟩, ⟨"7/f", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩]
def instr_484_sections : List Section :=
  instr_484_sections_0 ++ (instr_484_sections_1)
def instr_484_defs : List String :=
  ["Academic Council", "Authority", "Affiliated institution", "Board", "Board of trustees", "Chancellor", "College", "Commission", "Constituent college", "Controller", "Dean", "Department", "Director", "Executive Committee", "Faculty", "Government", "Institute", "Officer", "Patron", "prescribed", "Professor Emeritus", "Principal", "Registrar", "Committee", "rules", "Trust", "University", "Vice-Chancellor"]
def instr_484_internalRefs : List InternalRef :=
  [⟨"body:19", "19", "1/e", 18, 5, "body"⟩, ⟨"body:19", "19", "1/f", 18, 7, "body"⟩, ⟨"body:19", "19", "1/g", 18, 8, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:19", "19", "1/e", 18, 5, "body"⟩, ⟨"body:20", "27", "", 26, 0, "body"⟩, ⟨"body:20", "28", "", 27, 2, "body"⟩, ⟨"body:21", "25", "", 24, 3, "body"⟩, ⟨"body:21", "21", "1/c", 20, 3, "body"⟩, ⟨"body:26", "6", "1", 5, 0, "body"⟩, ⟨"body:26", "26", "1/g", 25, 7, "body"⟩, ⟨"body:26", "26", "1/i", 25, 9, "body"⟩]
def instr_484_externalRefs : List (String × String × Nat) :=
  [("body:22", "ACT-II-1882", 23)]
def instr_484_defRefs : List (String × String × Nat) :=
  []
def instr_484 : Instr :=
  { code := "ACT-VII-2013",
    title := "My University Islamabad Act, 2013",
    year := 2013,
    sections := instr_484_sections,
    defs := instr_484_defs,
    internalRefs := instr_484_internalRefs,
    externalRefs := instr_484_externalRefs,
    defRefs := instr_484_defRefs }
theorem instr_484_missing_sec : internalMissingSectionFaults instr_484 = [] := by decide +kernel
theorem instr_484_omitted_sec : internalOmittedSectionFaults instr_484 = [] := by decide +kernel
theorem instr_484_missing_sub : internalMissingSubFaults instr_484 = [] := by decide +kernel
theorem instr_484_omitted_sub : internalOmittedSubFaults instr_484 = [] := by decide +kernel
theorem instr_484_external : externalFaults statuteIndex statuteIndexTree instr_484 = [] := by decide +kernel
theorem instr_484_defrefs : defRefFaults instr_484 = [] := by decide +kernel
theorem instr_484_dup_secs : duplicateSectionKeys instr_484 = [] := by decide +kernel
def instr_484_dup_subs_expected_0 : List (String × String) := []
theorem instr_484_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_484_sections_0, [], [], [], []⟩ = instr_484_dup_subs_expected_0 := by decide +kernel
def instr_484_dup_subs_expected_1 : List (String × String) := []
theorem instr_484_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_484_sections_1, [], [], [], []⟩ = instr_484_dup_subs_expected_1 := by decide +kernel
theorem instr_484_dup_subs : duplicateSubPaths instr_484 = instr_484_dup_subs_expected_0 ++ (instr_484_dup_subs_expected_1) := ((splitDupSub instr_484_sections_0 (instr_484_sections_1)).trans (appEq instr_484_dup_subs_0 instr_484_dup_subs_1))
theorem instr_484_body_gaps : bodySectionGaps instr_484 = [] := by decide +kernel

-- ORD-XVIII-1999: National Accountability Ordinance, 1999
def instr_485_sections_0 : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/g/xi", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"def:accused", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:appropriate Government", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:assest", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:associates", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩, ⟨"d/iv", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Benamidar", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Chairman National Accountability Bureau", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Conciliation Committee", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Judge", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Deputy Chairman National Accountability Bureau", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:National Accountability Bureau", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Freezing", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Holder of public office", .inForce⟩, ⟨"n/i", .inForce⟩, ⟨"n/ii", .inForce⟩, ⟨"n/iii", .inForce⟩, ⟨"n/iv", .inForce⟩, ⟨"n/v", .inForce⟩, ⟨"n/vi", .inForce⟩, ⟨"def:Vice-Chairman", .inForce⟩, ⟨"n/vii", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Offence", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Private Person", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:Property", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Public at Large", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Government Property", .inForce⟩, ⟨"u", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5B", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩, ⟨"b/v", .inForce⟩, ⟨"b/vi", .inForce⟩, ⟨"ba", .inForce⟩, ⟨"ba/i", .inForce⟩, ⟨"ba/ii", .inForce⟩, ⟨"ba/iii", .inForce⟩, ⟨"c", .omitted⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"aa/i", .inForce⟩, ⟨"aa/ii", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"a/v", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"a/v", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"a/vi", .inForce⟩, ⟨"a/vii", .omitted⟩, ⟨"a/viii", .inForce⟩, ⟨"a/ix", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"a/x", .inForce⟩, ⟨"a/xi", .inForce⟩, ⟨"a/xii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .omitted⟩]⟩,
   ⟨"body", "11", .omitted, []⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"c/iv", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "14", .omitted, []⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "16B", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .omitted⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .omitted⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"c", .omitted⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .omitted⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "23", .omitted, []⟩,
   ⟨"body", "24", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"ba", .inForce⟩, ⟨"c", .inForce⟩]⟩]
def instr_485_sections_1 : List Section :=
  [⟨"body", "25A", .inForce, [⟨"a", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"bb", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "31A", .omitted, []⟩,
   ⟨"body", "31B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩]⟩,
   ⟨"body", "31C", .inForce, []⟩,
   ⟨"body", "31D", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "31DD", .inForce, []⟩,
   ⟨"body", "31E", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .omitted⟩]⟩,
   ⟨"body", "32A", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "33A", .inForce, []⟩,
   ⟨"body", "33B", .inForce, []⟩,
   ⟨"body", "33C", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "33D", .inForce, []⟩,
   ⟨"body", "33E", .inForce, []⟩,
   ⟨"body", "33F", .inForce, []⟩,
   ⟨"body", "33G", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "34A", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, [⟨"2", .inForce⟩, ⟨"1", .inForce⟩]⟩,
   ⟨"sch1", "9", .inForce, []⟩,
   ⟨"sch1", "10", .inForce, []⟩,
   ⟨"sch1", "11", .inForce, []⟩,
   ⟨"sch1", "12", .inForce, []⟩,
   ⟨"sch1", "13", .inForce, []⟩,
   ⟨"sch1", "14", .inForce, []⟩]
def instr_485_sections : List Section :=
  instr_485_sections_0 ++ (instr_485_sections_1)
def instr_485_defs : List String :=
  ["accused", "appropriate Government", "assest", "associates", "Benamidar", "Chairman National Accountability Bureau", "Code", "Conciliation Committee", "Court", "Judge", "Deputy Chairman National Accountability Bureau", "National Accountability Bureau", "Freezing", "Holder of public office", "Vice-Chairman", "Offence", "Private Person", "Property", "Public at Large", "Government Property"]
def instr_485_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "2", 3, 1, "body"⟩, ⟨"body:4", "4", "3", 3, 10, "body"⟩, ⟨"body:4", "4", "4/a", 3, 12, "body"⟩, ⟨"body:4", "4", "4/b", 3, 13, "body"⟩, ⟨"body:4", "4", "4/d", 3, 15, "body"⟩, ⟨"body:4", "4", "4/a", 3, 12, "body"⟩, ⟨"body:4", "4", "4/b", 3, 13, "body"⟩, ⟨"body:4", "4", "4/c", 3, 14, "body"⟩, ⟨"body:4", "4", "4/d", 3, 15, "body"⟩, ⟨"body:4", "4", "4/e", 3, 16, "body"⟩, ⟨"body:4", "4", "4/f", 3, 17, "body"⟩, ⟨"body:4", "4", "6/a", 3, 20, "body"⟩, ⟨"body:5", "6", "b", 7, 1, "body"⟩, ⟨"body:5", "25A", "", 29, 12, "body"⟩, ⟨"body:5", "5A", "", 5, 4, "body"⟩, ⟨"body:5", "5A", "", 5, 4, "body"⟩, ⟨"body:6", "6", "iii", 7, 14, "body"⟩, ⟨"body:6", "6", "ii", 7, 14, "body"⟩, ⟨"body:9", "9", "i", 10, 18, "body"⟩, ⟨"body:9", "9", "xi", 10, 18, "body"⟩, ⟨"body:13", "12", "", 13, 15, "body"⟩, ⟨"body:15", "9", "", 10, 18, "body"⟩, ⟨"body:15", "9", "", 10, 18, "body"⟩, ⟨"body:19", "19", "1", 22, 0, "body"⟩, ⟨"body:21", "21", "1", 24, 0, "body"⟩, ⟨"body:25", "15", "", 16, 3, "body"⟩, ⟨"body:25A", "31", "", 35, 2, "body"⟩, ⟨"body:32A", "32", "", 42, 5, "body"⟩, ⟨"body:33G", "33F", "", 50, 0, "body"⟩]
def instr_485_externalRefs : List (String × String × Nat) :=
  [("body:4", "Upon the National Accountability (Amendment) Act, 2022", 962), ("body:4", "National Accountability (Amendment) Act, 2022", 962), ("body:4", "National Accountability (Second Amendment) Act, 2022", 962), ("body:4", "National Accountability (Amendment) Act, 2022", 962), ("body:4", "National Accountability (Second Amendment) Act, 2022", 962), ("body:4", "National Accountability (Amendment) Act, 2023", 962), ("body:4", "National Accountability (Amendment) Act, 2022", 962), ("body:4", "National Accountability (Second Amendment) Act, 2022", 962), ("body:4", "National Accountability (Amendment) Act, 2023", 962), ("body:4", "National Accountability (Amendment) Act, 2022", 962), ("body:4", "National Accountability (Second Amendment) Act, 2022", 962), ("body:4", "National Accountability (Amendment) Act, 2023", 962), ("body:5", "ACT-XIX-2017", 374), ("body:5", "ACT-V-1898", 164), ("body:5", "ORD-VII-1970", 764), ("body:5", "ACT-XXXIX-1952", 632), ("body:5", "National Accountability Bureau (Amendment) Ordinance, 2001", 962), ("body:6", "the Constitution", 962), ("body:7", "ACT-LXXI-1973", 151), ("body:9", "ACT-XLV-1860", 399), ("body:9", "ACT-XLV-1860", 399), ("body:9", "ACT-XLV-1860", 399), ("body:9", "ACT-XLV-1860", 399), ("body:12", "ACT-V-1908", 165), ("body:17", "ACT-V-1898", 164), ("body:30", "ACT-XLV-1860", 399), ("body:31D", "National Accountability Bureau (Second Amendment) Ordinance, 2000", 962), ("body:33", "Ehtesab Act, 1997", 962), ("body:35", "Ehtesab Act 1997", 962), ("body:35", "Ehtesab Act, 1997", 962), ("sch1:4", "ACT-XLV-1860", 399)]
def instr_485_defRefs : List (String × String × Nat) :=
  []
def instr_485 : Instr :=
  { code := "ORD-XVIII-1999",
    title := "National Accountability Ordinance, 1999",
    year := 1999,
    sections := instr_485_sections,
    defs := instr_485_defs,
    internalRefs := instr_485_internalRefs,
    externalRefs := instr_485_externalRefs,
    defRefs := instr_485_defRefs }
theorem instr_485_missing_sec : internalMissingSectionFaults instr_485 = [] := by decide +kernel
theorem instr_485_omitted_sec : internalOmittedSectionFaults instr_485 = [] := by decide +kernel
theorem instr_485_missing_sub : internalMissingSubFaults instr_485 = [("body:6", "6", "iii"), ("body:6", "6", "ii"), ("body:9", "9", "i"), ("body:9", "9", "xi")] := by decide +kernel
theorem instr_485_omitted_sub : internalOmittedSubFaults instr_485 = [] := by decide +kernel
theorem instr_485_external : externalFaults statuteIndex statuteIndexTree instr_485 = [("body:4", "Upon the National Accountability (Amendment) Act, 2022"), ("body:4", "National Accountability (Amendment) Act, 2022"), ("body:4", "National Accountability (Second Amendment) Act, 2022"), ("body:4", "National Accountability (Amendment) Act, 2022"), ("body:4", "National Accountability (Second Amendment) Act, 2022"), ("body:4", "National Accountability (Amendment) Act, 2023"), ("body:4", "National Accountability (Amendment) Act, 2022"), ("body:4", "National Accountability (Second Amendment) Act, 2022"), ("body:4", "National Accountability (Amendment) Act, 2023"), ("body:4", "National Accountability (Amendment) Act, 2022"), ("body:4", "National Accountability (Second Amendment) Act, 2022"), ("body:4", "National Accountability (Amendment) Act, 2023"), ("body:5", "National Accountability Bureau (Amendment) Ordinance, 2001"), ("body:6", "the Constitution"), ("body:31D", "National Accountability Bureau (Second Amendment) Ordinance, 2000"), ("body:33", "Ehtesab Act, 1997"), ("body:35", "Ehtesab Act 1997"), ("body:35", "Ehtesab Act, 1997")] := by decide +kernel
theorem instr_485_defrefs : defRefFaults instr_485 = [] := by decide +kernel
theorem instr_485_dup_secs : duplicateSectionKeys instr_485 = [] := by decide +kernel
def instr_485_dup_subs_expected_0 : List (String × String) := []
theorem instr_485_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_485_sections_0, [], [], [], []⟩ = instr_485_dup_subs_expected_0 := by decide +kernel
def instr_485_dup_subs_expected_1 : List (String × String) := []
theorem instr_485_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_485_sections_1, [], [], [], []⟩ = instr_485_dup_subs_expected_1 := by decide +kernel
theorem instr_485_dup_subs : duplicateSubPaths instr_485 = instr_485_dup_subs_expected_0 ++ (instr_485_dup_subs_expected_1) := ((splitDupSub instr_485_sections_0 (instr_485_sections_1)).trans (appEq instr_485_dup_subs_0 instr_485_dup_subs_1))
theorem instr_485_body_gaps : bodySectionGaps instr_485 = [] := by decide +kernel

end PkLaw.Gen
