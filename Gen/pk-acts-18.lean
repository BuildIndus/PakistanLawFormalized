-- shard-weight: 78630 heavy=false
-- Generated shard pk-acts-18 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-IV-2026, ACT-XVIII-1976, ACT-LIII-2023, ACT-VI-1993, ACT-VII-2018, ORD-XIX-1949, ACT-XIX-1972, ACT-XIV-2018, ACT-XXVII-2021, ORD-XXVIII-1985, ACT-V-2010, ORD-XXIX-2002, ACT-XVI-2012, ACT-XL-2025, ACT-XXXII-2017, ACT-VIII-2012, ACT-XIX-2013, ORD-VIII-2000, ACT-XIII-2011, ORD-XXXIX-1980, ACT-XXIV-2010, ORD-XX-2002, ACT-XXX-2016, ACT-VII-2025, ACT-XXXVII-2024, ACT-VIII-1994, ACT-LXI-1973, ACT-XI-1991, ORD-XL-2000, ACT-XVII-2022, ORD-I-1979, ORD-III-1979, ORD-LIV-2002, ACT-XIII-2021, ACT-III-2007, ACT-VI-2025, ORD-XXXVII-2000, ORD-VII-1965, ORD-LXXI-2002, ACT-LII-2023, ACT-XIX-2022, ACT-XIV-1972, ACT-XV-2022, ORD-XCIX-2002, ACT-I-2004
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

-- ACT-IV-2026: National Agri-trade and Food Safety Authority Act, 2026
def instr_486_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxii/a", .inForce⟩, ⟨"xxii/b", .inForce⟩, ⟨"xxii/c", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"xxix/a", .inForce⟩, ⟨"xxix/b", .inForce⟩, ⟨"xxix/c", .inForce⟩, ⟨"xxix/d", .inForce⟩, ⟨"xxix/e", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"xxxv", .inForce⟩, ⟨"xxxvi", .inForce⟩, ⟨"xxxvii", .inForce⟩, ⟨"xxxviii", .inForce⟩, ⟨"xxxix", .inForce⟩, ⟨"xl", .inForce⟩, ⟨"xli", .inForce⟩, ⟨"xlii", .inForce⟩, ⟨"xliii", .inForce⟩, ⟨"xliv", .inForce⟩, ⟨"xliv/a", .inForce⟩, ⟨"xliv/b", .inForce⟩, ⟨"xliv/c", .inForce⟩, ⟨"xliv/d", .inForce⟩, ⟨"xlv", .inForce⟩, ⟨"xlvi", .inForce⟩, ⟨"xlvii", .inForce⟩, ⟨"xlviii", .inForce⟩, ⟨"xlix", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/e/i", .inForce⟩, ⟨"1/e/ii", .inForce⟩, ⟨"1/e/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"1/xii", .inForce⟩, ⟨"1/xiii", .inForce⟩, ⟨"1/xiv", .inForce⟩, ⟨"1/xv", .inForce⟩, ⟨"1/xvi", .inForce⟩, ⟨"1/xvii", .inForce⟩, ⟨"1/xviii", .inForce⟩, ⟨"1/xix", .inForce⟩, ⟨"1/xx", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"i", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"v", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"xxii", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩]
def instr_486_sections_1 : List Section :=
  [⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/a/v", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_486_sections : List Section :=
  instr_486_sections_0 ++ (instr_486_sections_1)
def instr_486_defs : List String :=
  []
def instr_486_internalRefs : List InternalRef :=
  [⟨"body:2", "10", "", 9, 4, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "42", "", 41, 5, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:18", "20", "", 19, 27, "body"⟩, ⟨"body:19", "20", "", 19, 27, "body"⟩, ⟨"body:21", "20", "", 19, 27, "body"⟩, ⟨"body:27", "5", "1", 4, 0, "body"⟩, ⟨"body:28", "28", "1", 27, 0, "body"⟩, ⟨"body:29", "16", "", 15, 17, "body"⟩, ⟨"body:29", "16", "", 15, 17, "body"⟩, ⟨"body:32", "32", "1", 31, 0, "body"⟩, ⟨"body:38", "34", "", 33, 7, "body"⟩, ⟨"body:38", "38", "1", 37, 0, "body"⟩, ⟨"body:39", "34", "", 33, 7, "body"⟩, ⟨"body:42", "42", "1", 41, 0, "body"⟩]
def instr_486_externalRefs : List (String × String × Nat) :=
  [("body:2", "Drug Regulatory Authority of Pakistan Act, 2012", 962), ("body:22", "ACT-V-1898", 164), ("body:22", "ACT-V-1898", 164), ("body:31", "ACT-V-2019-2", 186), ("body:34", "ACT-LXXV-1976", 155), ("body:34", "ORD-XLIX-1979", 822), ("body:34", "ORD-II-1971", 678), ("body:34", "Agricultural Produce (Grading and Marking) Act, 1937", 962), ("body:35", "ACT-XLV-1860", 399), ("body:42", "ACT-XXXIV-2017", 625)]
def instr_486_defRefs : List (String × String × Nat) :=
  []
def instr_486 : Instr :=
  { code := "ACT-IV-2026",
    title := "National Agri-trade and Food Safety Authority Act, 2026",
    year := 2026,
    sections := instr_486_sections,
    defs := instr_486_defs,
    internalRefs := instr_486_internalRefs,
    externalRefs := instr_486_externalRefs,
    defRefs := instr_486_defRefs }
theorem instr_486_missing_sec : internalMissingSectionFaults instr_486 = [] := by decide +kernel
theorem instr_486_omitted_sec : internalOmittedSectionFaults instr_486 = [] := by decide +kernel
theorem instr_486_missing_sub : internalMissingSubFaults instr_486 = [] := by decide +kernel
theorem instr_486_omitted_sub : internalOmittedSubFaults instr_486 = [] := by decide +kernel
theorem instr_486_external : externalFaults statuteIndex statuteIndexTree instr_486 = [("body:2", "Drug Regulatory Authority of Pakistan Act, 2012"), ("body:34", "Agricultural Produce (Grading and Marking) Act, 1937")] := by decide +kernel
theorem instr_486_defrefs : defRefFaults instr_486 = [] := by decide +kernel
theorem instr_486_dup_secs : duplicateSectionKeys instr_486 = [] := by decide +kernel
def instr_486_dup_subs_expected_0 : List (String × String) := [("body:21", "i")]
theorem instr_486_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_486_sections_0, [], [], [], []⟩ = instr_486_dup_subs_expected_0 := by decide +kernel
def instr_486_dup_subs_expected_1 : List (String × String) := []
theorem instr_486_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_486_sections_1, [], [], [], []⟩ = instr_486_dup_subs_expected_1 := by decide +kernel
theorem instr_486_dup_subs : duplicateSubPaths instr_486 = instr_486_dup_subs_expected_0 ++ (instr_486_dup_subs_expected_1) := ((splitDupSub instr_486_sections_0 (instr_486_sections_1)).trans (appEq instr_486_dup_subs_0 instr_486_dup_subs_1))
theorem instr_486_body_gaps : bodySectionGaps instr_486 = [] := by decide +kernel

-- ACT-XVIII-1976: National and Provincial Assemblies (Elections to Reserved Seats) Act, 1976
def instr_487_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Article", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Assembly", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:candidate", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"def:Commissioner", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:constituency", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:election", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:election petition", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:returned candidate", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:Tribunal", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"def:election expenses", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"f/i", .inForce⟩, ⟨"f/ii", .inForce⟩, ⟨"f/iii", .inForce⟩, ⟨"f/iv", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .omitted, []⟩]
def instr_487_defs : List String :=
  ["Article", "Assembly", "candidate", "Commission", "Commissioner", "constituency", "election", "election petition", "member", "prescribed", "returned candidate", "Tribunal", "election expenses"]
def instr_487_internalRefs : List InternalRef :=
  [⟨"body:2", "12", "", 11, 2, "body"⟩, ⟨"body:2", "17", "", 16, 2, "body"⟩, ⟨"body:9", "9", "2", 8, 1, "body"⟩, ⟨"body:9", "9", "2", 8, 1, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:11", "10", "", 9, 6, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:13", "12", "2", 11, 1, "body"⟩, ⟨"body:16", "12", "", 11, 2, "body"⟩, ⟨"body:16", "13", "", 12, 6, "body"⟩, ⟨"body:16", "14", "", 13, 0, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:22", "12", "", 11, 2, "body"⟩, ⟨"body:23", "14", "", 13, 0, "body"⟩, ⟨"body:23", "15", "", 14, 9, "body"⟩, ⟨"body:23", "22", "4", 21, 6, "body"⟩, ⟨"body:25", "25", "3", 24, 2, "body"⟩, ⟨"body:26", "12", "", 11, 2, "body"⟩, ⟨"body:26", "26", "1", 25, 0, "body"⟩, ⟨"body:32", "27", "", 26, 6, "body"⟩, ⟨"body:34", "34", "1", 33, 0, "body"⟩, ⟨"body:37", "27", "", 26, 6, "body"⟩, ⟨"body:37", "37", "1", 36, 0, "body"⟩, ⟨"body:37", "37", "2", 36, 1, "body"⟩, ⟨"body:38", "9", "", 8, 8, "body"⟩, ⟨"body:40", "40", "1", 39, 0, "body"⟩, ⟨"body:42", "10", "", 9, 6, "body"⟩, ⟨"body:45", "9", "", 8, 8, "body"⟩, ⟨"body:45", "10", "", 9, 6, "body"⟩, ⟨"body:49", "9", "", 8, 8, "body"⟩, ⟨"body:49", "10", "", 9, 6, "body"⟩]
def instr_487_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962), ("body:2", "ACT-XXXIV-1974", 623), ("body:2", "Delimitation of Constituencies Order, 1970", 962), ("body:15", "ACT-V-1908", 165), ("body:22", "ACT-V-1908", 165), ("body:22", "Act the Evidence Act, 1872", 962), ("body:24", "ACT-V-1908", 165), ("body:24", "ACT-V-1898", 164), ("body:24", "ACT-V-1898", 164), ("body:25", "ACT-XLV-1860", 399), ("body:44", "ACT-V-1898", 164), ("body:48", "Companies Act, 1913", 962)]
def instr_487_defRefs : List (String × String × Nat) :=
  []
def instr_487 : Instr :=
  { code := "ACT-XVIII-1976",
    title := "National and Provincial Assemblies (Elections to Reserved Seats) Act, 1976",
    year := 1976,
    sections := instr_487_sections,
    defs := instr_487_defs,
    internalRefs := instr_487_internalRefs,
    externalRefs := instr_487_externalRefs,
    defRefs := instr_487_defRefs }
theorem instr_487_missing_sec : internalMissingSectionFaults instr_487 = [] := by decide +kernel
theorem instr_487_omitted_sec : internalOmittedSectionFaults instr_487 = [] := by decide +kernel
theorem instr_487_missing_sub : internalMissingSubFaults instr_487 = [] := by decide +kernel
theorem instr_487_omitted_sub : internalOmittedSubFaults instr_487 = [] := by decide +kernel
theorem instr_487_external : externalFaults statuteIndex statuteIndexTree instr_487 = [("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:2", "Delimitation of Constituencies Order, 1970"), ("body:22", "Act the Evidence Act, 1872"), ("body:48", "Companies Act, 1913")] := by decide +kernel
theorem instr_487_defrefs : defRefFaults instr_487 = [] := by decide +kernel
theorem instr_487_dup_secs : duplicateSectionKeys instr_487 = [] := by decide +kernel
theorem instr_487_dup_subs : duplicateSubPaths instr_487 = [("body:2", "i"), ("body:2", "ii")] := by decide +kernel
theorem instr_487_body_gaps : bodySectionGaps instr_487 = [] := by decide +kernel

-- ACT-LIII-2023: National Anti-Money Laundering and Counter Financing of Terrorism Authority Act, 2023
def instr_488_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Competent authorities", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Director General", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Division concerned", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Regulations", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩]⟩]
def instr_488_defs : List String :=
  ["Authority", "Competent authorities", "Director General", "Division concerned", "Rules", "Regulations", "Prescribed"]
def instr_488_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:2", "9", "", 8, 20, "body"⟩, ⟨"body:6", "6", "2/g", 5, 8, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:20", "24", "", 23, 0, "body"⟩, ⟨"body:20", "20", "2", 19, 1, "body"⟩, ⟨"body:22", "22", "1/a", 21, 1, "body"⟩, ⟨"body:22", "22", "1/b", 21, 2, "body"⟩]
def instr_488_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-VII-2010", 231), ("body:20", "ACT-VII-2010", 231), ("body:21", "ACT-XLV-1860", 399)]
def instr_488_defRefs : List (String × String × Nat) :=
  []
def instr_488 : Instr :=
  { code := "ACT-LIII-2023",
    title := "National Anti-Money Laundering and Counter Financing of Terrorism Authority Act, 2023",
    year := 2023,
    sections := instr_488_sections,
    defs := instr_488_defs,
    internalRefs := instr_488_internalRefs,
    externalRefs := instr_488_externalRefs,
    defRefs := instr_488_defRefs }
theorem instr_488_missing_sec : internalMissingSectionFaults instr_488 = [("body:20", "24")] := by decide +kernel
theorem instr_488_omitted_sec : internalOmittedSectionFaults instr_488 = [] := by decide +kernel
theorem instr_488_missing_sub : internalMissingSubFaults instr_488 = [] := by decide +kernel
theorem instr_488_omitted_sub : internalOmittedSubFaults instr_488 = [] := by decide +kernel
theorem instr_488_external : externalFaults statuteIndex statuteIndexTree instr_488 = [] := by decide +kernel
theorem instr_488_defrefs : defRefFaults instr_488 = [] := by decide +kernel
theorem instr_488_dup_secs : duplicateSectionKeys instr_488 = [] := by decide +kernel
theorem instr_488_dup_subs : duplicateSubPaths instr_488 = [] := by decide +kernel
theorem instr_488_body_gaps : bodySectionGaps instr_488 = [] := by decide +kernel

-- ACT-VI-1993: National Archives Act, 1993
def instr_489_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Administrative Division", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Director General", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:National Archives", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:public office", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:public record", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩]
def instr_489_defs : List String :=
  ["Administrative Division", "Board", "Director General", "National Archives", "public office", "public record"]
def instr_489_internalRefs : List InternalRef :=
  [⟨"body:6", "5", "", 4, 1, "body"⟩, ⟨"body:8", "2", "e/i", 1, 12, "body"⟩, ⟨"body:8", "2", "e/ii", 1, 13, "body"⟩, ⟨"body:9", "6", "", 5, 1, "body"⟩, ⟨"body:9", "7", "", 6, 2, "body"⟩]
def instr_489_externalRefs : List (String × String × Nat) :=
  []
def instr_489_defRefs : List (String × String × Nat) :=
  []
def instr_489 : Instr :=
  { code := "ACT-VI-1993",
    title := "National Archives Act, 1993",
    year := 1993,
    sections := instr_489_sections,
    defs := instr_489_defs,
    internalRefs := instr_489_internalRefs,
    externalRefs := instr_489_externalRefs,
    defRefs := instr_489_defRefs }
theorem instr_489_missing_sec : internalMissingSectionFaults instr_489 = [] := by decide +kernel
theorem instr_489_omitted_sec : internalOmittedSectionFaults instr_489 = [] := by decide +kernel
theorem instr_489_missing_sub : internalMissingSubFaults instr_489 = [] := by decide +kernel
theorem instr_489_omitted_sub : internalOmittedSubFaults instr_489 = [] := by decide +kernel
theorem instr_489_external : externalFaults statuteIndex statuteIndexTree instr_489 = [] := by decide +kernel
theorem instr_489_defrefs : defRefFaults instr_489 = [] := by decide +kernel
theorem instr_489_dup_secs : duplicateSectionKeys instr_489 = [] := by decide +kernel
theorem instr_489_dup_subs : duplicateSubPaths instr_489 = [] := by decide +kernel
theorem instr_489_body_gaps : bodySectionGaps instr_489 = [] := by decide +kernel

-- ACT-VII-2018: National Assembly Secretariat Employees Act, 2018
def instr_490_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:ad hoc appointment", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:competent authority", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:Constitution", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:deputation", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:directions", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:employee", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:Finance Committee", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:initial appointment", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:pay", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:permanent post", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:post", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:Secretariat", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:Secretary", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"def:selection authority", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"def:Speaker", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:temporary post", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "8", .omitted, []⟩,
   ⟨"body", "9", .omitted, []⟩,
   ⟨"body", "10", .omitted, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "12", .omitted, []⟩,
   ⟨"body", "13", .omitted, []⟩,
   ⟨"body", "14", .omitted, []⟩,
   ⟨"body", "15", .omitted, []⟩,
   ⟨"body", "16", .omitted, []⟩,
   ⟨"body", "17", .omitted, []⟩,
   ⟨"body", "18", .omitted, []⟩,
   ⟨"body", "19", .omitted, []⟩,
   ⟨"body", "20", .omitted, []⟩,
   ⟨"body", "21", .omitted, []⟩,
   ⟨"body", "22", .omitted, []⟩,
   ⟨"body", "23", .omitted, []⟩,
   ⟨"body", "24", .omitted, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .omitted, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .omitted, []⟩,
   ⟨"body", "29", .omitted, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩]
def instr_490_defs : List String :=
  ["ad hoc appointment", "competent authority", "Constitution", "deputation", "directions", "employee", "Finance Committee", "Government", "initial appointment", "pay", "permanent post", "post", "prescribed", "rules", "Secretariat", "Secretary", "selection authority", "Speaker", "temporary post"]
def instr_490_internalRefs : List InternalRef :=
  [⟨"body:4", "6", "", 5, 7, "body"⟩, ⟨"body:4", "4", "2", 3, 2, "body"⟩, ⟨"body:6", "5", "", 4, 5, "body"⟩, ⟨"body:6", "5", "", 4, 5, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩]
def instr_490_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-LXXI-1973", 151), ("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2", "the Constitution", 962), ("body:2", "ACT-LXXI-1973", 151), ("body:2", "the Constitution", 962), ("body:4", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:4", "National Assembly Secretariat Employees (Amendment) Act, 2025", 962), ("body:5", "ACT-LXXI-1973", 151), ("body:5", "ACT-LXXI-1973", 151), ("body:6", "National Assembly Secretariat Employees (Amendment) Act, 2025", 962), ("body:7", "National Assembly Secretariat Employees (Amendment) Act, 2025", 962)]
def instr_490_defRefs : List (String × String × Nat) :=
  []
def instr_490 : Instr :=
  { code := "ACT-VII-2018",
    title := "National Assembly Secretariat Employees Act, 2018",
    year := 2018,
    sections := instr_490_sections,
    defs := instr_490_defs,
    internalRefs := instr_490_internalRefs,
    externalRefs := instr_490_externalRefs,
    defRefs := instr_490_defRefs }
theorem instr_490_missing_sec : internalMissingSectionFaults instr_490 = [] := by decide +kernel
theorem instr_490_omitted_sec : internalOmittedSectionFaults instr_490 = [] := by decide +kernel
theorem instr_490_missing_sub : internalMissingSubFaults instr_490 = [] := by decide +kernel
theorem instr_490_omitted_sub : internalOmittedSubFaults instr_490 = [] := by decide +kernel
theorem instr_490_external : externalFaults statuteIndex statuteIndexTree instr_490 = [("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:4", "the Constitution of the Islamic Republic of Pakistan"), ("body:4", "National Assembly Secretariat Employees (Amendment) Act, 2025"), ("body:6", "National Assembly Secretariat Employees (Amendment) Act, 2025"), ("body:7", "National Assembly Secretariat Employees (Amendment) Act, 2025")] := by decide +kernel
theorem instr_490_defrefs : defRefFaults instr_490 = [] := by decide +kernel
theorem instr_490_dup_secs : duplicateSectionKeys instr_490 = [] := by decide +kernel
theorem instr_490_dup_subs : duplicateSubPaths instr_490 = [("body:2", "1/a"), ("body:2", "1/b")] := by decide +kernel
theorem instr_490_body_gaps : bodySectionGaps instr_490 = [] := by decide +kernel

-- ORD-XIX-1949: National Bank of Pakistan (NBP) Ordinance, 1949
def instr_491_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:the Bank", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:the Central Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Local Board", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:dividend", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:goods", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:general meeting", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:local meeting", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:meeting", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:Managing Director", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:special meeting", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:special local meeting", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:special resolution", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:special local resolution", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .omitted, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/prov", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"12/a", .inForce⟩, ⟨"12/b", .inForce⟩, ⟨"12/c", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩, ⟨"21", .inForce⟩, ⟨"21/a", .inForce⟩, ⟨"21/b", .inForce⟩, ⟨"22", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "26A", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1A/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/xiv", .inForce⟩, ⟨"2/xv", .inForce⟩, ⟨"2/xvi", .inForce⟩, ⟨"2/xvii", .inForce⟩, ⟨"2/xviii", .inForce⟩, ⟨"2/xix", .inForce⟩, ⟨"2/xx", .inForce⟩, ⟨"2/xxi", .inForce⟩, ⟨"2/xxii", .inForce⟩, ⟨"2/xxiii", .inForce⟩, ⟨"2/xxiv", .inForce⟩, ⟨"2/xxv", .inForce⟩, ⟨"2/xxvi", .inForce⟩, ⟨"2/xxvii", .inForce⟩, ⟨"2/xxviii", .inForce⟩, ⟨"2/xxix", .inForce⟩, ⟨"2/xxx", .inForce⟩, ⟨"2/xxxi", .inForce⟩, ⟨"2/xxxii", .inForce⟩, ⟨"2/xxxiii", .inForce⟩, ⟨"2/xxxiv", .inForce⟩, ⟨"2/xxxv", .inForce⟩]⟩,
   ⟨"body", "33", .omitted, []⟩]
def instr_491_defs : List String :=
  ["the Bank", "the Central Board", "Local Board", "Director", "Member", "dividend", "goods", "general meeting", "local meeting", "meeting", "prescribed", "Managing Director", "special meeting", "special local meeting", "special resolution", "special local resolution"]
def instr_491_internalRefs : List InternalRef :=
  [⟨"body:6", "11", "", 10, 0, "body"⟩, ⟨"body:8", "8", "5", 7, 6, "body"⟩, ⟨"body:8", "8", "5", 7, 6, "body"⟩, ⟨"body:9", "8", "", 7, 7, "body"⟩, ⟨"body:13", "8", "5", 7, 6, "body"⟩, ⟨"body:13", "12", "", 11, 0, "body"⟩, ⟨"body:14", "16", "", 15, 5, "body"⟩, ⟨"body:14", "8", "5", 7, 6, "body"⟩, ⟨"body:17", "15", "a", 14, 0, "body"⟩, ⟨"body:17", "17", "3/h", 16, 18, "body"⟩, ⟨"body:17", "17", "3/i", 16, 19, "body"⟩, ⟨"body:17", "17", "2", 16, 1, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "2/b", 16, 2, "body"⟩, ⟨"body:17", "17", "3/b", 16, 12, "body"⟩, ⟨"body:17", "17", "3/i", 16, 19, "body"⟩, ⟨"body:18", "21", "2", 20, 2, "body"⟩, ⟨"body:18", "21", "2", 20, 2, "body"⟩, ⟨"body:20", "17", "", 16, 23, "body"⟩, ⟨"body:20", "21", "2", 20, 2, "body"⟩, ⟨"body:21", "14", "1/b", 13, 2, "body"⟩, ⟨"body:21", "15", "d", 14, 4, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:26", "25", "", 24, 39, "body"⟩, ⟨"body:26A", "25", "", 24, 39, "body"⟩, ⟨"body:26A", "26", "", 25, 6, "body"⟩]
def instr_491_externalRefs : List (String × String × Nat) :=
  [("body:17", "Cooperative Societies Act, 1912", 962), ("body:31", "Nothing in the Companies Act, 1913", 962)]
def instr_491_defRefs : List (String × String × Nat) :=
  []
def instr_491 : Instr :=
  { code := "ORD-XIX-1949",
    title := "National Bank of Pakistan (NBP) Ordinance, 1949",
    year := 1949,
    sections := instr_491_sections,
    defs := instr_491_defs,
    internalRefs := instr_491_internalRefs,
    externalRefs := instr_491_externalRefs,
    defRefs := instr_491_defRefs }
theorem instr_491_missing_sec : internalMissingSectionFaults instr_491 = [] := by decide +kernel
theorem instr_491_omitted_sec : internalOmittedSectionFaults instr_491 = [] := by decide +kernel
theorem instr_491_missing_sub : internalMissingSubFaults instr_491 = [] := by decide +kernel
theorem instr_491_omitted_sub : internalOmittedSubFaults instr_491 = [] := by decide +kernel
theorem instr_491_external : externalFaults statuteIndex statuteIndexTree instr_491 = [("body:17", "Cooperative Societies Act, 1912"), ("body:31", "Nothing in the Companies Act, 1913")] := by decide +kernel
theorem instr_491_defrefs : defRefFaults instr_491 = [] := by decide +kernel
theorem instr_491_dup_secs : duplicateSectionKeys instr_491 = [] := by decide +kernel
theorem instr_491_dup_subs : duplicateSubPaths instr_491 = [("body:32", "2/ii")] := by decide +kernel
theorem instr_491_body_gaps : bodySectionGaps instr_491 = [] := by decide +kernel

-- ACT-XIX-1972: National Book Foundation Act, 1972
def instr_492_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:books", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Foundation", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/i", .inForce⟩, ⟨"7/ii", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩]
def instr_492_defs : List String :=
  ["books", "Foundation"]
def instr_492_internalRefs : List InternalRef :=
  []
def instr_492_externalRefs : List (String × String × Nat) :=
  []
def instr_492_defRefs : List (String × String × Nat) :=
  []
def instr_492 : Instr :=
  { code := "ACT-XIX-1972",
    title := "National Book Foundation Act, 1972",
    year := 1972,
    sections := instr_492_sections,
    defs := instr_492_defs,
    internalRefs := instr_492_internalRefs,
    externalRefs := instr_492_externalRefs,
    defRefs := instr_492_defRefs }
theorem instr_492_missing_sec : internalMissingSectionFaults instr_492 = [] := by decide +kernel
theorem instr_492_omitted_sec : internalOmittedSectionFaults instr_492 = [] := by decide +kernel
theorem instr_492_missing_sub : internalMissingSubFaults instr_492 = [] := by decide +kernel
theorem instr_492_omitted_sub : internalOmittedSubFaults instr_492 = [] := by decide +kernel
theorem instr_492_external : externalFaults statuteIndex statuteIndexTree instr_492 = [] := by decide +kernel
theorem instr_492_defrefs : defRefFaults instr_492 = [] := by decide +kernel
theorem instr_492_dup_secs : duplicateSectionKeys instr_492 = [] := by decide +kernel
theorem instr_492_dup_subs : duplicateSubPaths instr_492 = [("body:4", "1"), ("body:4", "2"), ("body:4", "3")] := by decide +kernel
theorem instr_492_body_gaps : bodySectionGaps instr_492 = [] := by decide +kernel

-- ACT-XIV-2018: National Civic Education Commission Act, 2018
def instr_493_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:civic education", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Constitution", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Government", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩]
def instr_493_defs : List String :=
  ["civic education", "Commission", "Constitution", "Government"]
def instr_493_internalRefs : List InternalRef :=
  []
def instr_493_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:7", "the Constitution", 962), ("body:7", "the Constitution", 962), ("body:7", "the Constitution", 962), ("body:7", "the Constitution", 962)]
def instr_493_defRefs : List (String × String × Nat) :=
  []
def instr_493 : Instr :=
  { code := "ACT-XIV-2018",
    title := "National Civic Education Commission Act, 2018",
    year := 2018,
    sections := instr_493_sections,
    defs := instr_493_defs,
    internalRefs := instr_493_internalRefs,
    externalRefs := instr_493_externalRefs,
    defRefs := instr_493_defRefs }
theorem instr_493_missing_sec : internalMissingSectionFaults instr_493 = [] := by decide +kernel
theorem instr_493_omitted_sec : internalOmittedSectionFaults instr_493 = [] := by decide +kernel
theorem instr_493_missing_sub : internalMissingSubFaults instr_493 = [] := by decide +kernel
theorem instr_493_omitted_sub : internalOmittedSubFaults instr_493 = [] := by decide +kernel
theorem instr_493_external : externalFaults statuteIndex statuteIndexTree instr_493 = [("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:7", "the Constitution"), ("body:7", "the Constitution"), ("body:7", "the Constitution"), ("body:7", "the Constitution")] := by decide +kernel
theorem instr_493_defrefs : defRefFaults instr_493 = [] := by decide +kernel
theorem instr_493_dup_secs : duplicateSectionKeys instr_493 = [] := by decide +kernel
theorem instr_493_dup_subs : duplicateSubPaths instr_493 = [] := by decide +kernel
theorem instr_493_body_gaps : bodySectionGaps instr_493 = [] := by decide +kernel

-- ACT-XXVII-2021: National College of Arts Institute Act, 2021
def instr_494_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Board of Governors", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:College", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:College teacher", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:constitutent institution", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Controller of Examinations", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Deans", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:department", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:Representation Committees", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Scrutiny Committee", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:Secretariat", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:teachers", .inForce⟩, ⟨"y", .inForce⟩, ⟨"def:Treasurer", .inForce⟩, ⟨"z", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"xxxii", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/n/i", .inForce⟩, ⟨"2/n/ii", .inForce⟩, ⟨"2/n/iii", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩]
def instr_494_sections_1 : List Section :=
  [⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_494_sections : List Section :=
  instr_494_sections_0 ++ (instr_494_sections_1)
def instr_494_defs : List String :=
  ["Academic Council", "Authority", "Board of Governors", "Chairperson", "Chancellor", "College", "College teacher", "Commission", "constitutent institution", "Controller of Examinations", "Deans", "department", "Director", "Faculty", "Government", "prescribed", "Registrar", "Representation Committees", "Review Panel", "Scrutiny Committee", "Secretariat", "Rules", "Syndicate", "teachers", "Treasurer", "Vice-Chancellor"]
def instr_494_internalRefs : List InternalRef :=
  [⟨"body:2", "15", "", 14, 13, "body"⟩, ⟨"body:2", "3", "", 2, 13, "body"⟩, ⟨"body:2", "23", "", 22, 13, "body"⟩, ⟨"body:2", "10", "", 9, 17, "body"⟩, ⟨"body:3", "15", "", 14, 13, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩, ⟨"body:13", "29", "", 28, 0, "body"⟩, ⟨"body:19", "23", "", 22, 13, "body"⟩, ⟨"body:19", "19", "1/c", 18, 3, "body"⟩, ⟨"body:21", "23", "", 22, 13, "body"⟩, ⟨"body:21", "21", "1/c", 20, 3, "body"⟩, ⟨"body:21", "21", "1/d", 20, 4, "body"⟩, ⟨"body:23", "16", "", 15, 22, "body"⟩, ⟨"body:23", "19", "", 18, 13, "body"⟩, ⟨"body:23", "21", "", 20, 13, "body"⟩, ⟨"body:25", "25", "1/a", 24, 1, "body"⟩, ⟨"body:25", "25", "1/k", 24, 11, "body"⟩, ⟨"body:26", "6", "1", 5, 0, "body"⟩, ⟨"body:27", "27", "2", 26, 1, "body"⟩, ⟨"body:38", "26", "", 25, 13, "body"⟩, ⟨"body:39", "3", "1", 2, 0, "body"⟩]
def instr_494_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:3", "ORD-XXVIII-1985", 899), ("body:3", "ORD-LIII-2002", 717), ("body:20", "ACT-II-1882", 23), ("body:33", "ACT-XIX-1925", 359), ("body:40", "ORD-XXVIII-1985", 899)]
def instr_494_defRefs : List (String × String × Nat) :=
  []
def instr_494 : Instr :=
  { code := "ACT-XXVII-2021",
    title := "National College of Arts Institute Act, 2021",
    year := 2021,
    sections := instr_494_sections,
    defs := instr_494_defs,
    internalRefs := instr_494_internalRefs,
    externalRefs := instr_494_externalRefs,
    defRefs := instr_494_defRefs }
theorem instr_494_missing_sec : internalMissingSectionFaults instr_494 = [] := by decide +kernel
theorem instr_494_omitted_sec : internalOmittedSectionFaults instr_494 = [] := by decide +kernel
theorem instr_494_missing_sub : internalMissingSubFaults instr_494 = [] := by decide +kernel
theorem instr_494_omitted_sub : internalOmittedSubFaults instr_494 = [] := by decide +kernel
theorem instr_494_external : externalFaults statuteIndex statuteIndexTree instr_494 = [] := by decide +kernel
theorem instr_494_defrefs : defRefFaults instr_494 = [] := by decide +kernel
theorem instr_494_dup_secs : duplicateSectionKeys instr_494 = [] := by decide +kernel
def instr_494_dup_subs_expected_0 : List (String × String) := []
theorem instr_494_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_494_sections_0, [], [], [], []⟩ = instr_494_dup_subs_expected_0 := by decide +kernel
def instr_494_dup_subs_expected_1 : List (String × String) := []
theorem instr_494_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_494_sections_1, [], [], [], []⟩ = instr_494_dup_subs_expected_1 := by decide +kernel
theorem instr_494_dup_subs : duplicateSubPaths instr_494 = instr_494_dup_subs_expected_0 ++ (instr_494_dup_subs_expected_1) := ((splitDupSub instr_494_sections_0 (instr_494_sections_1)).trans (appEq instr_494_dup_subs_0 instr_494_dup_subs_1))
theorem instr_494_body_gaps : bodySectionGaps instr_494 = [] := by decide +kernel

-- ORD-XXVIII-1985: National College of Arts Ordinance, 1985
def instr_495_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:College", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Controlling Authority", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Patron", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Principal", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"1/xii", .inForce⟩, ⟨"1/xiii", .inForce⟩, ⟨"1/xiv", .inForce⟩, ⟨"1/xv", .inForce⟩, ⟨"1/xvi", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/xiv", .inForce⟩, ⟨"2/xv", .inForce⟩, ⟨"2/xvi", .inForce⟩, ⟨"2/xvii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_495_defs : List String :=
  ["Board", "Chairman", "College", "Commission", "Controlling Authority", "Member", "Patron", "prescribed", "Principal"]
def instr_495_internalRefs : List InternalRef :=
  [⟨"body:15", "14", "", 13, 11, "body"⟩, ⟨"body:16", "4", "1", 3, 0, "body"⟩]
def instr_495_externalRefs : List (String × String × Nat) :=
  []
def instr_495_defRefs : List (String × String × Nat) :=
  []
def instr_495 : Instr :=
  { code := "ORD-XXVIII-1985",
    title := "National College of Arts Ordinance, 1985",
    year := 1985,
    sections := instr_495_sections,
    defs := instr_495_defs,
    internalRefs := instr_495_internalRefs,
    externalRefs := instr_495_externalRefs,
    defRefs := instr_495_defRefs }
theorem instr_495_missing_sec : internalMissingSectionFaults instr_495 = [] := by decide +kernel
theorem instr_495_omitted_sec : internalOmittedSectionFaults instr_495 = [] := by decide +kernel
theorem instr_495_missing_sub : internalMissingSubFaults instr_495 = [] := by decide +kernel
theorem instr_495_omitted_sub : internalOmittedSubFaults instr_495 = [] := by decide +kernel
theorem instr_495_external : externalFaults statuteIndex statuteIndexTree instr_495 = [] := by decide +kernel
theorem instr_495_defrefs : defRefFaults instr_495 = [] := by decide +kernel
theorem instr_495_dup_secs : duplicateSectionKeys instr_495 = [] := by decide +kernel
theorem instr_495_dup_subs : duplicateSubPaths instr_495 = [] := by decide +kernel
theorem instr_495_body_gaps : bodySectionGaps instr_495 = [] := by decide +kernel

-- ACT-V-2010: National Command Authority (NCA) Act, 2010
def instr_496_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:employee", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Strategic Organization", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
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
   ⟨"sch1", "20", .inForce, []⟩]
def instr_496_defs : List String :=
  ["Authority", "Chairman", "employee", "Strategic Organization", "prescribed"]
def instr_496_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 15, "body"⟩, ⟨"body:9", "8", "", 7, 0, "body"⟩]
def instr_496_externalRefs : List (String × String × Nat) :=
  [("body:9", "ACT-XXXIX-1952", 632), ("body:9", "ACT-VI-1953", 199), ("body:9", "Pakistan Navy Ordinance 1963", 962), ("body:9", "ACT-XXXIX-1952", 632), ("body:12", "ACT-XXXIX-1952", 632), ("body:12", "Pakistan Navy Ordinance 1963", 962), ("body:12", "ACT-VI-1953", 199), ("body:12", "ACT-V-1898", 164), ("body:14", "Industrial Relations Act, 2008", 962), ("body:21", "ACT-LXXI-1973", 151), ("body:21", "ORD-XVII-1965", 842), ("body:21", "ORD-XX-1981", 861), ("sch1:1", "ACT-XLV-1860", 399), ("sch1:2", "ACT-XXXIX-1950", 631), ("sch1:3", "ORD-III-2001", 688), ("sch1:4", "ACT-V-2004", 178), ("sch1:5", "ORD-XX-1965", 855), ("sch1:6", "ACT-XIX-1923", 358), ("sch1:7", "ACT-VI-1908", 195), ("sch1:8", "ACT-LXVIII-1973", 148), ("sch1:9", "ACT-VII-1974", 224), ("sch1:10", "ORD-XVIII-1999", 848), ("sch1:11", "ACT-II-1947", 32), ("sch1:12", "ACT-IV-1969", 87), ("sch1:13", "Anti-Money Laundering Ordinance, 2007", 962), ("sch1:14", "ACT-XXVII-1997", 571), ("sch1:15", "ACT-IV-1884", 77), ("sch1:16", "ACT-XXXV-1952", 636), ("sch1:17", "ACT-XXI-1991", 500), ("sch1:18", "ACT-XI-1878", 280), ("sch1:19", "ORD-XX-1981", 861), ("sch1:20", "ORD-XVII-1965", 842)]
def instr_496_defRefs : List (String × String × Nat) :=
  []
def instr_496 : Instr :=
  { code := "ACT-V-2010",
    title := "National Command Authority (NCA) Act, 2010",
    year := 2010,
    sections := instr_496_sections,
    defs := instr_496_defs,
    internalRefs := instr_496_internalRefs,
    externalRefs := instr_496_externalRefs,
    defRefs := instr_496_defRefs }
theorem instr_496_missing_sec : internalMissingSectionFaults instr_496 = [] := by decide +kernel
theorem instr_496_omitted_sec : internalOmittedSectionFaults instr_496 = [] := by decide +kernel
theorem instr_496_missing_sub : internalMissingSubFaults instr_496 = [] := by decide +kernel
theorem instr_496_omitted_sub : internalOmittedSubFaults instr_496 = [] := by decide +kernel
theorem instr_496_external : externalFaults statuteIndex statuteIndexTree instr_496 = [("body:9", "Pakistan Navy Ordinance 1963"), ("body:12", "Pakistan Navy Ordinance 1963"), ("body:14", "Industrial Relations Act, 2008"), ("sch1:13", "Anti-Money Laundering Ordinance, 2007")] := by decide +kernel
theorem instr_496_defrefs : defRefFaults instr_496 = [] := by decide +kernel
theorem instr_496_dup_secs : duplicateSectionKeys instr_496 = [] := by decide +kernel
theorem instr_496_dup_subs : duplicateSubPaths instr_496 = [] := by decide +kernel
theorem instr_496_body_gaps : bodySectionGaps instr_496 = [] := by decide +kernel

-- ORD-XXIX-2002: National Commission For Human Development Ordinance, 2002
def instr_497_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Director-General", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:President", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Regulations", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:staff", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"a/v", .inForce⟩, ⟨"a/vi", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/c/iv", .inForce⟩, ⟨"1/c/v", .inForce⟩, ⟨"1/c/vi", .inForce⟩, ⟨"1/c/vii", .inForce⟩, ⟨"1/c/viii", .inForce⟩, ⟨"1/c/ix", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/a/iv", .inForce⟩, ⟨"2/a/v", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩]
def instr_497_defs : List String :=
  ["Chairman", "Commission", "Director-General", "Fund", "Member", "Prescribed", "President", "Regulations", "Rules", "staff"]
def instr_497_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 7, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:13", "12", "1", 11, 0, "body"⟩, ⟨"body:13", "13", "2", 12, 1, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:15", "14", "", 13, 5, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩]
def instr_497_externalRefs : List (String × String × Nat) :=
  []
def instr_497_defRefs : List (String × String × Nat) :=
  []
def instr_497 : Instr :=
  { code := "ORD-XXIX-2002",
    title := "National Commission For Human Development Ordinance, 2002",
    year := 2002,
    sections := instr_497_sections,
    defs := instr_497_defs,
    internalRefs := instr_497_internalRefs,
    externalRefs := instr_497_externalRefs,
    defRefs := instr_497_defRefs }
theorem instr_497_missing_sec : internalMissingSectionFaults instr_497 = [] := by decide +kernel
theorem instr_497_omitted_sec : internalOmittedSectionFaults instr_497 = [] := by decide +kernel
theorem instr_497_missing_sub : internalMissingSubFaults instr_497 = [] := by decide +kernel
theorem instr_497_omitted_sub : internalOmittedSubFaults instr_497 = [] := by decide +kernel
theorem instr_497_external : externalFaults statuteIndex statuteIndexTree instr_497 = [] := by decide +kernel
theorem instr_497_defrefs : defRefFaults instr_497 = [] := by decide +kernel
theorem instr_497_dup_secs : duplicateSectionKeys instr_497 = [] := by decide +kernel
theorem instr_497_dup_subs : duplicateSubPaths instr_497 = [] := by decide +kernel
theorem instr_497_body_gaps : bodySectionGaps instr_497 = [] := by decide +kernel

-- ACT-XVI-2012: National Commission for Human Rights Act, 2012
def instr_498_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:armed forces", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"ca", .inForce⟩, ⟨"def:Division concerned", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:human rights", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:public servant", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_498_defs : List String :=
  ["armed forces", "Chairperson", "Commission", "Division concerned", "human rights", "member", "prescribed", "public servant"]
def instr_498_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 9, "body"⟩, ⟨"body:2", "3", "", 2, 13, "body"⟩, ⟨"body:5", "4", "", 3, 9, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:14", "14", "1/b", 13, 2, "body"⟩, ⟨"body:14", "14", "3", 13, 4, "body"⟩, ⟨"body:15", "14", "1", 13, 0, "body"⟩, ⟨"body:16", "16", "2", 15, 1, "body"⟩, ⟨"body:17", "13", "", 12, 11, "body"⟩, ⟨"body:17", "16", "", 15, 3, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "4", 16, 6, "body"⟩, ⟨"body:29", "3", "", 2, 13, "body"⟩, ⟨"body:33", "8", "", 7, 1, "body"⟩, ⟨"body:33", "29", "", 28, 4, "body"⟩, ⟨"body:33", "26", "", 25, 4, "body"⟩]
def instr_498_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 399), ("body:6", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:9", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:13", "ACT-V-1908", 165), ("body:13", "ACT-XLV-1860", 399), ("body:13", "ACT-XLV-1860", 399), ("body:13", "ACT-XLV-1860", 399), ("body:13", "ACT-XLV-1860", 399), ("body:13", "ACT-XLV-1860", 399), ("body:13", "ACT-XLV-1860", 399), ("body:13", "ACT-XLV-1860", 399), ("body:13", "ACT-V-1898", 164), ("body:13", "ACT-V-1898", 164), ("body:13", "ACT-XLV-1860", 399), ("body:13", "ACT-XLV-1860", 399), ("body:13", "ACT-XLV-1860", 399), ("body:13", "ACT-V-1898", 164), ("body:31", "ACT-XLV-1860", 399)]
def instr_498_defRefs : List (String × String × Nat) :=
  []
def instr_498 : Instr :=
  { code := "ACT-XVI-2012",
    title := "National Commission for Human Rights Act, 2012",
    year := 2012,
    sections := instr_498_sections,
    defs := instr_498_defs,
    internalRefs := instr_498_internalRefs,
    externalRefs := instr_498_externalRefs,
    defRefs := instr_498_defRefs }
theorem instr_498_missing_sec : internalMissingSectionFaults instr_498 = [] := by decide +kernel
theorem instr_498_omitted_sec : internalOmittedSectionFaults instr_498 = [] := by decide +kernel
theorem instr_498_missing_sub : internalMissingSubFaults instr_498 = [] := by decide +kernel
theorem instr_498_omitted_sub : internalOmittedSubFaults instr_498 = [] := by decide +kernel
theorem instr_498_external : externalFaults statuteIndex statuteIndexTree instr_498 = [("body:6", "the Constitution of the Islamic Republic of Pakistan"), ("body:9", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_498_defrefs : defRefFaults instr_498 = [] := by decide +kernel
theorem instr_498_dup_secs : duplicateSectionKeys instr_498 = [] := by decide +kernel
theorem instr_498_dup_subs : duplicateSubPaths instr_498 = [] := by decide +kernel
theorem instr_498_body_gaps : bodySectionGaps instr_498 = [] := by decide +kernel

-- ACT-XL-2025: National Commission for Minorities Rights Act, 2025
def instr_499_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Government concerned", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:human rights", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:minorities", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Minorities rights", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Regulations", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Secretary", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"i/ii", .inForce⟩, ⟨"i/i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"1/v", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩]
def instr_499_defs : List String :=
  ["Commission", "Chairperson", "Member", "Fund", "Government concerned", "human rights", "minorities", "Minorities rights", "Prescribed", "Regulations", "Rules", "Secretary"]
def instr_499_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "2/a", 2, 2, "body"⟩, ⟨"body:3", "3", "2/b", 2, 3, "body"⟩, ⟨"body:3", "3", "2/a", 2, 2, "body"⟩, ⟨"body:3", "3", "2/b", 2, 3, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:19", "19", "2", 18, 1, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:25", "25", "1", 24, 0, "body"⟩, ⟨"body:28", "28", "2", 27, 1, "body"⟩]
def instr_499_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2", "the Constitution", 962), ("body:10", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:21", "ACT-V-1908", 165), ("body:25", "ACT-V-2019-2", 186), ("body:27", "the Constitution", 962), ("body:29", "ACT-XLV-1860", 399)]
def instr_499_defRefs : List (String × String × Nat) :=
  []
def instr_499 : Instr :=
  { code := "ACT-XL-2025",
    title := "National Commission for Minorities Rights Act, 2025",
    year := 2025,
    sections := instr_499_sections,
    defs := instr_499_defs,
    internalRefs := instr_499_internalRefs,
    externalRefs := instr_499_externalRefs,
    defRefs := instr_499_defRefs }
theorem instr_499_missing_sec : internalMissingSectionFaults instr_499 = [] := by decide +kernel
theorem instr_499_omitted_sec : internalOmittedSectionFaults instr_499 = [] := by decide +kernel
theorem instr_499_missing_sub : internalMissingSubFaults instr_499 = [] := by decide +kernel
theorem instr_499_omitted_sub : internalOmittedSubFaults instr_499 = [] := by decide +kernel
theorem instr_499_external : externalFaults statuteIndex statuteIndexTree instr_499 = [("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:2", "the Constitution"), ("body:10", "the Constitution of the Islamic Republic of Pakistan"), ("body:27", "the Constitution")] := by decide +kernel
theorem instr_499_defrefs : defRefFaults instr_499 = [] := by decide +kernel
theorem instr_499_dup_secs : duplicateSectionKeys instr_499 = [] := by decide +kernel
theorem instr_499_dup_subs : duplicateSubPaths instr_499 = [] := by decide +kernel
theorem instr_499_body_gaps : bodySectionGaps instr_499 = [] := by decide +kernel

-- ACT-XXXII-2017: National Commission on the Rights of Child Act, 2017
def instr_500_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:child", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:child rights", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Secretary", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_500_defs : List String :=
  ["Chairperson", "child", "child rights", "Commission", "member", "prescribed", "rules", "Secretary"]
def instr_500_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 14, "body"⟩, ⟨"body:2", "14", "", 13, 3, "body"⟩, ⟨"body:8", "7", "", 6, 5, "body"⟩, ⟨"body:8", "8", "2", 7, 7, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "1/a", 7, 1, "body"⟩, ⟨"body:8", "8", "1/b", 7, 2, "body"⟩, ⟨"body:9", "8", "", 7, 7, "body"⟩, ⟨"body:9", "5", "", 4, 2, "body"⟩, ⟨"body:10", "5", "", 4, 2, "body"⟩, ⟨"body:15", "15", "c", 14, 1, "body"⟩]
def instr_500_externalRefs : List (String × String × Nat) :=
  [("body:15", "ACT-V-1908", 165)]
def instr_500_defRefs : List (String × String × Nat) :=
  []
def instr_500 : Instr :=
  { code := "ACT-XXXII-2017",
    title := "National Commission on the Rights of Child Act, 2017",
    year := 2017,
    sections := instr_500_sections,
    defs := instr_500_defs,
    internalRefs := instr_500_internalRefs,
    externalRefs := instr_500_externalRefs,
    defRefs := instr_500_defRefs }
theorem instr_500_missing_sec : internalMissingSectionFaults instr_500 = [] := by decide +kernel
theorem instr_500_omitted_sec : internalOmittedSectionFaults instr_500 = [] := by decide +kernel
theorem instr_500_missing_sub : internalMissingSubFaults instr_500 = [("body:8", "8", "2")] := by decide +kernel
theorem instr_500_omitted_sub : internalOmittedSubFaults instr_500 = [] := by decide +kernel
theorem instr_500_external : externalFaults statuteIndex statuteIndexTree instr_500 = [] := by decide +kernel
theorem instr_500_defrefs : defRefFaults instr_500 = [] := by decide +kernel
theorem instr_500_dup_secs : duplicateSectionKeys instr_500 = [] := by decide +kernel
theorem instr_500_dup_subs : duplicateSubPaths instr_500 = [("body:8", "1/a"), ("body:8", "1/b"), ("body:8", "1/c")] := by decide +kernel
theorem instr_500_body_gaps : bodySectionGaps instr_500 = [] := by decide +kernel

-- ACT-VIII-2012: National Commission on the Status of Women Act, 2012
def instr_501_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:girl", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Secretary", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:women", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_501_defs : List String :=
  ["Chairperson", "Commission", "girl", "Member", "prescribed", "Secretary", "women"]
def instr_501_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 8, "body"⟩, ⟨"body:2", "7", "", 6, 5, "body"⟩, ⟨"body:2", "3", "", 2, 10, "body"⟩, ⟨"body:2", "9", "", 8, 4, "body"⟩, ⟨"body:3", "3", "2/b", 2, 3, "body"⟩, ⟨"body:5", "3", "", 2, 10, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩]
def instr_501_externalRefs : List (String × String × Nat) :=
  [("body:11", "the Constitution", 962), ("body:11", "ACT-V-1908", 165), ("body:19", "ACT-XLV-1860", 399), ("body:23", "National Commission on the Status of Women Ordinance, 2000", 962), ("body:23", "ACT-X-1897", 260)]
def instr_501_defRefs : List (String × String × Nat) :=
  []
def instr_501 : Instr :=
  { code := "ACT-VIII-2012",
    title := "National Commission on the Status of Women Act, 2012",
    year := 2012,
    sections := instr_501_sections,
    defs := instr_501_defs,
    internalRefs := instr_501_internalRefs,
    externalRefs := instr_501_externalRefs,
    defRefs := instr_501_defRefs }
theorem instr_501_missing_sec : internalMissingSectionFaults instr_501 = [] := by decide +kernel
theorem instr_501_omitted_sec : internalOmittedSectionFaults instr_501 = [] := by decide +kernel
theorem instr_501_missing_sub : internalMissingSubFaults instr_501 = [] := by decide +kernel
theorem instr_501_omitted_sub : internalOmittedSubFaults instr_501 = [] := by decide +kernel
theorem instr_501_external : externalFaults statuteIndex statuteIndexTree instr_501 = [("body:11", "the Constitution"), ("body:23", "National Commission on the Status of Women Ordinance, 2000")] := by decide +kernel
theorem instr_501_defrefs : defRefFaults instr_501 = [] := by decide +kernel
theorem instr_501_dup_secs : duplicateSectionKeys instr_501 = [] := by decide +kernel
theorem instr_501_dup_subs : duplicateSubPaths instr_501 = [] := by decide +kernel
theorem instr_501_body_gaps : bodySectionGaps instr_501 = [] := by decide +kernel

-- ACT-XIX-2013: National Counter Terrorism Authority (NaCTA) Act, 2013
def instr_502_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:National Coordinator", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Deputy National Coordinator", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩]
def instr_502_defs : List String :=
  ["Authority", "Board", "Chairman", "National Coordinator", "Deputy National Coordinator", "rules", "regulations", "prescribed"]
def instr_502_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:2", "5", "", 4, 17, "body"⟩, ⟨"body:2", "8", "", 7, 13, "body"⟩, ⟨"body:10", "9", "1", 8, 0, "body"⟩]
def instr_502_externalRefs : List (String × String × Nat) :=
  [("body:24", "ACT-XLV-1860", 399)]
def instr_502_defRefs : List (String × String × Nat) :=
  []
def instr_502 : Instr :=
  { code := "ACT-XIX-2013",
    title := "National Counter Terrorism Authority (NaCTA) Act, 2013",
    year := 2013,
    sections := instr_502_sections,
    defs := instr_502_defs,
    internalRefs := instr_502_internalRefs,
    externalRefs := instr_502_externalRefs,
    defRefs := instr_502_defRefs }
theorem instr_502_missing_sec : internalMissingSectionFaults instr_502 = [] := by decide +kernel
theorem instr_502_omitted_sec : internalOmittedSectionFaults instr_502 = [] := by decide +kernel
theorem instr_502_missing_sub : internalMissingSubFaults instr_502 = [] := by decide +kernel
theorem instr_502_omitted_sub : internalOmittedSubFaults instr_502 = [] := by decide +kernel
theorem instr_502_external : externalFaults statuteIndex statuteIndexTree instr_502 = [] := by decide +kernel
theorem instr_502_defrefs : defRefFaults instr_502 = [] := by decide +kernel
theorem instr_502_dup_secs : duplicateSectionKeys instr_502 = [] := by decide +kernel
theorem instr_502_dup_subs : duplicateSubPaths instr_502 = [] := by decide +kernel
theorem instr_502_body_gaps : bodySectionGaps instr_502 = [20] := by decide +kernel

-- ORD-VIII-2000: National Database and Registration Authority Ordinance (NADRA), 2000
def instr_503_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"l", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Alien Registration Card", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Card", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:citizen", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:emigrant", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:foreigner", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:National Data Form", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:National Database Organization", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:National Identity Card", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Overseas Identity Card", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Pakistan Origin Card", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Registration Officer", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Registration Organization", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:things", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/prov", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/prov", .inForce⟩, ⟨"12", .inForce⟩, ⟨"12/a", .inForce⟩, ⟨"12/b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/j", .inForce⟩, ⟨"4/k", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "26A", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "30A", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩]
def instr_503_sections_1 : List Section :=
  [⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"9/prov", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩]⟩,
   ⟨"body", "41A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_503_sections : List Section :=
  instr_503_sections_0 ++ (instr_503_sections_1)
def instr_503_defs : List String :=
  ["Alien Registration Card", "Authority", "Card", "Chairman", "citizen", "emigrant", "foreigner", "member", "National Data Form", "National Database Organization", "National Identity Card", "Overseas Identity Card", "Pakistan Origin Card", "prescribed", "Registration Officer", "Registration Organization", "regulations", "rules", "things"]
def instr_503_internalRefs : List InternalRef :=
  [⟨"body:2", "13", "", 12, 1, "body"⟩, ⟨"body:2", "3", "", 2, 18, "body"⟩, ⟨"body:2", "14", "1", 13, 0, "body"⟩, ⟨"body:2", "12", "", 11, 0, "body"⟩, ⟨"body:2", "11", "", 10, 0, "body"⟩, ⟨"body:2", "35", "", 36, 0, "body"⟩, ⟨"body:2", "37", "", 38, 1, "body"⟩, ⟨"body:3", "3", "4", 2, 4, "body"⟩, ⟨"body:5", "6", "3", 5, 5, "body"⟩, ⟨"body:7", "5", "", 4, 19, "body"⟩, ⟨"body:7", "6", "3", 5, 5, "body"⟩, ⟨"body:9", "17", "", 16, 4, "body"⟩, ⟨"body:9", "18", "", 17, 9, "body"⟩, ⟨"body:9", "30", "", 30, 16, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "3", 8, 4, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "5", 8, 7, "body"⟩, ⟨"body:10", "9", "", 8, 9, "body"⟩, ⟨"body:10", "9", "1", 8, 0, "body"⟩, ⟨"body:14", "10", "", 9, 3, "body"⟩, ⟨"body:14", "11", "", 10, 0, "body"⟩, ⟨"body:14", "12", "", 11, 0, "body"⟩, ⟨"body:14", "13", "", 12, 1, "body"⟩, ⟨"body:14", "5", "", 4, 19, "body"⟩, ⟨"body:14", "6", "3", 5, 5, "body"⟩, ⟨"body:17", "17", "3", 16, 2, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:22", "7", "3", 6, 14, "body"⟩, ⟨"body:24", "35", "", 36, 0, "body"⟩, ⟨"body:29", "29", "1", 29, 0, "body"⟩, ⟨"body:30", "17", "", 16, 4, "body"⟩, ⟨"body:30", "18", "", 17, 9, "body"⟩, ⟨"body:30", "5", "4/d", 4, 10, "body"⟩, ⟨"body:30", "22", "", 21, 4, "body"⟩, ⟨"body:34", "34", "1", 35, 0, "body"⟩, ⟨"body:38", "38", "1/b", 39, 2, "body"⟩, ⟨"body:41", "41", "1", 42, 0, "body"⟩, ⟨"body:41", "41", "9", 42, 8, "body"⟩, ⟨"body:41", "41", "1", 42, 0, "body"⟩, ⟨"body:41", "41", "9", 42, 8, "body"⟩, ⟨"body:41", "41", "1", 42, 0, "body"⟩, ⟨"body:41", "41", "5", 42, 4, "body"⟩, ⟨"body:41", "41", "6", 42, 5, "body"⟩, ⟨"body:41", "41", "7", 42, 6, "body"⟩, ⟨"body:41", "41", "9/b", 42, 10, "body"⟩, ⟨"body:41", "41", "9/a", 42, 9, "body"⟩, ⟨"body:41", "41", "1", 42, 0, "body"⟩, ⟨"body:41", "41", "9", 42, 8, "body"⟩, ⟨"body:41A", "41A", "1", 43, 0, "body"⟩, ⟨"body:41A", "41A", "2", 43, 1, "body"⟩, ⟨"body:41A", "41A", "2", 43, 1, "body"⟩, ⟨"body:45", "40", "", 41, 0, "body"⟩]
def instr_503_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-II-1951", 33), ("body:2", "ORD-XVIII-1979", 846), ("body:2", "Census Ordinance, 1959", 962), ("body:2", "National Registration Act, 1973", 962), ("body:9", "National Registration Act, 1973", 962), ("body:9", "National Registration Act, 1973", 962), ("body:10", "National Registration Act, 1973", 962), ("body:10", "National Registration Act, 1973", 962), ("body:13", "ACT-XXXI-1946", 598), ("body:25", "ACT-IX-1914", 108), ("body:27", "ORD-X-1961", 775), ("body:32", "ACT-V-1898", 164), ("body:32", "ACT-V-1898", 164), ("body:36", "ACT-XLV-1860", 399), ("body:37", "National Registration Act, 1973", 962), ("body:41", "National Registration Act, 1973", 962), ("body:41", "ACT-LXXI-1973", 151), ("body:41", "National Registration Act, 1973", 962), ("body:41A", "ACT-XXXI-1946", 598), ("body:41A", "ACT-LXXI-1973", 151), ("body:41A", "Foreigners (Amendment) Act, 2016", 962), ("body:41A", "Foreigners (Amendment) Act, 2016", 962), ("body:41A", "Foreigners (Amendment) Act, 2016", 962), ("body:42", "ORD-XLIX-2001", 824), ("body:44", "National Registration Act, 1973", 962), ("body:48", "National Registration Act, 1973", 962), ("body:48", "National Registration Act, 1973", 962)]
def instr_503_defRefs : List (String × String × Nat) :=
  []
def instr_503 : Instr :=
  { code := "ORD-VIII-2000",
    title := "National Database and Registration Authority Ordinance (NADRA), 2000",
    year := 2000,
    sections := instr_503_sections,
    defs := instr_503_defs,
    internalRefs := instr_503_internalRefs,
    externalRefs := instr_503_externalRefs,
    defRefs := instr_503_defRefs }
theorem instr_503_missing_sec : internalMissingSectionFaults instr_503 = [] := by decide +kernel
theorem instr_503_omitted_sec : internalOmittedSectionFaults instr_503 = [] := by decide +kernel
theorem instr_503_missing_sub : internalMissingSubFaults instr_503 = [("body:2", "14", "1")] := by decide +kernel
theorem instr_503_omitted_sub : internalOmittedSubFaults instr_503 = [] := by decide +kernel
theorem instr_503_external : externalFaults statuteIndex statuteIndexTree instr_503 = [("body:2", "Census Ordinance, 1959"), ("body:2", "National Registration Act, 1973"), ("body:9", "National Registration Act, 1973"), ("body:9", "National Registration Act, 1973"), ("body:10", "National Registration Act, 1973"), ("body:10", "National Registration Act, 1973"), ("body:37", "National Registration Act, 1973"), ("body:41", "National Registration Act, 1973"), ("body:41", "National Registration Act, 1973"), ("body:41A", "Foreigners (Amendment) Act, 2016"), ("body:41A", "Foreigners (Amendment) Act, 2016"), ("body:41A", "Foreigners (Amendment) Act, 2016"), ("body:44", "National Registration Act, 1973"), ("body:48", "National Registration Act, 1973"), ("body:48", "National Registration Act, 1973")] := by decide +kernel
theorem instr_503_defrefs : defRefFaults instr_503 = [] := by decide +kernel
theorem instr_503_dup_secs : duplicateSectionKeys instr_503 = [] := by decide +kernel
def instr_503_dup_subs_expected_0 : List (String × String) := [("body:28", "a"), ("body:28", "b")]
theorem instr_503_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_503_sections_0, [], [], [], []⟩ = instr_503_dup_subs_expected_0 := by decide +kernel
def instr_503_dup_subs_expected_1 : List (String × String) := []
theorem instr_503_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_503_sections_1, [], [], [], []⟩ = instr_503_dup_subs_expected_1 := by decide +kernel
theorem instr_503_dup_subs : duplicateSubPaths instr_503 = instr_503_dup_subs_expected_0 ++ (instr_503_dup_subs_expected_1) := ((splitDupSub instr_503_sections_0 (instr_503_sections_1)).trans (appEq instr_503_dup_subs_0 instr_503_dup_subs_1))
theorem instr_503_body_gaps : bodySectionGaps instr_503 = [] := by decide +kernel

-- ACT-XIII-2011: National Defense University Act (NDU) , 2011
def instr_504_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Affiliated College or Institute", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Commandant", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:College", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Constituent College or Institute", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Director-General", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:National DEFENCE College", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:President", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Representation Committees", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Senate", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Teachers", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:University Teacher", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"xxi", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/n/i", .inForce⟩, ⟨"2/n/ii", .inForce⟩, ⟨"2/n/iii", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩]
def instr_504_sections_1 : List Section :=
  [⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_504_sections : List Section :=
  instr_504_sections_0 ++ (instr_504_sections_1)
def instr_504_defs : List String :=
  ["Academic Council", "Affiliated College or Institute", "Authority", "Chancellor", "Commandant", "College", "Commission", "Constituent College or Institute", "Dean", "Director-General", "Department", "Faculty", "Government", "National DEFENCE College", "prescribed", "President", "Representation Committees", "Review Panel", "Rules", "Senate", "Syndicate", "Teachers", "University", "University Teacher"]
def instr_504_internalRefs : List InternalRef :=
  [⟨"body:2", "15", "", 14, 12, "body"⟩, ⟨"body:2", "10", "", 9, 17, "body"⟩, ⟨"body:2", "23", "", 22, 15, "body"⟩, ⟨"body:2", "8", "", 7, 8, "body"⟩, ⟨"body:3", "15", "", 14, 12, "body"⟩, ⟨"body:8", "23", "1", 22, 0, "body"⟩, ⟨"body:8", "17", "", 16, 22, "body"⟩, ⟨"body:16", "23", "", 22, 15, "body"⟩, ⟨"body:16", "16", "1/f", 15, 7, "body"⟩, ⟨"body:16", "16", "1/g", 15, 8, "body"⟩, ⟨"body:16", "16", "1/h", 15, 9, "body"⟩, ⟨"body:16", "16", "1/i", 15, 10, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:16", "16", "1/f", 15, 7, "body"⟩, ⟨"body:16", "16", "1/g", 15, 8, "body"⟩, ⟨"body:16", "16", "1/h", 15, 9, "body"⟩, ⟨"body:16", "16", "1/f", 15, 7, "body"⟩, ⟨"body:16", "16", "1/g", 15, 8, "body"⟩, ⟨"body:17", "25", "", 24, 18, "body"⟩, ⟨"body:17", "26", "", 25, 13, "body"⟩, ⟨"body:19", "23", "", 22, 15, "body"⟩, ⟨"body:19", "19", "1/d", 18, 4, "body"⟩, ⟨"body:21", "23", "", 22, 15, "body"⟩, ⟨"body:23", "16", "", 15, 22, "body"⟩, ⟨"body:23", "19", "", 18, 12, "body"⟩, ⟨"body:23", "21", "", 20, 16, "body"⟩, ⟨"body:25", "25", "1/a", 24, 1, "body"⟩, ⟨"body:25", "25", "1/l", 24, 12, "body"⟩, ⟨"body:26", "6", "1", 5, 0, "body"⟩, ⟨"body:26", "26", "1/g", 25, 7, "body"⟩, ⟨"body:26", "26", "1/i", 25, 9, "body"⟩, ⟨"body:39", "25", "", 24, 18, "body"⟩, ⟨"body:39", "26", "", 25, 13, "body"⟩, ⟨"body:41", "16", "4", 15, 14, "body"⟩]
def instr_504_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:20", "ACT-II-1882", 23), ("body:33", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:34", "ACT-XIX-1925", 359)]
def instr_504_defRefs : List (String × String × Nat) :=
  []
def instr_504 : Instr :=
  { code := "ACT-XIII-2011",
    title := "National Defense University Act (NDU) , 2011",
    year := 2011,
    sections := instr_504_sections,
    defs := instr_504_defs,
    internalRefs := instr_504_internalRefs,
    externalRefs := instr_504_externalRefs,
    defRefs := instr_504_defRefs }
theorem instr_504_missing_sec : internalMissingSectionFaults instr_504 = [] := by decide +kernel
theorem instr_504_omitted_sec : internalOmittedSectionFaults instr_504 = [] := by decide +kernel
theorem instr_504_missing_sub : internalMissingSubFaults instr_504 = [] := by decide +kernel
theorem instr_504_omitted_sub : internalOmittedSubFaults instr_504 = [] := by decide +kernel
theorem instr_504_external : externalFaults statuteIndex statuteIndexTree instr_504 = [("body:33", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_504_defrefs : defRefFaults instr_504 = [] := by decide +kernel
theorem instr_504_dup_secs : duplicateSectionKeys instr_504 = [] := by decide +kernel
def instr_504_dup_subs_expected_0 : List (String × String) := [("body:4", "xxi")]
theorem instr_504_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_504_sections_0, [], [], [], []⟩ = instr_504_dup_subs_expected_0 := by decide +kernel
def instr_504_dup_subs_expected_1 : List (String × String) := []
theorem instr_504_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_504_sections_1, [], [], [], []⟩ = instr_504_dup_subs_expected_1 := by decide +kernel
theorem instr_504_dup_subs : duplicateSubPaths instr_504 = instr_504_dup_subs_expected_0 ++ (instr_504_dup_subs_expected_1) := ((splitDupSub instr_504_sections_0 (instr_504_sections_1)).trans (appEq instr_504_dup_subs_0 instr_504_dup_subs_1))
theorem instr_504_body_gaps : bodySectionGaps instr_504 = [] := by decide +kernel

-- ORD-XXXIX-1980: National Development Volunteer Programme (Repeal) Ordinance, 1980
def instr_505_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩]
def instr_505_defs : List String :=
  []
def instr_505_internalRefs : List InternalRef :=
  []
def instr_505_externalRefs : List (String × String × Nat) :=
  [("body:2", "National Development Volunteer Programme Act, 1973", 962)]
def instr_505_defRefs : List (String × String × Nat) :=
  []
def instr_505 : Instr :=
  { code := "ORD-XXXIX-1980",
    title := "National Development Volunteer Programme (Repeal) Ordinance, 1980",
    year := 1980,
    sections := instr_505_sections,
    defs := instr_505_defs,
    internalRefs := instr_505_internalRefs,
    externalRefs := instr_505_externalRefs,
    defRefs := instr_505_defRefs }
theorem instr_505_missing_sec : internalMissingSectionFaults instr_505 = [] := by decide +kernel
theorem instr_505_omitted_sec : internalOmittedSectionFaults instr_505 = [] := by decide +kernel
theorem instr_505_missing_sub : internalMissingSubFaults instr_505 = [] := by decide +kernel
theorem instr_505_omitted_sub : internalOmittedSubFaults instr_505 = [] := by decide +kernel
theorem instr_505_external : externalFaults statuteIndex statuteIndexTree instr_505 = [("body:2", "National Development Volunteer Programme Act, 1973")] := by decide +kernel
theorem instr_505_defrefs : defRefFaults instr_505 = [] := by decide +kernel
theorem instr_505_dup_secs : duplicateSectionKeys instr_505 = [] := by decide +kernel
theorem instr_505_dup_subs : duplicateSubPaths instr_505 = [] := by decide +kernel
theorem instr_505_body_gaps : bodySectionGaps instr_505 = [] := by decide +kernel

-- ACT-XXIV-2010: National Disaster Management (NDM) Act, 2010
def instr_506_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:affected area", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:disaster", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:disaster management", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"c/iv", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:District Authority", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:District Plan", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Federal Government", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:National Authority", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:National Plan", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:National Commission", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Provincial Authority", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Provincial Commission", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Provincial Plan", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩]
def instr_506_sections_1 : List Section :=
  [⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, []⟩]
def instr_506_sections : List Section :=
  instr_506_sections_0 ++ (instr_506_sections_1)
def instr_506_defs : List String :=
  ["affected area", "disaster", "disaster management", "District Authority", "District Plan", "Federal Government", "National Authority", "National Plan", "National Commission", "prescribed", "Provincial Authority", "Provincial Commission", "Provincial Plan"]
def instr_506_internalRefs : List InternalRef :=
  [⟨"body:2", "18", "", 17, 7, "body"⟩, ⟨"body:2", "21", "", 20, 3, "body"⟩, ⟨"body:2", "8", "", 7, 3, "body"⟩, ⟨"body:2", "10", "", 9, 10, "body"⟩, ⟨"body:2", "3", "", 2, 20, "body"⟩, ⟨"body:2", "15", "", 14, 3, "body"⟩, ⟨"body:2", "13", "", 12, 6, "body"⟩, ⟨"body:2", "17", "", 16, 10, "body"⟩, ⟨"body:3", "8", "3", 7, 2, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:8", "3", "1", 2, 0, "body"⟩, ⟨"body:10", "10", "3/a", 9, 4, "body"⟩, ⟨"body:10", "10", "3/b", 9, 5, "body"⟩, ⟨"body:10", "10", "3/c", 9, 6, "body"⟩, ⟨"body:13", "3", "1", 2, 0, "body"⟩, ⟨"body:13", "13", "2/c", 12, 4, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:15", "3", "1", 2, 0, "body"⟩, ⟨"body:17", "17", "3/b", 16, 4, "body"⟩, ⟨"body:17", "17", "3/c", 16, 5, "body"⟩, ⟨"body:17", "17", "3/d", 16, 6, "body"⟩, ⟨"body:18", "13", "1", 12, 0, "body"⟩]
def instr_506_externalRefs : List (String × String × Nat) :=
  []
def instr_506_defRefs : List (String × String × Nat) :=
  []
def instr_506 : Instr :=
  { code := "ACT-XXIV-2010",
    title := "National Disaster Management (NDM) Act, 2010",
    year := 2010,
    sections := instr_506_sections,
    defs := instr_506_defs,
    internalRefs := instr_506_internalRefs,
    externalRefs := instr_506_externalRefs,
    defRefs := instr_506_defRefs }
theorem instr_506_missing_sec : internalMissingSectionFaults instr_506 = [] := by decide +kernel
theorem instr_506_omitted_sec : internalOmittedSectionFaults instr_506 = [] := by decide +kernel
theorem instr_506_missing_sub : internalMissingSubFaults instr_506 = [] := by decide +kernel
theorem instr_506_omitted_sub : internalOmittedSubFaults instr_506 = [] := by decide +kernel
theorem instr_506_external : externalFaults statuteIndex statuteIndexTree instr_506 = [] := by decide +kernel
theorem instr_506_defrefs : defRefFaults instr_506 = [] := by decide +kernel
theorem instr_506_dup_secs : duplicateSectionKeys instr_506 = [] := by decide +kernel
def instr_506_dup_subs_expected_0 : List (String × String) := []
theorem instr_506_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_506_sections_0, [], [], [], []⟩ = instr_506_dup_subs_expected_0 := by decide +kernel
def instr_506_dup_subs_expected_1 : List (String × String) := []
theorem instr_506_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_506_sections_1, [], [], [], []⟩ = instr_506_dup_subs_expected_1 := by decide +kernel
theorem instr_506_dup_subs : duplicateSubPaths instr_506 = instr_506_dup_subs_expected_0 ++ (instr_506_dup_subs_expected_1) := ((splitDupSub instr_506_sections_0 (instr_506_sections_1)).trans (appEq instr_506_dup_subs_0 instr_506_dup_subs_1))
theorem instr_506_body_gaps : bodySectionGaps instr_506 = [] := by decide +kernel

-- ORD-XX-2002: National Education Foundation Ordinance, 2002
def instr_507_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:beneficiaries", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:dependent", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:disadvantaged group", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:educationist", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Federal Administered Areas", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Foundation", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Grant", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Loan", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Non-Governmental Organization", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:regional office", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:teacher", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/i/a", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"3/ii", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/i/a", .inForce⟩, ⟨"2/i/b", .inForce⟩, ⟨"2/i/c", .inForce⟩, ⟨"2/i/d", .inForce⟩, ⟨"2/i/e", .inForce⟩, ⟨"2/i/f", .inForce⟩, ⟨"2/i/g", .inForce⟩, ⟨"2/i/h", .inForce⟩, ⟨"2/i/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/ii/a", .inForce⟩, ⟨"2/ii/b", .inForce⟩, ⟨"2/ii/c", .inForce⟩, ⟨"2/ii/d", .inForce⟩, ⟨"2/ii/e", .inForce⟩, ⟨"2/ii/f", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iii/a", .inForce⟩, ⟨"2/iii/b", .inForce⟩, ⟨"2/iii/c", .inForce⟩, ⟨"2/iii/d", .inForce⟩, ⟨"2/iii/e", .inForce⟩, ⟨"2/iii/f", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"15/a", .inForce⟩, ⟨"15/b", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩, ⟨"21", .inForce⟩, ⟨"22", .inForce⟩, ⟨"22/prov", .inForce⟩, ⟨"23", .inForce⟩, ⟨"23/prov", .inForce⟩, ⟨"24", .inForce⟩, ⟨"25", .inForce⟩, ⟨"26", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"3/vi", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/ii", .inForce⟩, ⟨"5/iii", .inForce⟩, ⟨"5/iv", .inForce⟩, ⟨"5/v", .inForce⟩, ⟨"5/vi", .inForce⟩, ⟨"5/vii", .inForce⟩, ⟨"5/viii", .inForce⟩, ⟨"5/ix", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩, ⟨"6/f", .inForce⟩, ⟨"6/g", .inForce⟩, ⟨"6/h", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩]
def instr_507_defs : List String :=
  ["Authority", "beneficiaries", "Board", "Chairperson", "Committee", "dependent", "disadvantaged group", "educationist", "Federal Administered Areas", "Foundation", "Fund", "Grant", "Government", "Loan", "Non-Governmental Organization", "prescribed", "regional office", "teacher"]
def instr_507_internalRefs : List InternalRef :=
  [⟨"body:2", "7", "", 6, 73, "body"⟩, ⟨"body:2", "12", "", 11, 2, "body"⟩, ⟨"body:2", "3", "", 2, 7, "body"⟩, ⟨"body:2", "10", "", 9, 9, "body"⟩]
def instr_507_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XLVI-1961", 830), ("body:2", "ACT-XXI-1860", 494), ("body:2", "ACT-II-1882", 23), ("body:2", "Companies Ordinance, 1984", 962), ("body:10", "ORD-X-1961", 775)]
def instr_507_defRefs : List (String × String × Nat) :=
  []
def instr_507 : Instr :=
  { code := "ORD-XX-2002",
    title := "National Education Foundation Ordinance, 2002",
    year := 2002,
    sections := instr_507_sections,
    defs := instr_507_defs,
    internalRefs := instr_507_internalRefs,
    externalRefs := instr_507_externalRefs,
    defRefs := instr_507_defRefs }
theorem instr_507_missing_sec : internalMissingSectionFaults instr_507 = [] := by decide +kernel
theorem instr_507_omitted_sec : internalOmittedSectionFaults instr_507 = [] := by decide +kernel
theorem instr_507_missing_sub : internalMissingSubFaults instr_507 = [] := by decide +kernel
theorem instr_507_omitted_sub : internalOmittedSubFaults instr_507 = [] := by decide +kernel
theorem instr_507_external : externalFaults statuteIndex statuteIndexTree instr_507 = [("body:2", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_507_defrefs : defRefFaults instr_507 = [] := by decide +kernel
theorem instr_507_dup_secs : duplicateSectionKeys instr_507 = [] := by decide +kernel
theorem instr_507_dup_subs : duplicateSubPaths instr_507 = [("body:7", "1"), ("body:7", "1/i"), ("body:7", "1/ii"), ("body:7", "1/iii"), ("body:7", "1/iv"), ("body:7", "2"), ("body:7", "3"), ("body:7", "4"), ("body:7", "1"), ("body:7", "2"), ("body:7", "3"), ("body:7", "4"), ("body:7", "5"), ("body:7", "6")] := by decide +kernel
theorem instr_507_body_gaps : bodySectionGaps instr_507 = [] := by decide +kernel

-- ACT-XXX-2016: National Energy Efficiency and Conservation Act, 2016
def instr_508_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:accredited laboratory", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:adverse energy and environment effect", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:agriculture and livestock sector", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:buildings sector", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:certified energy auditor", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:designated agency", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:designated consumer", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:efficiency", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:ENERCON", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:energy", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:energy audit", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:energy conservation", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:Energy Conservation Tribunal", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:energy use assessment", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:energy waste", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:industrial sector", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:Managing Director", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:National Accreditation Body", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:National Standards Body", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:pollution", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:power sector", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:project", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"def:sectors of economy", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"def:standards", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"def:transport sector", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩, ⟨"u", .inForce⟩, ⟨"v", .inForce⟩, ⟨"w", .inForce⟩, ⟨"x", .inForce⟩, ⟨"x/i", .inForce⟩, ⟨"x/ii", .inForce⟩, ⟨"x/iii", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩, ⟨"u", .inForce⟩, ⟨"v", .inForce⟩, ⟨"w", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/expl", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_508_sections_1 : List Section :=
  [⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩]
def instr_508_sections : List Section :=
  instr_508_sections_0 ++ (instr_508_sections_1)
def instr_508_defs : List String :=
  ["accredited laboratory", "adverse energy and environment effect", "agriculture and livestock sector", "Authority", "Board", "buildings sector", "certified energy auditor", "designated agency", "designated consumer", "efficiency", "ENERCON", "energy", "energy audit", "energy conservation", "Energy Conservation Tribunal", "energy use assessment", "energy waste", "Government", "industrial sector", "Managing Director", "National Accreditation Body", "National Standards Body", "person", "pollution", "power sector", "prescribed", "project", "regulations", "rules", "sectors of economy", "standards", "transport sector"]
def instr_508_internalRefs : List InternalRef :=
  [⟨"body:2", "6", "", 5, 4, "body"⟩, ⟨"body:2", "3", "", 2, 31, "body"⟩, ⟨"body:2", "19", "", 18, 16, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:10", "10", "b", 9, 1, "body"⟩, ⟨"body:10", "10", "a", 9, 0, "body"⟩, ⟨"body:10", "10", "b", 9, 1, "body"⟩, ⟨"body:10", "10", "a", 9, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 24, "body"⟩, ⟨"body:10", "10", "g", 9, 7, "body"⟩, ⟨"body:10", "10", "r", 9, 18, "body"⟩, ⟨"body:10", "10", "p", 9, 16, "body"⟩, ⟨"body:10", "10", "q", 9, 17, "body"⟩, ⟨"body:10", "10", "r", 9, 18, "body"⟩, ⟨"body:10", "10", "s", 9, 19, "body"⟩, ⟨"body:13", "13", "1/b", 12, 2, "body"⟩, ⟨"body:13", "13", "2", 12, 7, "body"⟩, ⟨"body:14", "13", "", 12, 18, "body"⟩, ⟨"body:14", "13", "", 12, 18, "body"⟩, ⟨"body:14", "13", "", 12, 18, "body"⟩, ⟨"body:14", "15", "", 14, 11, "body"⟩, ⟨"body:15", "10", "", 9, 24, "body"⟩, ⟨"body:15", "10", "b", 9, 1, "body"⟩, ⟨"body:15", "10", "b", 9, 1, "body"⟩, ⟨"body:15", "10", "a", 9, 0, "body"⟩, ⟨"body:15", "10", "b", 9, 1, "body"⟩, ⟨"body:17", "18", "", 17, 2, "body"⟩, ⟨"body:19", "17", "", 16, 4, "body"⟩, ⟨"body:19", "18", "", 17, 2, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:23", "23", "1", 22, 0, "body"⟩]
def instr_508_externalRefs : List (String × String × Nat) :=
  [("body:6", "ACT-XLV-1860", 399), ("body:19", "ACT-V-1908", 165)]
def instr_508_defRefs : List (String × String × Nat) :=
  []
def instr_508 : Instr :=
  { code := "ACT-XXX-2016",
    title := "National Energy Efficiency and Conservation Act, 2016",
    year := 2016,
    sections := instr_508_sections,
    defs := instr_508_defs,
    internalRefs := instr_508_internalRefs,
    externalRefs := instr_508_externalRefs,
    defRefs := instr_508_defRefs }
theorem instr_508_missing_sec : internalMissingSectionFaults instr_508 = [] := by decide +kernel
theorem instr_508_omitted_sec : internalOmittedSectionFaults instr_508 = [] := by decide +kernel
theorem instr_508_missing_sub : internalMissingSubFaults instr_508 = [("body:10", "10", "1")] := by decide +kernel
theorem instr_508_omitted_sub : internalOmittedSubFaults instr_508 = [] := by decide +kernel
theorem instr_508_external : externalFaults statuteIndex statuteIndexTree instr_508 = [] := by decide +kernel
theorem instr_508_defrefs : defRefFaults instr_508 = [] := by decide +kernel
theorem instr_508_dup_secs : duplicateSectionKeys instr_508 = [] := by decide +kernel
def instr_508_dup_subs_expected_0 : List (String × String) := []
theorem instr_508_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_508_sections_0, [], [], [], []⟩ = instr_508_dup_subs_expected_0 := by decide +kernel
def instr_508_dup_subs_expected_1 : List (String × String) := []
theorem instr_508_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_508_sections_1, [], [], [], []⟩ = instr_508_dup_subs_expected_1 := by decide +kernel
theorem instr_508_dup_subs : duplicateSubPaths instr_508 = instr_508_dup_subs_expected_0 ++ (instr_508_dup_subs_expected_1) := ((splitDupSub instr_508_sections_0 (instr_508_sections_1)).trans (appEq instr_508_dup_subs_0 instr_508_dup_subs_1))
theorem instr_508_body_gaps : bodySectionGaps instr_508 = [] := by decide +kernel

-- ACT-VII-2025: National Excellence Institute Act, 2025
def instr_509_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:constituent college", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:CAM Foundation", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Institute Teacher", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Patron", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:Pro Vice-Chancellor", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"v", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Teachers", .inForce⟩, ⟨"y", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"xxxii", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"5/g", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩]⟩]
def instr_509_sections_1 : List Section :=
  [⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/n/i", .inForce⟩, ⟨"2/n/ii", .inForce⟩, ⟨"2/n/iii", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩]
def instr_509_sections : List Section :=
  instr_509_sections_0 ++ (instr_509_sections_1)
def instr_509_defs : List String :=
  ["Academic Council", "Authority", "Board", "Chancellor", "Commission", "constituent college", "Dean", "Department", "Director", "Faculty", "CAM Foundation", "Government", "Institute", "Institute Teacher", "Patron", "prescribed", "Principal", "Pro Vice-Chancellor", "Review Panel", "Search Committee", "Schedule", "Syndicate", "Teachers", "Vice-Chancellor"]
def instr_509_internalRefs : List InternalRef :=
  [⟨"body:2", "17", "", 16, 12, "body"⟩, ⟨"body:3", "17", "", 16, 12, "body"⟩, ⟨"body:10", "24", "", 23, 6, "body"⟩, ⟨"body:18", "18", "1/f", 17, 6, "body"⟩, ⟨"body:18", "18", "1/g", 17, 7, "body"⟩, ⟨"body:18", "18", "1/h", 17, 8, "body"⟩, ⟨"body:18", "18", "1/i", 17, 9, "body"⟩, ⟨"body:19", "27", "", 26, 17, "body"⟩, ⟨"body:19", "28", "", 27, 12, "body"⟩, ⟨"body:24", "24", "2", 23, 1, "body"⟩, ⟨"body:27", "27", "1/a", 26, 1, "body"⟩, ⟨"body:27", "27", "1/l", 26, 12, "body"⟩, ⟨"body:28", "6", "1", 5, 0, "body"⟩, ⟨"body:41", "27", "", 26, 17, "body"⟩, ⟨"body:41", "28", "", 27, 12, "body"⟩]
def instr_509_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:2", "ACT-II-1882", 23), ("body:3", "Commission Act, 2002", 962), ("body:22", "ACT-II-1882", 23)]
def instr_509_defRefs : List (String × String × Nat) :=
  []
def instr_509 : Instr :=
  { code := "ACT-VII-2025",
    title := "National Excellence Institute Act, 2025",
    year := 2025,
    sections := instr_509_sections,
    defs := instr_509_defs,
    internalRefs := instr_509_internalRefs,
    externalRefs := instr_509_externalRefs,
    defRefs := instr_509_defRefs }
theorem instr_509_missing_sec : internalMissingSectionFaults instr_509 = [] := by decide +kernel
theorem instr_509_omitted_sec : internalOmittedSectionFaults instr_509 = [] := by decide +kernel
theorem instr_509_missing_sub : internalMissingSubFaults instr_509 = [] := by decide +kernel
theorem instr_509_omitted_sub : internalOmittedSubFaults instr_509 = [] := by decide +kernel
theorem instr_509_external : externalFaults statuteIndex statuteIndexTree instr_509 = [("body:3", "Commission Act, 2002")] := by decide +kernel
theorem instr_509_defrefs : defRefFaults instr_509 = [] := by decide +kernel
theorem instr_509_dup_secs : duplicateSectionKeys instr_509 = [] := by decide +kernel
def instr_509_dup_subs_expected_0 : List (String × String) := []
theorem instr_509_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_509_sections_0, [], [], [], []⟩ = instr_509_dup_subs_expected_0 := by decide +kernel
def instr_509_dup_subs_expected_1 : List (String × String) := []
theorem instr_509_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_509_sections_1, [], [], [], []⟩ = instr_509_dup_subs_expected_1 := by decide +kernel
theorem instr_509_dup_subs : duplicateSubPaths instr_509 = instr_509_dup_subs_expected_0 ++ (instr_509_dup_subs_expected_1) := ((splitDupSub instr_509_sections_0 (instr_509_sections_1)).trans (appEq instr_509_dup_subs_0 instr_509_dup_subs_1))
theorem instr_509_body_gaps : bodySectionGaps instr_509 = [] := by decide +kernel

-- ACT-XXXVII-2024: National Forensics Agency Act, 2024
def instr_510_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Agency", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:alumni", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:AI", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:deep fake", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:DG", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:employee", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:forensics services", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:forensics material", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:project", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/c/iv", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩]
def instr_510_defs : List String :=
  ["Agency", "alumni", "AI", "Board", "deep fake", "DG", "employee", "forensics services", "forensics material", "Government", "project", "prescribed", "rules", "regulations"]
def instr_510_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 5, "body"⟩, ⟨"body:2", "6", "", 5, 1, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:24", "24", "1/c/i", 23, 5, "body"⟩, ⟨"body:24", "24", "1/c/i", 23, 5, "body"⟩, ⟨"body:24", "24", "1/c/ii", 23, 6, "body"⟩, ⟨"body:24", "24", "1/c/i", 23, 5, "body"⟩, ⟨"body:24", "24", "1/c/ii", 23, 6, "body"⟩]
def instr_510_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-V-1898", 164), ("body:2", "PO-X-1984", 961), ("body:4", "ACT-V-1898", 164), ("body:4", "Qanoon-e-Shahadat Order, 1984", 962), ("body:11", "ACT-XLV-1860", 399), ("body:16", "the Constitution", 962), ("body:16", "the Constitution", 962), ("body:16", "ORD-X-1961", 775), ("body:24", "ACT-X-2012", 273)]
def instr_510_defRefs : List (String × String × Nat) :=
  []
def instr_510 : Instr :=
  { code := "ACT-XXXVII-2024",
    title := "National Forensics Agency Act, 2024",
    year := 2024,
    sections := instr_510_sections,
    defs := instr_510_defs,
    internalRefs := instr_510_internalRefs,
    externalRefs := instr_510_externalRefs,
    defRefs := instr_510_defRefs }
theorem instr_510_missing_sec : internalMissingSectionFaults instr_510 = [] := by decide +kernel
theorem instr_510_omitted_sec : internalOmittedSectionFaults instr_510 = [] := by decide +kernel
theorem instr_510_missing_sub : internalMissingSubFaults instr_510 = [] := by decide +kernel
theorem instr_510_omitted_sub : internalOmittedSubFaults instr_510 = [] := by decide +kernel
theorem instr_510_external : externalFaults statuteIndex statuteIndexTree instr_510 = [("body:4", "Qanoon-e-Shahadat Order, 1984"), ("body:16", "the Constitution"), ("body:16", "the Constitution")] := by decide +kernel
theorem instr_510_defrefs : defRefFaults instr_510 = [] := by decide +kernel
theorem instr_510_dup_secs : duplicateSectionKeys instr_510 = [] := by decide +kernel
theorem instr_510_dup_subs : duplicateSubPaths instr_510 = [] := by decide +kernel
theorem instr_510_body_gaps : bodySectionGaps instr_510 = [] := by decide +kernel

-- ACT-VIII-1994: National Fund for Cultural Heritage Act, 1994
def instr_511_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:national heritage", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩]
def instr_511_defs : List String :=
  ["Board", "Fund", "national heritage"]
def instr_511_internalRefs : List InternalRef :=
  [⟨"body:2", "6", "", 5, 11, "body"⟩, ⟨"body:2", "3", "", 2, 0, "body"⟩]
def instr_511_externalRefs : List (String × String × Nat) :=
  [("body:7", "Income Tax Ordinance, 1979", 962), ("body:10", "National Fund for Cultural Heritage Ordinance, 1994", 962)]
def instr_511_defRefs : List (String × String × Nat) :=
  []
def instr_511 : Instr :=
  { code := "ACT-VIII-1994",
    title := "National Fund for Cultural Heritage Act, 1994",
    year := 1994,
    sections := instr_511_sections,
    defs := instr_511_defs,
    internalRefs := instr_511_internalRefs,
    externalRefs := instr_511_externalRefs,
    defRefs := instr_511_defRefs }
theorem instr_511_missing_sec : internalMissingSectionFaults instr_511 = [] := by decide +kernel
theorem instr_511_omitted_sec : internalOmittedSectionFaults instr_511 = [] := by decide +kernel
theorem instr_511_missing_sub : internalMissingSubFaults instr_511 = [] := by decide +kernel
theorem instr_511_omitted_sub : internalOmittedSubFaults instr_511 = [] := by decide +kernel
theorem instr_511_external : externalFaults statuteIndex statuteIndexTree instr_511 = [("body:7", "Income Tax Ordinance, 1979"), ("body:10", "National Fund for Cultural Heritage Ordinance, 1994")] := by decide +kernel
theorem instr_511_defrefs : defRefFaults instr_511 = [] := by decide +kernel
theorem instr_511_dup_secs : duplicateSectionKeys instr_511 = [] := by decide +kernel
theorem instr_511_dup_subs : duplicateSubPaths instr_511 = [] := by decide +kernel
theorem instr_511_body_gaps : bodySectionGaps instr_511 = [] := by decide +kernel

-- ACT-LXI-1973: National Guards Act, 1973
def instr_512_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .omitted⟩, ⟨"d", .omitted⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:college", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:commanding officer", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:directorate of education", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:Director-General", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:district", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:division", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:employer", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:enrolled", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:Force", .inForce⟩, ⟨"11", .inForce⟩, ⟨"def:independent company", .inForce⟩, ⟨"12", .inForce⟩, ⟨"def:junior commissioned officer", .inForce⟩, ⟨"13", .inForce⟩, ⟨"def:non-commissioned officer", .inForce⟩, ⟨"14", .inForce⟩, ⟨"def:officer", .inForce⟩, ⟨"15", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"16", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"17", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"18", .inForce⟩, ⟨"def:unit", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "25", .omitted, []⟩,
   ⟨"body", "26", .omitted, []⟩,
   ⟨"body", "27", .omitted, []⟩,
   ⟨"body", "28", .omitted, []⟩,
   ⟨"body", "29", .omitted, []⟩,
   ⟨"body", "30", .omitted, []⟩,
   ⟨"body", "31", .omitted, []⟩,
   ⟨"body", "32", .omitted, []⟩,
   ⟨"body", "33", .omitted, []⟩,
   ⟨"body", "34", .omitted, []⟩,
   ⟨"body", "35", .omitted, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "36A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "40A", .inForce, []⟩,
   ⟨"body", "41", .omitted, []⟩]
def instr_512_defs : List String :=
  ["Board", "college", "commanding officer", "directorate of education", "Director-General", "district", "division", "employer", "enrolled", "Force", "independent company", "junior commissioned officer", "non-commissioned officer", "officer", "prescribed", "regulations", "rules", "unit"]
def instr_512_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "a", 2, 0, "body"⟩, ⟨"body:4", "3", "b", 2, 1, "body"⟩, ⟨"body:4", "3", "", 2, 4, "body"⟩, ⟨"body:9", "8", "", 7, 2, "body"⟩, ⟨"body:14", "13", "", 12, 2, "body"⟩, ⟨"body:15", "2", "1", 1, 0, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:16", "2", "1", 1, 0, "body"⟩, ⟨"body:16", "16", "2", 15, 1, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:18", "16", "", 15, 5, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:38", "38", "1", 38, 0, "body"⟩, ⟨"body:39", "19", "", 18, 0, "body"⟩]
def instr_512_externalRefs : List (String × String × Nat) :=
  [("body:2", "Mujahid Force Ordinance, 1965", 962), ("body:18", "ACT-XXXIX-1952", 632), ("body:18", "ACT-XXXIX-1952", 632), ("body:20", "ACT-V-1898", 164), ("body:20", "ACT-V-1898", 164), ("body:20", "ACT-V-1898", 164), ("body:24", "ACT-V-1898", 164), ("body:38", "ACT-V-1898", 164), ("body:39", "ACT-XXXIX-1952", 632), ("body:40A", "National Guards (Amendment) Act, 1975", 962)]
def instr_512_defRefs : List (String × String × Nat) :=
  []
def instr_512 : Instr :=
  { code := "ACT-LXI-1973",
    title := "National Guards Act, 1973",
    year := 1973,
    sections := instr_512_sections,
    defs := instr_512_defs,
    internalRefs := instr_512_internalRefs,
    externalRefs := instr_512_externalRefs,
    defRefs := instr_512_defRefs }
theorem instr_512_missing_sec : internalMissingSectionFaults instr_512 = [] := by decide +kernel
theorem instr_512_omitted_sec : internalOmittedSectionFaults instr_512 = [] := by decide +kernel
theorem instr_512_missing_sub : internalMissingSubFaults instr_512 = [] := by decide +kernel
theorem instr_512_omitted_sub : internalOmittedSubFaults instr_512 = [] := by decide +kernel
theorem instr_512_external : externalFaults statuteIndex statuteIndexTree instr_512 = [("body:2", "Mujahid Force Ordinance, 1965"), ("body:40A", "National Guards (Amendment) Act, 1975")] := by decide +kernel
theorem instr_512_defrefs : defRefFaults instr_512 = [] := by decide +kernel
theorem instr_512_dup_secs : duplicateSectionKeys instr_512 = [] := by decide +kernel
theorem instr_512_dup_subs : duplicateSubPaths instr_512 = [] := by decide +kernel
theorem instr_512_body_gaps : bodySectionGaps instr_512 = [] := by decide +kernel

-- ACT-XI-1991: National Highway Authority (NHA) Act, 1991
def instr_513_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Auditor General", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"ca", .inForce⟩, ⟨"def:CDWP", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:chief executive officer", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"ea", .inForce⟩, ⟨"def:ECNEC", .inForce⟩, ⟨"eb", .inForce⟩, ⟨"def:executive member", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"fa", .inForce⟩, ⟨"def:motorway", .inForce⟩, ⟨"fb", .inForce⟩, ⟨"def:motorway link road", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:National Highway", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Regulations", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:road", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"l/la", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"l/lb", .inForce⟩, ⟨"def:SOE Act", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:strategic road", .inForce⟩, ⟨"n", .omitted⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/xiv", .inForce⟩, ⟨"2/xv", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"3/vi", .inForce⟩, ⟨"3/vii", .inForce⟩, ⟨"3/viii", .inForce⟩, ⟨"3/ix", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"sch1", "partI", .inForce, []⟩]
def instr_513_defs : List String :=
  ["Auditor General", "Authority", "Board", "CDWP", "chief executive officer", "Council", "ECNEC", "executive member", "member", "motorway", "motorway link road", "National Highway", "Chairman", "Regulations", "road", "rules", "Schedule", "SOE Act", "strategic road"]
def instr_513_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 5, "body"⟩, ⟨"body:2", "2", "fa", 1, 18, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:10", "11", "1", 10, 0, "body"⟩, ⟨"body:10", "11", "2", 10, 1, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "2/iii", 9, 4, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:18", "18", "2", 17, 1, "body"⟩, ⟨"body:18", "18", "3", 17, 2, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:20", "20", "2", 19, 1, "body"⟩]
def instr_513_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-VII-2023", 236), ("body:13", "ACT-LXX-1973", 150), ("body:15", "ACT-XLV-1860", 399), ("body:17", "Industrial Relations Ordinance, 1969", 962), ("body:17", "Industrial Relations Ordinance, 1969", 962), ("body:19", "ACT-IX-1914", 108), ("body:26", "ACT-I-1894", 5), ("body:33", "ACT-VII-2023", 236)]
def instr_513_defRefs : List (String × String × Nat) :=
  []
def instr_513 : Instr :=
  { code := "ACT-XI-1991",
    title := "National Highway Authority (NHA) Act, 1991",
    year := 1991,
    sections := instr_513_sections,
    defs := instr_513_defs,
    internalRefs := instr_513_internalRefs,
    externalRefs := instr_513_externalRefs,
    defRefs := instr_513_defRefs }
theorem instr_513_missing_sec : internalMissingSectionFaults instr_513 = [] := by decide +kernel
theorem instr_513_omitted_sec : internalOmittedSectionFaults instr_513 = [] := by decide +kernel
theorem instr_513_missing_sub : internalMissingSubFaults instr_513 = [] := by decide +kernel
theorem instr_513_omitted_sub : internalOmittedSubFaults instr_513 = [] := by decide +kernel
theorem instr_513_external : externalFaults statuteIndex statuteIndexTree instr_513 = [("body:17", "Industrial Relations Ordinance, 1969"), ("body:17", "Industrial Relations Ordinance, 1969")] := by decide +kernel
theorem instr_513_defrefs : defRefFaults instr_513 = [] := by decide +kernel
theorem instr_513_dup_secs : duplicateSectionKeys instr_513 = [] := by decide +kernel
theorem instr_513_dup_subs : duplicateSubPaths instr_513 = [("body:5", "1"), ("body:7", "1")] := by decide +kernel
theorem instr_513_body_gaps : bodySectionGaps instr_513 = [] := by decide +kernel

-- ORD-XL-2000: National Highways Safety Ordinance, 2000
def instr_514_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:ambulance", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"def:animal drawn vehicle", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"def:axle weight", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"def:bicycle'", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:board", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"def:carriage-way", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"def:certificate of registration", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"def:contract carriage", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"def:cycle tract", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"def:delivery vehicle", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"def:driver", .inForce⟩, ⟨"1/xii", .inForce⟩, ⟨"def:fares", .inForce⟩, ⟨"1/xiii", .inForce⟩, ⟨"def:footpath", .inForce⟩, ⟨"1/xiv", .inForce⟩, ⟨"def:good", .inForce⟩, ⟨"1/xv", .inForce⟩, ⟨"def:goods vehicles", .inForce⟩, ⟨"1/xvi", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/xvii", .inForce⟩, ⟨"def:gross vehicle weight", .inForce⟩, ⟨"1/xviii", .inForce⟩, ⟨"def:heavy transport vehicle", .inForce⟩, ⟨"1/xix", .inForce⟩, ⟨"def:intersection", .inForce⟩, ⟨"1/xx", .inForce⟩, ⟨"def:invalid carriage", .inForce⟩, ⟨"1/xxi", .inForce⟩, ⟨"def:laden weight", .inForce⟩, ⟨"1/xxii", .inForce⟩, ⟨"def:Lane", .inForce⟩, ⟨"1/xxiii", .inForce⟩, ⟨"def:level crossing", .inForce⟩, ⟨"1/xxiv", .inForce⟩, ⟨"def:licence", .inForce⟩, ⟨"1/xxv", .inForce⟩, ⟨"def:licensing authority", .inForce⟩, ⟨"1/xxvi", .inForce⟩, ⟨"def:light transport vehicle", .inForce⟩, ⟨"1/xxvii", .inForce⟩, ⟨"def:locomotive", .inForce⟩, ⟨"1/xxviii", .inForce⟩, ⟨"def:moped", .inForce⟩, ⟨"1/xxix", .inForce⟩, ⟨"def:motor cab", .inForce⟩, ⟨"1/xxx", .inForce⟩, ⟨"def:motor car", .inForce⟩, ⟨"1/xxxi", .inForce⟩, ⟨"def:motor cycle", .inForce⟩, ⟨"1/xxxii", .inForce⟩, ⟨"def:motor rickshaw", .inForce⟩, ⟨"1/xxxiii", .inForce⟩, ⟨"def:motor vehicle", .inForce⟩, ⟨"1/xxxiv", .inForce⟩, ⟨"def:motorway", .inForce⟩, ⟨"1/xxxv", .inForce⟩, ⟨"def:national highway", .inForce⟩, ⟨"1/xxxvi", .inForce⟩, ⟨"1/xxxvii", .inForce⟩, ⟨"def:owner", .inForce⟩, ⟨"1/xxxvii/a", .inForce⟩, ⟨"1/xxxvii/b", .inForce⟩, ⟨"1/xxxvii/c", .inForce⟩, ⟨"1/xxxvii/c/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/xxxviii", .inForce⟩, ⟨"def:parking", .inForce⟩, ⟨"1/xxxix", .inForce⟩, ⟨"def:passenger", .inForce⟩, ⟨"1/xl", .inForce⟩, ⟨"def:pedestrians crossing", .inForce⟩, ⟨"1/xli", .inForce⟩, ⟨"def:patrol post", .inForce⟩, ⟨"1/xlii", .inForce⟩, ⟨"def:permit", .inForce⟩, ⟨"1/xliii", .inForce⟩, ⟨"def:police officer", .inForce⟩, ⟨"1/xliv", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/xlv", .inForce⟩, ⟨"def:private carrier", .inForce⟩, ⟨"1/xlvi", .inForce⟩, ⟨"def:public carrier", .inForce⟩, ⟨"1/xlvii", .inForce⟩, ⟨"def:public service vehicle", .inForce⟩, ⟨"1/xlviii", .inForce⟩, ⟨"def:registered laden weight", .inForce⟩, ⟨"1/xlix", .inForce⟩, ⟨"def:registering authority", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:road", .inForce⟩, ⟨"1/li", .inForce⟩, ⟨"def:road marking", .inForce⟩, ⟨"1/lii", .inForce⟩, ⟨"def:road sign", .inForce⟩, ⟨"1/liii", .inForce⟩, ⟨"def:road vehicle", .inForce⟩, ⟨"1/liv", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"1/lv", .inForce⟩, ⟨"def:shoulder", .inForce⟩, ⟨"def:signal", .inForce⟩, ⟨"1/lvii", .inForce⟩, ⟨"def:single axle weight", .inForce⟩, ⟨"1/lviii", .inForce⟩, ⟨"def:stage carrier", .inForce⟩, ⟨"1/lix", .inForce⟩, ⟨"def:tandem axle weight", .inForce⟩, ⟨"def:tractor", .inForce⟩, ⟨"1/lxi", .inForce⟩, ⟨"def:traffic signs", .inForce⟩, ⟨"1/lxii", .inForce⟩, ⟨"def:trailer", .inForce⟩, ⟨"def:transport vehicle", .inForce⟩, ⟨"1/lxiv", .inForce⟩, ⟨"def:tridem axle weight", .inForce⟩, ⟨"1/lxv", .inForce⟩, ⟨"def:tyre pressure", .inForce⟩, ⟨"def:unladen weight", .inForce⟩, ⟨"1/lxvii", .inForce⟩, ⟨"def:weigh station", .inForce⟩, ⟨"1/lxviii", .inForce⟩, ⟨"def:weight", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"9/c", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩]
def instr_514_sections_1 : List Section :=
  [⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/expl", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "64", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, []⟩,
   ⟨"body", "72", .inForce, []⟩,
   ⟨"body", "73", .inForce, []⟩,
   ⟨"body", "74", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, []⟩,
   ⟨"body", "78", .inForce, []⟩,
   ⟨"body", "79", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, []⟩]
def instr_514_sections_2 : List Section :=
  [⟨"body", "81", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "82", .inForce, []⟩,
   ⟨"body", "83", .inForce, []⟩,
   ⟨"body", "84", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "85", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "86", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "87", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "88", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "89", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "90", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, []⟩,
   ⟨"body", "92", .inForce, []⟩,
   ⟨"body", "93", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "94", .inForce, []⟩,
   ⟨"body", "95", .inForce, []⟩,
   ⟨"body", "96", .inForce, []⟩,
   ⟨"body", "97", .inForce, []⟩,
   ⟨"body", "98", .inForce, []⟩,
   ⟨"body", "99", .inForce, []⟩,
   ⟨"sch2", "sectionI", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"sch2", "sectionI/a", .inForce, []⟩,
   ⟨"sch2", "sectionI/b", .inForce, []⟩,
   ⟨"sch2", "sectionI/c", .inForce, []⟩,
   ⟨"sch2", "sectionI/d", .inForce, []⟩,
   ⟨"sch2", "sectionI/e", .inForce, []⟩,
   ⟨"sch2", "sectionI/f", .inForce, []⟩,
   ⟨"sch2", "sectionI/g", .inForce, []⟩,
   ⟨"sch2", "sectionI/h", .inForce, []⟩,
   ⟨"sch2", "sectionI/i", .inForce, []⟩,
   ⟨"sch2", "sectionI/j", .inForce, []⟩,
   ⟨"sch2", "sectionII", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"sch2", "sectionII/1", .inForce, []⟩,
   ⟨"sch2", "sectionII/2", .inForce, []⟩,
   ⟨"sch2", "sectionII/3", .inForce, []⟩,
   ⟨"sch2", "sectionII/4", .inForce, []⟩,
   ⟨"sch2", "sectionII/5", .inForce, []⟩,
   ⟨"sch2", "sectionII/6", .inForce, []⟩,
   ⟨"sch2", "sectionII/7", .inForce, []⟩,
   ⟨"sch2", "sectionII/8", .inForce, []⟩,
   ⟨"sch2", "sectionII/9", .inForce, []⟩,
   ⟨"sch2", "sectionII/10", .inForce, []⟩,
   ⟨"sch2", "sectionIII", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"sch2", "sectionIII/1", .inForce, []⟩,
   ⟨"sch2", "sectionIII/2", .inForce, []⟩,
   ⟨"sch2", "sectionIII/3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch2", "sectionIII/4", .inForce, []⟩,
   ⟨"sch2", "sectionIII/5", .inForce, []⟩,
   ⟨"sch2", "sectionIII/6", .inForce, []⟩,
   ⟨"sch2", "sectionIII/7", .inForce, []⟩,
   ⟨"sch2", "sectionIII/8", .inForce, []⟩,
   ⟨"sch2", "sectionIV", .inForce, []⟩,
   ⟨"sch4", "1", .inForce, []⟩,
   ⟨"sch4", "2", .inForce, []⟩,
   ⟨"sch4", "3", .inForce, []⟩,
   ⟨"sch4", "4", .inForce, []⟩,
   ⟨"sch4", "5", .inForce, []⟩,
   ⟨"sch4", "6", .inForce, []⟩,
   ⟨"sch4", "7", .inForce, []⟩,
   ⟨"sch4", "8", .inForce, []⟩,
   ⟨"sch4", "9", .inForce, []⟩,
   ⟨"sch4", "10", .inForce, []⟩,
   ⟨"sch5", "1", .inForce, []⟩,
   ⟨"sch5", "2", .inForce, []⟩,
   ⟨"sch5", "3", .inForce, []⟩,
   ⟨"sch5", "4", .inForce, []⟩,
   ⟨"sch5", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch6", "1", .inForce, []⟩,
   ⟨"sch6", "2", .inForce, []⟩,
   ⟨"sch6", "3", .inForce, []⟩,
   ⟨"sch6", "4", .inForce, []⟩,
   ⟨"sch6", "5", .inForce, []⟩,
   ⟨"sch6", "6", .inForce, []⟩,
   ⟨"sch6", "7", .inForce, []⟩,
   ⟨"sch6", "8", .inForce, []⟩,
   ⟨"sch6", "9", .inForce, []⟩,
   ⟨"sch6", "10", .inForce, []⟩,
   ⟨"sch6", "11", .inForce, []⟩,
   ⟨"sch7", "1", .inForce, []⟩,
   ⟨"sch7", "2", .inForce, []⟩,
   ⟨"sch7", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch7", "4", .inForce, []⟩,
   ⟨"sch7", "5", .inForce, []⟩,
   ⟨"sch7", "6", .inForce, []⟩,
   ⟨"sch7", "7", .inForce, []⟩,
   ⟨"sch7", "8", .inForce, []⟩,
   ⟨"sch7", "9", .inForce, []⟩,
   ⟨"sch7", "10", .inForce, []⟩,
   ⟨"sch7", "11", .inForce, []⟩,
   ⟨"sch7", "12", .inForce, []⟩,
   ⟨"sch7", "14", .inForce, []⟩,
   ⟨"sch7", "15", .inForce, []⟩,
   ⟨"sch7", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch7", "17", .inForce, []⟩,
   ⟨"sch7", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch7", "20", .inForce, []⟩,
   ⟨"sch7", "21", .inForce, []⟩,
   ⟨"sch7", "22", .inForce, []⟩,
   ⟨"sch7", "23", .inForce, []⟩,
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
   ⟨"sch8", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch8", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch8", "15", .inForce, []⟩,
   ⟨"sch8", "16", .inForce, []⟩,
   ⟨"sch8", "17", .inForce, []⟩,
   ⟨"sch8", "18", .inForce, []⟩,
   ⟨"sch3", "1", .inForce, []⟩,
   ⟨"sch3", "2", .inForce, []⟩,
   ⟨"sch3", "3", .inForce, []⟩,
   ⟨"sch3", "4", .inForce, []⟩,
   ⟨"sch3", "5", .inForce, []⟩,
   ⟨"sch3", "6", .inForce, []⟩,
   ⟨"sch3", "7", .inForce, []⟩,
   ⟨"sch3", "8", .inForce, []⟩,
   ⟨"sch4", "partI", .inForce, []⟩,
   ⟨"sch4", "partII", .inForce, []⟩,
   ⟨"sch4", "partIII", .inForce, []⟩,
   ⟨"sch4", "partIV", .inForce, []⟩,
   ⟨"sch6", "1", .inForce, []⟩,
   ⟨"sch6", "1", .inForce, []⟩,
   ⟨"sch6", "1", .inForce, []⟩]
def instr_514_sections_3 : List Section :=
  [⟨"sch6", "1", .inForce, []⟩,
   ⟨"sch6", "1", .inForce, []⟩,
   ⟨"sch6", "1", .inForce, []⟩,
   ⟨"sch7", "partI", .inForce, []⟩,
   ⟨"sch7", "partII", .inForce, []⟩,
   ⟨"sch7", "partIII", .inForce, []⟩,
   ⟨"sch7", "partV", .inForce, [⟨"126", .inForce⟩, ⟨"127", .inForce⟩, ⟨"128", .inForce⟩, ⟨"129", .inForce⟩, ⟨"130", .inForce⟩, ⟨"131", .inForce⟩, ⟨"132", .inForce⟩, ⟨"133", .inForce⟩, ⟨"134", .inForce⟩, ⟨"135", .inForce⟩, ⟨"136", .inForce⟩, ⟨"137", .inForce⟩, ⟨"138", .inForce⟩, ⟨"139", .inForce⟩, ⟨"140", .inForce⟩]⟩,
   ⟨"sch7", "partV/126", .inForce, []⟩,
   ⟨"sch7", "partV/127", .inForce, []⟩,
   ⟨"sch7", "partV/128", .inForce, []⟩,
   ⟨"sch7", "partV/129", .inForce, []⟩,
   ⟨"sch7", "partV/130", .inForce, []⟩,
   ⟨"sch7", "partV/131", .inForce, []⟩,
   ⟨"sch7", "partV/132", .inForce, []⟩,
   ⟨"sch7", "partV/133", .inForce, []⟩,
   ⟨"sch7", "partV/134", .inForce, []⟩,
   ⟨"sch7", "partV/135", .inForce, []⟩,
   ⟨"sch7", "partV/136", .inForce, []⟩,
   ⟨"sch7", "partV/137", .inForce, []⟩,
   ⟨"sch7", "partV/138", .inForce, []⟩,
   ⟨"sch7", "partV/139", .inForce, []⟩,
   ⟨"sch7", "partV/140", .inForce, []⟩,
   ⟨"sch7", "partVI", .inForce, []⟩,
   ⟨"sch8", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch8", "partI/1", .inForce, []⟩,
   ⟨"sch8", "partI/2", .inForce, []⟩,
   ⟨"sch8", "partI/3", .inForce, []⟩,
   ⟨"sch8", "partI/4", .inForce, []⟩,
   ⟨"sch8", "partI/5", .inForce, []⟩,
   ⟨"sch8", "partI/6", .inForce, []⟩,
   ⟨"sch8", "partII", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"xxxv", .inForce⟩, ⟨"xxxvi", .inForce⟩, ⟨"xxxvii", .inForce⟩, ⟨"xxxviii", .inForce⟩, ⟨"xxxix", .inForce⟩, ⟨"xl", .inForce⟩, ⟨"xli", .inForce⟩, ⟨"xlii", .inForce⟩, ⟨"xliii", .inForce⟩, ⟨"xliv", .inForce⟩, ⟨"xlvi", .inForce⟩, ⟨"xlvii", .inForce⟩, ⟨"xlviii", .inForce⟩, ⟨"xlix", .inForce⟩]⟩,
   ⟨"sch8", "partII/i", .inForce, []⟩,
   ⟨"sch8", "partII/ii", .inForce, []⟩,
   ⟨"sch8", "partII/iii", .inForce, []⟩,
   ⟨"sch8", "partII/iv", .inForce, []⟩,
   ⟨"sch8", "partII/v", .inForce, []⟩,
   ⟨"sch8", "partII/vi", .inForce, []⟩,
   ⟨"sch8", "partII/vii", .inForce, []⟩,
   ⟨"sch8", "partII/viii", .inForce, []⟩,
   ⟨"sch8", "partII/ix", .inForce, []⟩,
   ⟨"sch8", "partII/x", .inForce, []⟩,
   ⟨"sch8", "partII/xi", .inForce, []⟩,
   ⟨"sch8", "partII/xii", .inForce, []⟩,
   ⟨"sch8", "partII/xiii", .inForce, []⟩,
   ⟨"sch8", "partII/xiv", .inForce, []⟩,
   ⟨"sch8", "partII/xv", .inForce, []⟩,
   ⟨"sch8", "partII/xvi", .inForce, []⟩,
   ⟨"sch8", "partII/xvii", .inForce, []⟩,
   ⟨"sch8", "partII/xviii", .inForce, []⟩,
   ⟨"sch8", "partII/xix", .inForce, []⟩,
   ⟨"sch8", "partII/xx", .inForce, []⟩,
   ⟨"sch8", "partII/xxi", .inForce, []⟩,
   ⟨"sch8", "partII/xxii", .inForce, []⟩,
   ⟨"sch8", "partII/xxiii", .inForce, []⟩,
   ⟨"sch8", "partII/xxiv", .inForce, []⟩,
   ⟨"sch8", "partII/a", .inForce, []⟩,
   ⟨"sch8", "partII/b", .inForce, []⟩,
   ⟨"sch8", "partII/c", .inForce, []⟩,
   ⟨"sch8", "partII/xxv", .inForce, []⟩,
   ⟨"sch8", "partII/xxvi", .inForce, []⟩,
   ⟨"sch8", "partII/xxvii", .inForce, []⟩,
   ⟨"sch8", "partII/xxviii", .inForce, []⟩,
   ⟨"sch8", "partII/xxix", .inForce, []⟩,
   ⟨"sch8", "partII/xxx", .inForce, []⟩,
   ⟨"sch8", "partII/xxxi", .inForce, []⟩,
   ⟨"sch8", "partII/xxxii", .inForce, []⟩,
   ⟨"sch8", "partII/xxxiii", .inForce, []⟩,
   ⟨"sch8", "partII/xxxiv", .inForce, []⟩,
   ⟨"sch8", "partII/xxxv", .inForce, []⟩,
   ⟨"sch8", "partII/xxxvi", .inForce, []⟩,
   ⟨"sch8", "partII/xxxvii", .inForce, []⟩,
   ⟨"sch8", "partII/xxxviii", .inForce, []⟩,
   ⟨"sch8", "partII/xxxix", .inForce, []⟩,
   ⟨"sch8", "partII/xl", .inForce, []⟩,
   ⟨"sch8", "partII/xli", .inForce, []⟩,
   ⟨"sch8", "partII/xlii", .inForce, []⟩,
   ⟨"sch8", "partII/xliii", .inForce, []⟩,
   ⟨"sch8", "partII/xliv", .inForce, []⟩,
   ⟨"sch8", "partII/xiv", .inForce, []⟩,
   ⟨"sch8", "partII/xlvi", .inForce, []⟩,
   ⟨"sch8", "partII/xlvii", .inForce, []⟩,
   ⟨"sch8", "partII/xlviii", .inForce, []⟩,
   ⟨"sch8", "partII/xlix", .inForce, []⟩,
   ⟨"sch8", "partIII", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩]⟩,
   ⟨"sch8", "partIII/i", .inForce, []⟩,
   ⟨"sch8", "partIII/ii", .inForce, []⟩,
   ⟨"sch8", "partIII/iii", .inForce, []⟩,
   ⟨"sch8", "partIII/iv", .inForce, []⟩,
   ⟨"sch8", "partIII/v", .inForce, []⟩,
   ⟨"sch8", "partIII/vi", .inForce, []⟩,
   ⟨"sch8", "partIII/vii", .inForce, []⟩,
   ⟨"sch8", "partIII/viii", .inForce, []⟩,
   ⟨"sch8", "partIII/ix", .inForce, []⟩,
   ⟨"sch8", "partIII/x", .inForce, []⟩,
   ⟨"sch8", "partIII/xi", .inForce, []⟩,
   ⟨"sch8", "partIII/xii", .inForce, []⟩,
   ⟨"sch8", "partIII/xiii", .inForce, []⟩,
   ⟨"sch8", "partIII/xiv", .inForce, []⟩,
   ⟨"sch8", "partIII/xv", .inForce, []⟩,
   ⟨"sch8", "partIV", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩]⟩,
   ⟨"sch8", "partIV/1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩]⟩,
   ⟨"sch8", "partV", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/xi", .inForce⟩]⟩,
   ⟨"sch8", "partV/1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩]⟩,
   ⟨"sch8", "partVI", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"sch8", "partVI/i", .inForce, []⟩,
   ⟨"sch8", "partVI/ii", .inForce, []⟩,
   ⟨"sch8", "partVI/iii", .inForce, []⟩,
   ⟨"sch8", "partVI/iv", .inForce, []⟩]
def instr_514_sections_4 : List Section :=
  [⟨"sch8", "partVII", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩]⟩,
   ⟨"sch8", "partVII/1", .inForce, []⟩,
   ⟨"sch8", "partVII/2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch8", "partVII/3", .inForce, []⟩,
   ⟨"sch8", "partVII/4", .inForce, []⟩,
   ⟨"sch8", "partVII/5", .inForce, []⟩,
   ⟨"sch8", "partVII/6", .inForce, []⟩,
   ⟨"sch8", "partVII/7", .inForce, []⟩,
   ⟨"sch8", "partVII/8", .inForce, []⟩,
   ⟨"sch8", "partVII/9", .inForce, []⟩,
   ⟨"sch8", "partVII/10", .inForce, []⟩,
   ⟨"sch8", "partVII/11", .inForce, []⟩,
   ⟨"sch8", "partVII/12", .inForce, []⟩,
   ⟨"sch8", "partVII/13", .inForce, []⟩,
   ⟨"sch8", "partVII/14", .inForce, []⟩,
   ⟨"sch8", "partVII/15", .inForce, []⟩,
   ⟨"sch8", "partVII/16", .inForce, []⟩,
   ⟨"sch8", "partVII/17", .inForce, []⟩,
   ⟨"sch8", "partVII/18", .inForce, []⟩,
   ⟨"sch8", "partVII/19", .inForce, []⟩,
   ⟨"sch9", "1", .inForce, []⟩,
   ⟨"sch9", "2", .inForce, []⟩,
   ⟨"sch9", "3", .inForce, []⟩,
   ⟨"sch9", "4", .inForce, []⟩,
   ⟨"sch10", "1", .inForce, []⟩,
   ⟨"sch10", "2", .inForce, []⟩,
   ⟨"sch10", "3", .inForce, []⟩,
   ⟨"sch10", "4", .inForce, []⟩,
   ⟨"sch10", "5", .inForce, []⟩,
   ⟨"sch10", "6", .inForce, []⟩,
   ⟨"sch10", "7", .inForce, []⟩,
   ⟨"sch10", "8", .inForce, []⟩,
   ⟨"sch10", "9", .inForce, []⟩,
   ⟨"sch10", "10", .inForce, []⟩,
   ⟨"sch10", "11", .inForce, []⟩,
   ⟨"sch10", "12", .inForce, []⟩,
   ⟨"sch10", "13", .inForce, []⟩,
   ⟨"sch10", "14", .inForce, []⟩,
   ⟨"sch10", "15", .inForce, []⟩,
   ⟨"sch10", "16", .inForce, []⟩,
   ⟨"sch10", "17", .inForce, []⟩,
   ⟨"sch10", "18", .inForce, []⟩,
   ⟨"sch10", "19", .inForce, []⟩,
   ⟨"sch11", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch11", "2", .inForce, []⟩,
   ⟨"sch11", "3", .inForce, []⟩,
   ⟨"sch11", "4", .inForce, []⟩,
   ⟨"sch11", "5", .inForce, []⟩,
   ⟨"sch11", "6", .inForce, []⟩,
   ⟨"sch11", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch11", "8", .inForce, []⟩,
   ⟨"sch11", "9", .inForce, []⟩,
   ⟨"sch11", "10", .inForce, []⟩,
   ⟨"sch11", "11", .inForce, []⟩,
   ⟨"sch11", "12", .inForce, []⟩,
   ⟨"sch11", "13", .inForce, []⟩,
   ⟨"sch11", "14", .inForce, []⟩,
   ⟨"sch11", "15", .inForce, []⟩,
   ⟨"sch11", "16", .inForce, []⟩,
   ⟨"sch11", "17", .inForce, []⟩,
   ⟨"sch11", "18", .inForce, []⟩,
   ⟨"sch11", "19", .inForce, []⟩,
   ⟨"sch11", "20", .inForce, []⟩,
   ⟨"sch11", "21", .inForce, []⟩,
   ⟨"sch11", "22", .inForce, []⟩,
   ⟨"sch11", "23", .inForce, []⟩,
   ⟨"sch11", "24", .inForce, []⟩,
   ⟨"sch11", "25", .inForce, []⟩,
   ⟨"sch11", "26", .inForce, []⟩,
   ⟨"sch11", "27", .inForce, []⟩,
   ⟨"sch11", "28", .inForce, []⟩,
   ⟨"sch11", "29", .inForce, []⟩,
   ⟨"sch11", "31", .inForce, []⟩,
   ⟨"sch11", "32", .inForce, []⟩,
   ⟨"sch11", "33", .inForce, []⟩,
   ⟨"sch11", "34", .inForce, []⟩,
   ⟨"sch11", "35", .inForce, []⟩,
   ⟨"sch11", "36", .inForce, []⟩,
   ⟨"sch11", "37", .inForce, []⟩,
   ⟨"sch11", "38", .inForce, []⟩,
   ⟨"sch11", "39", .inForce, []⟩,
   ⟨"sch11", "40", .inForce, []⟩,
   ⟨"sch11", "41", .inForce, []⟩,
   ⟨"sch11", "42", .inForce, []⟩,
   ⟨"sch11", "44", .inForce, []⟩,
   ⟨"sch11", "45", .inForce, []⟩,
   ⟨"sch11", "46", .inForce, []⟩,
   ⟨"sch11", "47", .inForce, []⟩,
   ⟨"sch11", "48", .inForce, []⟩,
   ⟨"sch11", "49", .inForce, []⟩,
   ⟨"sch11", "50", .inForce, []⟩,
   ⟨"sch11", "51", .inForce, []⟩,
   ⟨"sch11", "52", .inForce, []⟩,
   ⟨"sch12", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"14/i", .inForce⟩, ⟨"14/ii", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩, ⟨"21", .inForce⟩, ⟨"22", .inForce⟩, ⟨"23", .inForce⟩, ⟨"24", .inForce⟩, ⟨"25", .inForce⟩, ⟨"26", .inForce⟩, ⟨"27", .inForce⟩, ⟨"28", .inForce⟩, ⟨"29", .inForce⟩, ⟨"30", .inForce⟩, ⟨"31", .inForce⟩, ⟨"32", .inForce⟩, ⟨"33", .inForce⟩, ⟨"34", .inForce⟩, ⟨"35", .inForce⟩, ⟨"36", .inForce⟩, ⟨"37", .inForce⟩, ⟨"38", .inForce⟩, ⟨"39", .inForce⟩, ⟨"40", .inForce⟩, ⟨"41", .inForce⟩, ⟨"42", .inForce⟩]⟩,
   ⟨"sch12", "partI/1", .inForce, []⟩,
   ⟨"sch12", "partI/2", .inForce, []⟩,
   ⟨"sch12", "partI/3", .inForce, []⟩,
   ⟨"sch12", "partI/4", .inForce, []⟩,
   ⟨"sch12", "partI/5", .inForce, []⟩,
   ⟨"sch12", "partI/6", .inForce, []⟩,
   ⟨"sch12", "partI/7", .inForce, []⟩,
   ⟨"sch12", "partI/8", .inForce, []⟩,
   ⟨"sch12", "partI/9", .inForce, []⟩,
   ⟨"sch12", "partI/10", .inForce, []⟩,
   ⟨"sch12", "partI/11", .inForce, []⟩,
   ⟨"sch12", "partI/12", .inForce, []⟩,
   ⟨"sch12", "partI/13", .inForce, []⟩,
   ⟨"sch12", "partI/14", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch12", "partI/15", .inForce, []⟩,
   ⟨"sch12", "partI/16", .inForce, []⟩,
   ⟨"sch12", "partI/17", .inForce, []⟩,
   ⟨"sch12", "partI/18", .inForce, []⟩,
   ⟨"sch12", "partI/19", .inForce, []⟩,
   ⟨"sch12", "partI/20", .inForce, []⟩,
   ⟨"sch12", "partI/21", .inForce, []⟩,
   ⟨"sch12", "partI/22", .inForce, []⟩,
   ⟨"sch12", "partI/23", .inForce, []⟩,
   ⟨"sch12", "partI/24", .inForce, []⟩,
   ⟨"sch12", "partI/25", .inForce, []⟩,
   ⟨"sch12", "partI/26", .inForce, []⟩,
   ⟨"sch12", "partI/27", .inForce, []⟩,
   ⟨"sch12", "partI/28", .inForce, []⟩,
   ⟨"sch12", "partI/29", .inForce, []⟩,
   ⟨"sch12", "partI/30", .inForce, []⟩,
   ⟨"sch12", "partI/31", .inForce, []⟩,
   ⟨"sch12", "partI/32", .inForce, []⟩,
   ⟨"sch12", "partI/33", .inForce, []⟩,
   ⟨"sch12", "partI/34", .inForce, []⟩,
   ⟨"sch12", "partI/35", .inForce, []⟩,
   ⟨"sch12", "partI/36", .inForce, []⟩,
   ⟨"sch12", "partI/37", .inForce, []⟩,
   ⟨"sch12", "partI/38", .inForce, []⟩,
   ⟨"sch12", "partI/39", .inForce, []⟩,
   ⟨"sch12", "partI/40", .inForce, []⟩,
   ⟨"sch12", "partI/41", .inForce, []⟩,
   ⟨"sch12", "partI/42", .inForce, []⟩,
   ⟨"sch12", "partII", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩]⟩,
   ⟨"sch12", "partII/1", .inForce, []⟩,
   ⟨"sch12", "partII/2", .inForce, []⟩,
   ⟨"sch12", "partII/3", .inForce, []⟩,
   ⟨"sch12", "partII/4", .inForce, []⟩,
   ⟨"sch12", "partII/5", .inForce, []⟩,
   ⟨"sch12", "partII/6", .inForce, []⟩,
   ⟨"sch12", "partII/7", .inForce, []⟩,
   ⟨"sch12", "partII/8", .inForce, []⟩,
   ⟨"sch12", "partII/9", .inForce, []⟩,
   ⟨"sch12", "partII/10", .inForce, []⟩,
   ⟨"sch12", "partII/11", .inForce, []⟩,
   ⟨"sch12", "partII/12", .inForce, []⟩,
   ⟨"sch12", "partII/13", .inForce, []⟩,
   ⟨"sch12", "partII/14", .inForce, []⟩,
   ⟨"sch12", "partII/15", .inForce, []⟩]
def instr_514_sections : List Section :=
  instr_514_sections_0 ++ (instr_514_sections_1 ++ (instr_514_sections_2 ++ (instr_514_sections_3 ++ (instr_514_sections_4))))
def instr_514_defs : List String :=
  ["ambulance", "animal drawn vehicle", "axle weight", "bicycle'", "board", "carriage-way", "certificate of registration", "contract carriage", "cycle tract", "delivery vehicle", "driver", "fares", "footpath", "good", "goods vehicles", "Government", "gross vehicle weight", "heavy transport vehicle", "intersection", "invalid carriage", "laden weight", "Lane", "level crossing", "licence", "licensing authority", "light transport vehicle", "locomotive", "moped", "motor cab", "motor car", "motor cycle", "motor rickshaw", "motor vehicle", "motorway", "national highway", "owner", "parking", "passenger", "pedestrians crossing", "patrol post", "permit", "police officer", "prescribed", "private carrier", "public carrier", "public service vehicle", "registered laden weight", "registering authority", "road", "road marking", "road sign", "road vehicle", "Schedule", "shoulder", "signal", "single axle weight", "stage carrier", "tandem axle weight", "tractor", "traffic signs", "trailer", "transport vehicle", "tridem axle weight", "tyre pressure", "unladen weight", "weigh station", "weight"]
def instr_514_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "3", 3, 5, "body"⟩, ⟨"body:5", "3", "", 2, 0, "body"⟩, ⟨"body:5", "4", "", 3, 6, "body"⟩, ⟨"body:6", "4", "", 3, 6, "body"⟩, ⟨"body:6", "4", "", 3, 6, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "3", 5, 2, "body"⟩, ⟨"body:6", "6", "9/a", 5, 12, "body"⟩, ⟨"body:8", "7", "2", 6, 1, "body"⟩, ⟨"body:8", "6", "", 5, 15, "body"⟩, ⟨"body:11", "4", "", 3, 6, "body"⟩, ⟨"body:11", "6", "5", 5, 4, "body"⟩, ⟨"body:12", "10", "", 9, 0, "body"⟩, ⟨"body:12", "11", "", 10, 6, "body"⟩, ⟨"body:13", "13", "3", 12, 2, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:16", "15", "", 14, 0, "body"⟩, ⟨"body:18", "19", "", 18, 2, "body"⟩, ⟨"body:18", "21", "", 20, 2, "body"⟩, ⟨"body:18", "35", "", 34, 5, "body"⟩, ⟨"body:18", "36", "", 35, 0, "body"⟩, ⟨"body:19", "21", "", 20, 2, "body"⟩, ⟨"body:19", "35", "", 34, 5, "body"⟩, ⟨"body:19", "36", "", 35, 0, "body"⟩, ⟨"body:19", "38", "", 37, 18, "body"⟩, ⟨"body:21", "19", "", 18, 2, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:24", "25", "", 24, 2, "body"⟩, ⟨"body:24", "20", "4", 19, 3, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:25", "29", "1", 28, 0, "body"⟩, ⟨"body:25", "20", "3", 19, 2, "body"⟩, ⟨"body:25", "25", "1", 24, 0, "body"⟩, ⟨"body:26", "26", "1", 25, 0, "body"⟩, ⟨"body:29", "29", "1", 28, 0, "body"⟩, ⟨"body:29", "29", "1", 28, 0, "body"⟩, ⟨"body:29", "29", "4", 28, 12, "body"⟩, ⟨"body:29", "29", "4", 28, 12, "body"⟩, ⟨"body:31", "23", "", 22, 9, "body"⟩, ⟨"body:31", "29", "", 28, 15, "body"⟩, ⟨"body:31", "30", "", 29, 7, "body"⟩, ⟨"body:31", "34", "1", 33, 0, "body"⟩, ⟨"body:31", "34", "3", 33, 2, "body"⟩, ⟨"body:32", "32", "1", 31, 0, "body"⟩, ⟨"body:34", "35", "", 34, 5, "body"⟩, ⟨"body:34", "18", "", 17, 3, "body"⟩, ⟨"body:34", "34", "3", 33, 2, "body"⟩, ⟨"body:35", "19", "", 18, 2, "body"⟩, ⟨"body:35", "35", "1", 34, 0, "body"⟩, ⟨"body:35", "35", "1", 34, 0, "body"⟩, ⟨"body:38", "33", "", 32, 4, "body"⟩, ⟨"body:38", "34", "", 33, 4, "body"⟩, ⟨"body:42", "46", "", 45, 5, "body"⟩, ⟨"body:43", "43", "2", 42, 1, "body"⟩, ⟨"body:43", "43", "3", 42, 2, "body"⟩, ⟨"body:43", "43", "4", 42, 3, "body"⟩, ⟨"body:44", "43", "4", 42, 3, "body"⟩, ⟨"body:45", "46", "", 45, 5, "body"⟩, ⟨"body:46", "46", "1", 45, 0, "body"⟩, ⟨"body:46", "46", "1", 45, 0, "body"⟩, ⟨"body:48", "48", "1", 47, 0, "body"⟩, ⟨"body:49", "49", "1", 48, 0, "body"⟩, ⟨"body:49", "49", "1", 48, 0, "body"⟩, ⟨"body:58", "58", "1", 57, 0, "body"⟩, ⟨"body:64", "41", "", 40, 2, "body"⟩, ⟨"body:65", "65", "1", 64, 0, "body"⟩, ⟨"body:66", "66", "1", 65, 0, "body"⟩, ⟨"body:68", "68", "1", 67, 0, "body"⟩, ⟨"body:69", "69", "1", 68, 0, "body"⟩, ⟨"body:71", "60", "", 59, 2, "body"⟩, ⟨"body:71", "65", "", 64, 2, "body"⟩, ⟨"body:71", "66", "", 65, 2, "body"⟩, ⟨"body:71", "67", "", 66, 0, "body"⟩, ⟨"body:71", "68", "", 67, 2, "body"⟩, ⟨"body:71", "69", "", 68, 3, "body"⟩, ⟨"body:71", "70", "", 69, 0, "body"⟩, ⟨"body:75", "75", "1", 74, 0, "body"⟩, ⟨"body:76", "59", "1/b", 58, 3, "body"⟩, ⟨"body:76", "61", "", 60, 5, "body"⟩, ⟨"body:78", "64", "", 63, 12, "body"⟩, ⟨"body:79", "79", "1", 78, 0, "body"⟩, ⟨"body:79", "79", "2", 78, 1, "body"⟩, ⟨"body:79", "79", "3", 78, 2, "body"⟩, ⟨"body:79", "79", "6", 78, 9, "body"⟩, ⟨"body:79", "79", "6", 78, 9, "body"⟩, ⟨"body:83", "27", "", 26, 2, "body"⟩, ⟨"body:83", "41", "", 40, 2, "body"⟩, ⟨"body:83", "51", "", 50, 2, "body"⟩, ⟨"body:83", "67", "", 66, 0, "body"⟩, ⟨"body:83", "68", "", 67, 2, "body"⟩, ⟨"body:83", "69", "", 68, 3, "body"⟩, ⟨"body:83", "70", "", 69, 0, "body"⟩, ⟨"body:83", "71", "", 70, 0, "body"⟩, ⟨"body:83", "72", "", 71, 0, "body"⟩, ⟨"body:83", "73", "", 72, 0, "body"⟩, ⟨"body:83", "74", "", 73, 1, "body"⟩, ⟨"body:83", "75", "", 74, 2, "body"⟩, ⟨"body:83", "76", "", 75, 4, "body"⟩, ⟨"body:83", "78", "", 77, 0, "body"⟩, ⟨"body:84", "79", "8", 78, 11, "body"⟩, ⟨"body:87", "41", "", 40, 2, "body"⟩, ⟨"body:87", "87", "1", 86, 0, "body"⟩, ⟨"body:87", "87", "1", 86, 0, "body"⟩, ⟨"body:89", "79", "", 78, 12, "body"⟩, ⟨"body:89", "87", "", 86, 6, "body"⟩, ⟨"body:90", "90", "1", 89, 0, "body"⟩, ⟨"sch4:10", "86", "", 85, 3, "body"⟩, ⟨"sch4:10", "11", "", 10, 6, "body"⟩]
def instr_514_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XI-1991", 289), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "ACT-XXI-1860", 494), ("body:2", "ORD-XIX-1965", 807), ("body:88", "ACT-V-1898", 164), ("body:90", "ACT-V-1898", 164), ("body:90", "ACT-V-1861", 161), ("body:90", "ACT-V-1861", 161), ("body:90", "ACT-V-1898", 164), ("body:92", "ACT-V-1861", 161), ("body:94", "ACT-V-1898", 164)]
def instr_514_defRefs : List (String × String × Nat) :=
  []
def instr_514 : Instr :=
  { code := "ORD-XL-2000",
    title := "National Highways Safety Ordinance, 2000",
    year := 2000,
    sections := instr_514_sections,
    defs := instr_514_defs,
    internalRefs := instr_514_internalRefs,
    externalRefs := instr_514_externalRefs,
    defRefs := instr_514_defRefs }
theorem instr_514_missing_sec : internalMissingSectionFaults instr_514 = [] := by decide +kernel
theorem instr_514_omitted_sec : internalOmittedSectionFaults instr_514 = [] := by decide +kernel
theorem instr_514_missing_sub : internalMissingSubFaults instr_514 = [("body:76", "59", "1/b")] := by decide +kernel
theorem instr_514_omitted_sub : internalOmittedSubFaults instr_514 = [] := by decide +kernel
theorem instr_514_external : externalFaults statuteIndex statuteIndexTree instr_514 = [("body:2", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_514_defrefs : defRefFaults instr_514 = [] := by decide +kernel
theorem instr_514_dup_secs : duplicateSectionKeys instr_514 = ["sch6:1", "sch6:1", "sch6:1", "sch6:1", "sch6:1", "sch6:1", "sch8:partII/xiv"] := by decide +kernel
def instr_514_dup_subs_expected_0 : List (String × String) := [("body:2", "1/ii"), ("body:2", "1/iii"), ("body:2", "1/iv"), ("body:2", "1/v")]
theorem instr_514_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_514_sections_0, [], [], [], []⟩ = instr_514_dup_subs_expected_0 := by decide +kernel
def instr_514_dup_subs_expected_1 : List (String × String) := []
theorem instr_514_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_514_sections_1, [], [], [], []⟩ = instr_514_dup_subs_expected_1 := by decide +kernel
def instr_514_dup_subs_expected_2 : List (String × String) := []
theorem instr_514_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_514_sections_2, [], [], [], []⟩ = instr_514_dup_subs_expected_2 := by decide +kernel
def instr_514_dup_subs_expected_3 : List (String × String) := []
theorem instr_514_dup_subs_3 : duplicateSubPaths ⟨"", "", 0, instr_514_sections_3, [], [], [], []⟩ = instr_514_dup_subs_expected_3 := by decide +kernel
def instr_514_dup_subs_expected_4 : List (String × String) := []
theorem instr_514_dup_subs_4 : duplicateSubPaths ⟨"", "", 0, instr_514_sections_4, [], [], [], []⟩ = instr_514_dup_subs_expected_4 := by decide +kernel
theorem instr_514_dup_subs : duplicateSubPaths instr_514 = instr_514_dup_subs_expected_0 ++ (instr_514_dup_subs_expected_1 ++ (instr_514_dup_subs_expected_2 ++ (instr_514_dup_subs_expected_3 ++ (instr_514_dup_subs_expected_4)))) := ((splitDupSub instr_514_sections_0 (instr_514_sections_1 ++ (instr_514_sections_2 ++ (instr_514_sections_3 ++ (instr_514_sections_4))))).trans (appEq instr_514_dup_subs_0 ((splitDupSub instr_514_sections_1 (instr_514_sections_2 ++ (instr_514_sections_3 ++ (instr_514_sections_4)))).trans (appEq instr_514_dup_subs_1 ((splitDupSub instr_514_sections_2 (instr_514_sections_3 ++ (instr_514_sections_4))).trans (appEq instr_514_dup_subs_2 ((splitDupSub instr_514_sections_3 (instr_514_sections_4)).trans (appEq instr_514_dup_subs_3 instr_514_dup_subs_4))))))))
theorem instr_514_body_gaps : bodySectionGaps instr_514 = [] := by decide +kernel

-- ACT-XVII-2022: National Information Technology Board (NITB) Act, 2022
def instr_515_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:NITB", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:certification", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:CEO", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:data", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:division concerned", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:erstwhile NITB", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:IT", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:standardization", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩, ⟨"u", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩]
def instr_515_defs : List String :=
  ["NITB", "certification", "Chairman", "CEO", "data", "division concerned", "erstwhile NITB", "Fund", "IT", "member", "prescribed", "regulations", "rules", "standardization"]
def instr_515_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 4, "body"⟩, ⟨"body:7", "8", "", 7, 21, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩]
def instr_515_externalRefs : List (String × String × Nat) :=
  [("body:13", "ACT-LXXI-1973", 151), ("body:15", "ACT-V-2019-2", 186), ("body:18", "ORD-X-1961", 775), ("body:27", "ACT-X-2012", 273), ("body:28", "ACT-XLV-1860", 399)]
def instr_515_defRefs : List (String × String × Nat) :=
  []
def instr_515 : Instr :=
  { code := "ACT-XVII-2022",
    title := "National Information Technology Board (NITB) Act, 2022",
    year := 2022,
    sections := instr_515_sections,
    defs := instr_515_defs,
    internalRefs := instr_515_internalRefs,
    externalRefs := instr_515_externalRefs,
    defRefs := instr_515_defRefs }
theorem instr_515_missing_sec : internalMissingSectionFaults instr_515 = [] := by decide +kernel
theorem instr_515_omitted_sec : internalOmittedSectionFaults instr_515 = [] := by decide +kernel
theorem instr_515_missing_sub : internalMissingSubFaults instr_515 = [] := by decide +kernel
theorem instr_515_omitted_sub : internalOmittedSubFaults instr_515 = [] := by decide +kernel
theorem instr_515_external : externalFaults statuteIndex statuteIndexTree instr_515 = [] := by decide +kernel
theorem instr_515_defrefs : defRefFaults instr_515 = [] := by decide +kernel
theorem instr_515_dup_secs : duplicateSectionKeys instr_515 = [] := by decide +kernel
theorem instr_515_dup_subs : duplicateSubPaths instr_515 = [] := by decide +kernel
theorem instr_515_body_gaps : bodySectionGaps instr_515 = [] := by decide +kernel

-- ORD-I-1979: National Institute of Cardiovascular Diseases (Administration) Ordinance, 1979
def instr_516_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Executive Director", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Governing Body", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Trust", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩]
def instr_516_defs : List String :=
  ["Chairman", "Executive Director", "Governing Body", "Institute", "Trust"]
def instr_516_internalRefs : List InternalRef :=
  [⟨"body:18", "18", "1", 18, 0, "body"⟩, ⟨"body:18", "18", "1", 18, 0, "body"⟩, ⟨"body:18", "18", "1", 18, 0, "body"⟩]
def instr_516_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXI-1860", 494), ("body:14", "ORD-X-1961", 775), ("body:17", "Industrial Relations Ordinance 1969", 962)]
def instr_516_defRefs : List (String × String × Nat) :=
  []
def instr_516 : Instr :=
  { code := "ORD-I-1979",
    title := "National Institute of Cardiovascular Diseases (Administration) Ordinance, 1979",
    year := 1979,
    sections := instr_516_sections,
    defs := instr_516_defs,
    internalRefs := instr_516_internalRefs,
    externalRefs := instr_516_externalRefs,
    defRefs := instr_516_defRefs }
theorem instr_516_missing_sec : internalMissingSectionFaults instr_516 = [] := by decide +kernel
theorem instr_516_omitted_sec : internalOmittedSectionFaults instr_516 = [] := by decide +kernel
theorem instr_516_missing_sub : internalMissingSubFaults instr_516 = [] := by decide +kernel
theorem instr_516_omitted_sub : internalOmittedSubFaults instr_516 = [] := by decide +kernel
theorem instr_516_external : externalFaults statuteIndex statuteIndexTree instr_516 = [("body:17", "Industrial Relations Ordinance 1969")] := by decide +kernel
theorem instr_516_defrefs : defRefFaults instr_516 = [] := by decide +kernel
theorem instr_516_dup_secs : duplicateSectionKeys instr_516 = ["body:9"] := by decide +kernel
theorem instr_516_dup_subs : duplicateSubPaths instr_516 = [] := by decide +kernel
theorem instr_516_body_gaps : bodySectionGaps instr_516 = [] := by decide +kernel

-- ORD-III-1979: National Institute of Electronics Ordinance, 1979
def instr_517_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Director General", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Division", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:electronic components", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:electronic equipment", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:electronic industry", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:electronics", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Governing Body", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Laboratory", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:standardization", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_517_defs : List String :=
  ["Director", "Director General", "Division", "electronic components", "electronic equipment", "electronic industry", "electronics", "Governing Body", "Institute", "Laboratory", "Member", "standardization"]
def instr_517_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 3, "body"⟩]
def instr_517_externalRefs : List (String × String × Nat) :=
  [("body:11", "ORD-X-1961", 775), ("body:16", "Industrial Relations Ordinance, 1969", 962)]
def instr_517_defRefs : List (String × String × Nat) :=
  []
def instr_517 : Instr :=
  { code := "ORD-III-1979",
    title := "National Institute of Electronics Ordinance, 1979",
    year := 1979,
    sections := instr_517_sections,
    defs := instr_517_defs,
    internalRefs := instr_517_internalRefs,
    externalRefs := instr_517_externalRefs,
    defRefs := instr_517_defRefs }
theorem instr_517_missing_sec : internalMissingSectionFaults instr_517 = [] := by decide +kernel
theorem instr_517_omitted_sec : internalOmittedSectionFaults instr_517 = [] := by decide +kernel
theorem instr_517_missing_sub : internalMissingSubFaults instr_517 = [] := by decide +kernel
theorem instr_517_omitted_sub : internalOmittedSubFaults instr_517 = [] := by decide +kernel
theorem instr_517_external : externalFaults statuteIndex statuteIndexTree instr_517 = [("body:16", "Industrial Relations Ordinance, 1969")] := by decide +kernel
theorem instr_517_defrefs : defRefFaults instr_517 = [] := by decide +kernel
theorem instr_517_dup_secs : duplicateSectionKeys instr_517 = [] := by decide +kernel
theorem instr_517_dup_subs : duplicateSubPaths instr_517 = [] := by decide +kernel
theorem instr_517_body_gaps : bodySectionGaps instr_517 = [] := by decide +kernel

-- ORD-LIV-2002: National Institute of Folk and Traditional Heritage (Lok Virsa), Ordinance, 2002
def instr_518_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Executive committee", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Executive Director", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/m", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩]
def instr_518_defs : List String :=
  ["Board", "Chairman", "Executive committee", "Executive Director", "Fund", "Institute", "regulations", "rules"]
def instr_518_internalRefs : List InternalRef :=
  [⟨"body:7", "6", "2", 5, 7, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩]
def instr_518_externalRefs : List (String × String × Nat) :=
  [("body:14", "ACT-XLV-1860", 399)]
def instr_518_defRefs : List (String × String × Nat) :=
  []
def instr_518 : Instr :=
  { code := "ORD-LIV-2002",
    title := "National Institute of Folk and Traditional Heritage (Lok Virsa), Ordinance, 2002",
    year := 2002,
    sections := instr_518_sections,
    defs := instr_518_defs,
    internalRefs := instr_518_internalRefs,
    externalRefs := instr_518_externalRefs,
    defRefs := instr_518_defRefs }
theorem instr_518_missing_sec : internalMissingSectionFaults instr_518 = [] := by decide +kernel
theorem instr_518_omitted_sec : internalOmittedSectionFaults instr_518 = [] := by decide +kernel
theorem instr_518_missing_sub : internalMissingSubFaults instr_518 = [] := by decide +kernel
theorem instr_518_omitted_sub : internalOmittedSubFaults instr_518 = [] := by decide +kernel
theorem instr_518_external : externalFaults statuteIndex statuteIndexTree instr_518 = [] := by decide +kernel
theorem instr_518_defrefs : defRefFaults instr_518 = [] := by decide +kernel
theorem instr_518_dup_secs : duplicateSectionKeys instr_518 = [] := by decide +kernel
theorem instr_518_dup_subs : duplicateSubPaths instr_518 = [] := by decide +kernel
theorem instr_518_body_gaps : bodySectionGaps instr_518 = [22] := by decide +kernel

-- ACT-XIII-2021: National Institute of Health (Re-organization) Act, 2021.
def instr_519_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:center", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chief Executive Officer", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Chief Financial Officer", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:confidential national data", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Executive Director", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:NIH", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:unit", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"7/e", .inForce⟩, ⟨"7/f", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/w", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/y", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"2/c/iii", .inForce⟩, ⟨"2/c/iv", .inForce⟩, ⟨"2/c/v", .inForce⟩, ⟨"2/c/vi", .inForce⟩, ⟨"2/c/vii", .inForce⟩, ⟨"2/c/viii", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/d/i", .inForce⟩, ⟨"2/d/ii", .inForce⟩, ⟨"2/d/iii", .inForce⟩, ⟨"2/d/iv", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2A/a", .inForce⟩, ⟨"2A/b", .inForce⟩, ⟨"2A/c", .inForce⟩, ⟨"2A/d", .inForce⟩, ⟨"2A/e", .inForce⟩, ⟨"2A/f", .inForce⟩, ⟨"2A/a", .inForce⟩, ⟨"2A/b", .inForce⟩, ⟨"2A/c", .inForce⟩, ⟨"2A/d", .inForce⟩, ⟨"2A/e", .inForce⟩, ⟨"2B", .inForce⟩, ⟨"2B/a", .inForce⟩, ⟨"2B/b", .inForce⟩, ⟨"2B/c", .inForce⟩, ⟨"2B/d", .inForce⟩, ⟨"2B/e", .inForce⟩, ⟨"2B/prov", .inForce⟩, ⟨"2C", .inForce⟩, ⟨"2C/a", .inForce⟩, ⟨"2C/b", .inForce⟩, ⟨"2C/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩]⟩]
def instr_519_sections_1 : List Section :=
  [⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩]
def instr_519_sections : List Section :=
  instr_519_sections_0 ++ (instr_519_sections_1)
def instr_519_defs : List String :=
  ["Board", "center", "Chairperson", "Chief Executive Officer", "Chief Financial Officer", "confidential national data", "Executive Director", "Institute", "NIH", "prescribed", "rules", "regulations", "unit"]
def instr_519_internalRefs : List InternalRef :=
  [⟨"body:2", "6", "", 5, 22, "body"⟩, ⟨"body:2", "4", "", 3, 9, "body"⟩, ⟨"body:2", "22", "", 22, 11, "body"⟩, ⟨"body:2", "4", "", 3, 9, "body"⟩, ⟨"body:2", "3", "", 2, 4, "body"⟩, ⟨"body:5", "5", "1/d", 4, 6, "body"⟩, ⟨"body:5", "5", "1/e", 4, 6, "body"⟩, ⟨"body:5", "5", "1/f", 4, 6, "body"⟩, ⟨"body:5", "5", "1/g", 4, 6, "body"⟩, ⟨"body:6", "5", "", 4, 6, "body"⟩, ⟨"body:6", "2", "", 1, 26, "body"⟩, ⟨"body:6", "2", "", 1, 26, "body"⟩, ⟨"body:6", "6", "2/c", 5, 4, "body"⟩, ⟨"body:6", "6", "2/d", 5, 5, "body"⟩, ⟨"body:6", "6", "2/e", 5, 6, "body"⟩, ⟨"body:6", "6", "2/f", 5, 7, "body"⟩, ⟨"body:6", "6", "2/g", 5, 8, "body"⟩, ⟨"body:6", "6", "2/h", 5, 9, "body"⟩, ⟨"body:10A", "4", "", 3, 9, "body"⟩, ⟨"body:22", "10A", "2", 10, 1, "body"⟩, ⟨"body:22", "10A", "3", 10, 2, "body"⟩, ⟨"body:22", "10A", "4", 10, 3, "body"⟩, ⟨"body:22", "10A", "5", 10, 4, "body"⟩, ⟨"body:22", "10A", "6", 10, 5, "body"⟩, ⟨"body:22", "10A", "7", 10, 6, "body"⟩, ⟨"body:22", "10A", "8", 10, 7, "body"⟩, ⟨"body:28", "28", "2", 28, 2, "body"⟩]
def instr_519_externalRefs : List (String × String × Nat) :=
  [("body:8", "Drugs Ordinance, 1976", 962), ("body:21", "ORD-X-1961", 775), ("body:25", "Industrial Relations Ordinance, 1969", 962), ("body:28", "ACT-LXXI-1973", 151), ("body:33", "National Institute of Health Ordinance, 1980", 962), ("body:33", "Pakistan Health Research Council Act, 2016", 962)]
def instr_519_defRefs : List (String × String × Nat) :=
  []
def instr_519 : Instr :=
  { code := "ACT-XIII-2021",
    title := "National Institute of Health (Re-organization) Act, 2021.",
    year := 2021,
    sections := instr_519_sections,
    defs := instr_519_defs,
    internalRefs := instr_519_internalRefs,
    externalRefs := instr_519_externalRefs,
    defRefs := instr_519_defRefs }
theorem instr_519_missing_sec : internalMissingSectionFaults instr_519 = [] := by decide +kernel
theorem instr_519_omitted_sec : internalOmittedSectionFaults instr_519 = [] := by decide +kernel
theorem instr_519_missing_sub : internalMissingSubFaults instr_519 = [("body:5", "5", "1/d"), ("body:5", "5", "1/e"), ("body:5", "5", "1/f"), ("body:5", "5", "1/g")] := by decide +kernel
theorem instr_519_omitted_sub : internalOmittedSubFaults instr_519 = [] := by decide +kernel
theorem instr_519_external : externalFaults statuteIndex statuteIndexTree instr_519 = [("body:8", "Drugs Ordinance, 1976"), ("body:25", "Industrial Relations Ordinance, 1969"), ("body:33", "National Institute of Health Ordinance, 1980"), ("body:33", "Pakistan Health Research Council Act, 2016")] := by decide +kernel
theorem instr_519_defrefs : defRefFaults instr_519 = [] := by decide +kernel
theorem instr_519_dup_secs : duplicateSectionKeys instr_519 = [] := by decide +kernel
def instr_519_dup_subs_expected_0 : List (String × String) := [("body:5", "1"), ("body:16", "2A/a"), ("body:16", "2A/b"), ("body:16", "2A/c"), ("body:16", "2A/d"), ("body:16", "2A/e")]
theorem instr_519_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_519_sections_0, [], [], [], []⟩ = instr_519_dup_subs_expected_0 := by decide +kernel
def instr_519_dup_subs_expected_1 : List (String × String) := []
theorem instr_519_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_519_sections_1, [], [], [], []⟩ = instr_519_dup_subs_expected_1 := by decide +kernel
theorem instr_519_dup_subs : duplicateSubPaths instr_519 = instr_519_dup_subs_expected_0 ++ (instr_519_dup_subs_expected_1) := ((splitDupSub instr_519_sections_0 (instr_519_sections_1)).trans (appEq instr_519_dup_subs_0 instr_519_dup_subs_1))
theorem instr_519_body_gaps : bodySectionGaps instr_519 = [] := by decide +kernel

-- ACT-III-2007: National Institute of Oceanography Act, 2007
def instr_520_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Director General", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Executive Committee", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Maritime Zone", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:President", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:Technical Advisory Committee", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩]
def instr_520_defs : List String :=
  ["Board", "Director General", "Executive Committee", "Government", "Institute", "Maritime Zone", "Member", "prescribed", "President", "regulations", "rules", "Technical Advisory Committee"]
def instr_520_internalRefs : List InternalRef :=
  [⟨"body:12", "8", "e", 7, 4, "body"⟩, ⟨"body:15", "25", "", 24, 4, "body"⟩]
def instr_520_externalRefs : List (String × String × Nat) :=
  [("body:26", "ORD-XLIX-2001", 824), ("body:27", "Industrial Relational Ordinance, 2002", 962)]
def instr_520_defRefs : List (String × String × Nat) :=
  []
def instr_520 : Instr :=
  { code := "ACT-III-2007",
    title := "National Institute of Oceanography Act, 2007",
    year := 2007,
    sections := instr_520_sections,
    defs := instr_520_defs,
    internalRefs := instr_520_internalRefs,
    externalRefs := instr_520_externalRefs,
    defRefs := instr_520_defRefs }
theorem instr_520_missing_sec : internalMissingSectionFaults instr_520 = [] := by decide +kernel
theorem instr_520_omitted_sec : internalOmittedSectionFaults instr_520 = [] := by decide +kernel
theorem instr_520_missing_sub : internalMissingSubFaults instr_520 = [] := by decide +kernel
theorem instr_520_omitted_sub : internalOmittedSubFaults instr_520 = [] := by decide +kernel
theorem instr_520_external : externalFaults statuteIndex statuteIndexTree instr_520 = [("body:27", "Industrial Relational Ordinance, 2002")] := by decide +kernel
theorem instr_520_defrefs : defRefFaults instr_520 = [] := by decide +kernel
theorem instr_520_dup_secs : duplicateSectionKeys instr_520 = [] := by decide +kernel
theorem instr_520_dup_subs : duplicateSubPaths instr_520 = [] := by decide +kernel
theorem instr_520_body_gaps : bodySectionGaps instr_520 = [] := by decide +kernel

-- ACT-VI-2025: National Institute of Technology Act, 2025
def instr_521_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Board of Directors", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:School", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Controller of Examinations", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:NIT", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:Institute teacher", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:Professor Emeritus", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:registered graduate", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:Representation Committees", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:Search Committer", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:sponsoring company", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:teachers", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"def:Treasurer", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"def:Pro-Vice-Chancellor", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"def:Vice-Chanceller", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/j", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def instr_521_sections_1 : List Section :=
  [⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/i/ii", .inForce⟩, ⟨"3/i/iii", .inForce⟩, ⟨"3/i/iv", .inForce⟩, ⟨"3/i/v", .inForce⟩, ⟨"3/i/vi", .inForce⟩, ⟨"3/i/vii", .inForce⟩, ⟨"3/i/viii", .inForce⟩, ⟨"3/i/ix", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/n/i", .inForce⟩, ⟨"2/n/ii", .inForce⟩, ⟨"2/n/iii", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_521_sections_2 : List Section :=
  [⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/xiv", .inForce⟩, ⟨"2/xv", .inForce⟩, ⟨"2/xvi", .inForce⟩, ⟨"2/xvii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩]⟩]
def instr_521_sections : List Section :=
  instr_521_sections_0 ++ (instr_521_sections_1 ++ (instr_521_sections_2))
def instr_521_defs : List String :=
  ["Academic Council", "Authority", "Board", "Board of Directors", "Chancellor", "Commission", "School", "Controller of Examinations", "Dean", "Department", "Director", "Government", "NIT", "Institute teacher", "prescribed", "Principal", "Professor Emeritus", "Registrar", "registered graduate", "Representation Committees", "Review Panel", "Schedule", "Search Committer", "sponsoring company", "rules", "Syndicate", "teachers", "Treasurer", "Pro-Vice-Chancellor", "Vice-Chanceller"]
def instr_521_internalRefs : List InternalRef :=
  [⟨"body:2", "22", "", 21, 14, "body"⟩, ⟨"body:10", "23", "8", 22, 19, "body"⟩, ⟨"body:10", "23", "", 22, 22, "body"⟩, ⟨"body:12", "12", "7", 11, 12, "body"⟩, ⟨"body:23", "30", "", 29, 13, "body"⟩, ⟨"body:23", "8", "2", 7, 1, "body"⟩, ⟨"body:23", "10", "2", 9, 1, "body"⟩, ⟨"body:23", "23", "1/f", 22, 6, "body"⟩, ⟨"body:23", "23", "1/g", 22, 7, "body"⟩, ⟨"body:23", "23", "1/h", 22, 8, "body"⟩, ⟨"body:23", "23", "1/i", 22, 9, "body"⟩, ⟨"body:23", "23", "1", 22, 0, "body"⟩, ⟨"body:23", "23", "1/f", 22, 6, "body"⟩, ⟨"body:23", "23", "1/g", 22, 7, "body"⟩, ⟨"body:23", "23", "1/h", 22, 8, "body"⟩, ⟨"body:23", "23", "1/f", 22, 6, "body"⟩, ⟨"body:23", "23", "1/g", 22, 7, "body"⟩, ⟨"body:24", "27", "", 26, 23, "body"⟩, ⟨"body:24", "29", "", 28, 14, "body"⟩, ⟨"body:26", "30", "", 29, 13, "body"⟩, ⟨"body:26", "26", "1/d", 25, 4, "body"⟩, ⟨"body:28", "30", "", 29, 13, "body"⟩, ⟨"body:30", "23", "", 22, 22, "body"⟩, ⟨"body:30", "26", "", 25, 16, "body"⟩, ⟨"body:30", "28", "", 27, 17, "body"⟩, ⟨"body:32", "32", "1/a", 31, 1, "body"⟩, ⟨"body:32", "32", "1/i", 31, 9, "body"⟩, ⟨"body:33", "6", "1", 5, 0, "body"⟩, ⟨"body:46", "32", "", 31, 18, "body"⟩, ⟨"body:46", "33", "", 32, 13, "body"⟩, ⟨"body:48", "48", "1/c", 47, 24, "body"⟩, ⟨"body:48", "48", "1/d", 47, 25, "body"⟩]
def instr_521_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:2", "ACT-XIX-2017", 374), ("body:3", "ORD-LIII-2002", 717), ("body:3", "the Constitution", 962), ("body:27", "ACT-II-1882", 23), ("body:37", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:37", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_521_defRefs : List (String × String × Nat) :=
  []
def instr_521 : Instr :=
  { code := "ACT-VI-2025",
    title := "National Institute of Technology Act, 2025",
    year := 2025,
    sections := instr_521_sections,
    defs := instr_521_defs,
    internalRefs := instr_521_internalRefs,
    externalRefs := instr_521_externalRefs,
    defRefs := instr_521_defRefs }
theorem instr_521_missing_sec : internalMissingSectionFaults instr_521 = [] := by decide +kernel
theorem instr_521_omitted_sec : internalOmittedSectionFaults instr_521 = [] := by decide +kernel
theorem instr_521_missing_sub : internalMissingSubFaults instr_521 = [] := by decide +kernel
theorem instr_521_omitted_sub : internalOmittedSubFaults instr_521 = [] := by decide +kernel
theorem instr_521_external : externalFaults statuteIndex statuteIndexTree instr_521 = [("body:3", "the Constitution"), ("body:37", "the Constitution of the Islamic Republic of Pakistan"), ("body:37", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_521_defrefs : defRefFaults instr_521 = [] := by decide +kernel
theorem instr_521_dup_secs : duplicateSectionKeys instr_521 = [] := by decide +kernel
def instr_521_dup_subs_expected_0 : List (String × String) := []
theorem instr_521_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_521_sections_0, [], [], [], []⟩ = instr_521_dup_subs_expected_0 := by decide +kernel
def instr_521_dup_subs_expected_1 : List (String × String) := []
theorem instr_521_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_521_sections_1, [], [], [], []⟩ = instr_521_dup_subs_expected_1 := by decide +kernel
def instr_521_dup_subs_expected_2 : List (String × String) := [("body:48", "1"), ("body:48", "2"), ("body:48", "3"), ("body:48", "4"), ("body:48", "1"), ("body:48", "2"), ("body:48", "3"), ("body:48", "1"), ("body:48", "2"), ("body:48", "3"), ("body:48", "4"), ("body:48", "1"), ("body:48", "1/a"), ("body:48", "1/b"), ("body:48", "1/c"), ("body:48", "1/d"), ("body:48", "2"), ("body:48", "3"), ("body:48", "4"), ("body:48", "4/a"), ("body:48", "4/b"), ("body:48", "4/c"), ("body:48", "4/d"), ("body:48", "1"), ("body:48", "1/a"), ("body:48", "1/b"), ("body:48", "1/c"), ("body:48", "1/d"), ("body:48", "1/e"), ("body:48", "1/f"), ("body:48", "1/g"), ("body:48", "2"), ("body:48", "3"), ("body:48", "4"), ("body:48", "5"), ("body:48", "1"), ("body:48", "2"), ("body:48", "3"), ("body:48", "4"), ("body:48", "5"), ("body:48", "1"), ("body:48", "1/a"), ("body:48", "1/b"), ("body:48", "1/c"), ("body:48", "1/d"), ("body:48", "1/e"), ("body:48", "1/f"), ("body:48", "1/g"), ("body:48", "1/h"), ("body:48", "2"), ("body:48", "3"), ("body:48", "4"), ("body:48", "4/a"), ("body:48", "4/b"), ("body:48", "4/c"), ("body:48", "4/d"), ("body:48", "4/e"), ("body:48", "1"), ("body:48", "1/a"), ("body:48", "1/b"), ("body:48", "1/c"), ("body:48", "1/d"), ("body:48", "1/e"), ("body:48", "1/f"), ("body:48", "1/g"), ("body:48", "2"), ("body:48", "3")]
theorem instr_521_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_521_sections_2, [], [], [], []⟩ = instr_521_dup_subs_expected_2 := by decide +kernel
theorem instr_521_dup_subs : duplicateSubPaths instr_521 = instr_521_dup_subs_expected_0 ++ (instr_521_dup_subs_expected_1 ++ (instr_521_dup_subs_expected_2)) := ((splitDupSub instr_521_sections_0 (instr_521_sections_1 ++ (instr_521_sections_2))).trans (appEq instr_521_dup_subs_0 ((splitDupSub instr_521_sections_1 (instr_521_sections_2)).trans (appEq instr_521_dup_subs_1 instr_521_dup_subs_2))))
theorem instr_521_body_gaps : bodySectionGaps instr_521 = [] := by decide +kernel

-- ORD-XXXVII-2000: National Insurance Corporation (Reorganization) Ordinance, 2000
def instr_522_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Company", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Corporation", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:effective date", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/expl", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩]
def instr_522_defs : List String :=
  ["Company", "Corporation", "effective date"]
def instr_522_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 12, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩]
def instr_522_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Ordinance, 1984", 962), ("body:2", "National Insurance Corporation Act, 1976", 962), ("body:2", "Insurance Act, 1938", 962), ("body:5", "Companies Ordinance, 1984", 962), ("body:6", "Insurance Ordinance 2000", 962), ("body:9", "National Insurance Corporation Act, 1976", 962)]
def instr_522_defRefs : List (String × String × Nat) :=
  []
def instr_522 : Instr :=
  { code := "ORD-XXXVII-2000",
    title := "National Insurance Corporation (Reorganization) Ordinance, 2000",
    year := 2000,
    sections := instr_522_sections,
    defs := instr_522_defs,
    internalRefs := instr_522_internalRefs,
    externalRefs := instr_522_externalRefs,
    defRefs := instr_522_defRefs }
theorem instr_522_missing_sec : internalMissingSectionFaults instr_522 = [] := by decide +kernel
theorem instr_522_omitted_sec : internalOmittedSectionFaults instr_522 = [] := by decide +kernel
theorem instr_522_missing_sub : internalMissingSubFaults instr_522 = [] := by decide +kernel
theorem instr_522_omitted_sub : internalOmittedSubFaults instr_522 = [] := by decide +kernel
theorem instr_522_external : externalFaults statuteIndex statuteIndexTree instr_522 = [("body:2", "Companies Ordinance, 1984"), ("body:2", "National Insurance Corporation Act, 1976"), ("body:2", "Insurance Act, 1938"), ("body:5", "Companies Ordinance, 1984"), ("body:6", "Insurance Ordinance 2000"), ("body:9", "National Insurance Corporation Act, 1976")] := by decide +kernel
theorem instr_522_defrefs : defRefFaults instr_522 = [] := by decide +kernel
theorem instr_522_dup_secs : duplicateSectionKeys instr_522 = [] := by decide +kernel
theorem instr_522_dup_subs : duplicateSubPaths instr_522 = [] := by decide +kernel
theorem instr_522_body_gaps : bodySectionGaps instr_522 = [] := by decide +kernel

-- ORD-VII-1965: National Investment (Unit) Trust Ordinance, 1965
def instr_523_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Management Company", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Trust", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Trustee", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:Trust Deed", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩]
def instr_523_defs : List String :=
  ["Management Company", "rules", "Trust", "Trustee", "Trust Deed"]
def instr_523_internalRefs : List InternalRef :=
  [⟨"body:6", "4", "", 3, 0, "body"⟩]
def instr_523_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Act, 1913", 962), ("body:2", "ORD-XIX-1949", 805), ("body:5", "ACT-II-1882", 23), ("body:5", "Insurance Act, 1938", 962), ("body:5", "Companies Act, 1913", 962), ("body:8", "ACT-XVIII-1891", 468)]
def instr_523_defRefs : List (String × String × Nat) :=
  []
def instr_523 : Instr :=
  { code := "ORD-VII-1965",
    title := "National Investment (Unit) Trust Ordinance, 1965",
    year := 1965,
    sections := instr_523_sections,
    defs := instr_523_defs,
    internalRefs := instr_523_internalRefs,
    externalRefs := instr_523_externalRefs,
    defRefs := instr_523_defRefs }
theorem instr_523_missing_sec : internalMissingSectionFaults instr_523 = [] := by decide +kernel
theorem instr_523_omitted_sec : internalOmittedSectionFaults instr_523 = [] := by decide +kernel
theorem instr_523_missing_sub : internalMissingSubFaults instr_523 = [] := by decide +kernel
theorem instr_523_omitted_sub : internalOmittedSubFaults instr_523 = [] := by decide +kernel
theorem instr_523_external : externalFaults statuteIndex statuteIndexTree instr_523 = [("body:2", "Companies Act, 1913"), ("body:5", "Insurance Act, 1938"), ("body:5", "Companies Act, 1913")] := by decide +kernel
theorem instr_523_defrefs : defRefFaults instr_523 = [] := by decide +kernel
theorem instr_523_dup_secs : duplicateSectionKeys instr_523 = [] := by decide +kernel
theorem instr_523_dup_subs : duplicateSubPaths instr_523 = [] := by decide +kernel
theorem instr_523_body_gaps : bodySectionGaps instr_523 = [] := by decide +kernel

-- ORD-LXXI-2002: National Judicial (Policy Making) Committee Ordinance, 2002
def instr_524_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Fund", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩]
def instr_524_defs : List String :=
  ["Commission", "Committee", "Chairman", "Fund"]
def instr_524_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 0, "body"⟩]
def instr_524_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XIV-1979", 801), ("body:2", "ORD-XIV-1979", 801)]
def instr_524_defRefs : List (String × String × Nat) :=
  []
def instr_524 : Instr :=
  { code := "ORD-LXXI-2002",
    title := "National Judicial (Policy Making) Committee Ordinance, 2002",
    year := 2002,
    sections := instr_524_sections,
    defs := instr_524_defs,
    internalRefs := instr_524_internalRefs,
    externalRefs := instr_524_externalRefs,
    defRefs := instr_524_defRefs }
theorem instr_524_missing_sec : internalMissingSectionFaults instr_524 = [] := by decide +kernel
theorem instr_524_omitted_sec : internalOmittedSectionFaults instr_524 = [] := by decide +kernel
theorem instr_524_missing_sub : internalMissingSubFaults instr_524 = [] := by decide +kernel
theorem instr_524_omitted_sub : internalOmittedSubFaults instr_524 = [] := by decide +kernel
theorem instr_524_external : externalFaults statuteIndex statuteIndexTree instr_524 = [] := by decide +kernel
theorem instr_524_defrefs : defRefFaults instr_524 = [] := by decide +kernel
theorem instr_524_dup_secs : duplicateSectionKeys instr_524 = [] := by decide +kernel
theorem instr_524_dup_subs : duplicateSubPaths instr_524 = [] := by decide +kernel
theorem instr_524_body_gaps : bodySectionGaps instr_524 = [] := by decide +kernel

-- ACT-LII-2023: National Logistics Corporation Act, 2023
def instr_525_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Corporation", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Director General", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Infrastructure Development", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:Logistics", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Logistics Management", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Multimodal", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:OIC", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:Regulations", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:Rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/j", .inForce⟩, ⟨"4/k", .inForce⟩, ⟨"4/l", .inForce⟩, ⟨"4/m", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩]
def instr_525_defs : List String :=
  ["Board", "Chairperson", "Corporation", "Director General", "Fund", "Infrastructure Development", "Logistics", "Logistics Management", "Member", "Multimodal", "OIC", "Prescribed", "Regulations", "Rules"]
def instr_525_internalRefs : List InternalRef :=
  [⟨"body:2", "6", "", 5, 21, "body"⟩, ⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:2", "11", "", 10, 7, "body"⟩, ⟨"body:2", "13", "", 12, 2, "body"⟩, ⟨"body:9", "8", "", 7, 5, "body"⟩, ⟨"body:19", "15", "", 14, 1, "body"⟩, ⟨"body:19", "16", "", 15, 0, "body"⟩, ⟨"body:19", "17", "", 16, 0, "body"⟩]
def instr_525_externalRefs : List (String × String × Nat) :=
  [("body:13", "ORD-X-1961", 775), ("body:24", "ACT-LXXI-1973", 151), ("body:24", "ACT-X-2012", 273), ("body:24", "ACT-XIV-1976", 345), ("body:29", "ACT-X-2012", 273)]
def instr_525_defRefs : List (String × String × Nat) :=
  []
def instr_525 : Instr :=
  { code := "ACT-LII-2023",
    title := "National Logistics Corporation Act, 2023",
    year := 2023,
    sections := instr_525_sections,
    defs := instr_525_defs,
    internalRefs := instr_525_internalRefs,
    externalRefs := instr_525_externalRefs,
    defRefs := instr_525_defRefs }
theorem instr_525_missing_sec : internalMissingSectionFaults instr_525 = [] := by decide +kernel
theorem instr_525_omitted_sec : internalOmittedSectionFaults instr_525 = [] := by decide +kernel
theorem instr_525_missing_sub : internalMissingSubFaults instr_525 = [] := by decide +kernel
theorem instr_525_omitted_sub : internalOmittedSubFaults instr_525 = [] := by decide +kernel
theorem instr_525_external : externalFaults statuteIndex statuteIndexTree instr_525 = [] := by decide +kernel
theorem instr_525_defrefs : defRefFaults instr_525 = [] := by decide +kernel
theorem instr_525_dup_secs : duplicateSectionKeys instr_525 = [] := by decide +kernel
theorem instr_525_dup_subs : duplicateSubPaths instr_525 = [] := by decide +kernel
theorem instr_525_body_gaps : bodySectionGaps instr_525 = [] := by decide +kernel

-- ACT-XIX-2022: National Metrology Institute of Pakistan Act, 2022
def instr_526_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:APMP", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:BIPM", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:calibration", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:chemical standards", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:Director-General", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Executive Committee", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:General Conference of Weights and Measures", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:inter-laboratory comparison", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:IPO-Pakistan", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:IP assets", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:ISO", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:ISO/IEC 17025", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:metrology", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:metrological traceability", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:OIML", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:PCSIR", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:physical standards", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:PNAC", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:primary standards", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:PSQCA", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:quality", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"def:quality assurance", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"def:quality control", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"def:reference standard", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"def:RMO", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"xxxv", .inForce⟩, ⟨"def:secondary standards", .inForce⟩, ⟨"xxxvi", .inForce⟩, ⟨"def:services", .inForce⟩, ⟨"xxxvii", .inForce⟩, ⟨"def:SI", .inForce⟩, ⟨"xxxviii", .inForce⟩, ⟨"def:standards", .inForce⟩, ⟨"xxxix", .inForce⟩, ⟨"def:testing", .inForce⟩, ⟨"xl", .inForce⟩, ⟨"def:training", .inForce⟩, ⟨"xli", .inForce⟩, ⟨"def:TDAP", .inForce⟩, ⟨"xlii", .inForce⟩, ⟨"def:Technical Advisory Committee", .inForce⟩, ⟨"xliii", .inForce⟩, ⟨"def:units of measurement", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩, ⟨"21", .inForce⟩, ⟨"22", .inForce⟩, ⟨"23", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩]
def instr_526_sections_1 : List Section :=
  [⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩]
def instr_526_sections : List Section :=
  instr_526_sections_0 ++ (instr_526_sections_1)
def instr_526_defs : List String :=
  ["APMP", "BIPM", "Board", "calibration", "Chairman", "chemical standards", "Director-General", "Executive Committee", "Government", "General Conference of Weights and Measures", "Institute", "inter-laboratory comparison", "IPO-Pakistan", "IP assets", "ISO", "ISO/IEC 17025", "member", "metrology", "metrological traceability", "OIML", "PCSIR", "physical standards", "PNAC", "prescribed", "primary standards", "PSQCA", "quality", "quality assurance", "quality control", "reference standard", "regulations", "RMO", "rules", "secondary standards", "services", "SI", "standards", "testing", "training", "TDAP", "Technical Advisory Committee", "units of measurement"]
def instr_526_internalRefs : List InternalRef :=
  [⟨"body:12", "12", "2", 11, 1, "body"⟩, ⟨"body:13", "8", "1/f", 7, 6, "body"⟩, ⟨"body:26", "26", "2/e", 25, 6, "body"⟩]
def instr_526_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-VI-1996", 203), ("body:26", "ACT-V-1967", 174)]
def instr_526_defRefs : List (String × String × Nat) :=
  []
def instr_526 : Instr :=
  { code := "ACT-XIX-2022",
    title := "National Metrology Institute of Pakistan Act, 2022",
    year := 2022,
    sections := instr_526_sections,
    defs := instr_526_defs,
    internalRefs := instr_526_internalRefs,
    externalRefs := instr_526_externalRefs,
    defRefs := instr_526_defRefs }
theorem instr_526_missing_sec : internalMissingSectionFaults instr_526 = [] := by decide +kernel
theorem instr_526_omitted_sec : internalOmittedSectionFaults instr_526 = [] := by decide +kernel
theorem instr_526_missing_sub : internalMissingSubFaults instr_526 = [] := by decide +kernel
theorem instr_526_omitted_sub : internalOmittedSubFaults instr_526 = [] := by decide +kernel
theorem instr_526_external : externalFaults statuteIndex statuteIndexTree instr_526 = [] := by decide +kernel
theorem instr_526_defrefs : defRefFaults instr_526 = [] := by decide +kernel
theorem instr_526_dup_secs : duplicateSectionKeys instr_526 = [] := by decide +kernel
def instr_526_dup_subs_expected_0 : List (String × String) := [("body:2", "xviii"), ("body:4", "1/i"), ("body:4", "1/ii"), ("body:4", "1/iii"), ("body:4", "1/iv"), ("body:4", "1/v"), ("body:4", "1/vi"), ("body:4", "1/vii"), ("body:4", "1/i"), ("body:4", "1/ii"), ("body:4", "1/iii"), ("body:4", "1/i"), ("body:4", "1/ii"), ("body:4", "1/i"), ("body:4", "1/ii"), ("body:4", "1/iii"), ("body:4", "1/iv"), ("body:4", "1/v")]
theorem instr_526_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_526_sections_0, [], [], [], []⟩ = instr_526_dup_subs_expected_0 := by decide +kernel
def instr_526_dup_subs_expected_1 : List (String × String) := []
theorem instr_526_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_526_sections_1, [], [], [], []⟩ = instr_526_dup_subs_expected_1 := by decide +kernel
theorem instr_526_dup_subs : duplicateSubPaths instr_526 = instr_526_dup_subs_expected_0 ++ (instr_526_dup_subs_expected_1) := ((splitDupSub instr_526_sections_0 (instr_526_sections_1)).trans (appEq instr_526_dup_subs_0 instr_526_dup_subs_1))
theorem instr_526_body_gaps : bodySectionGaps instr_526 = [] := by decide +kernel

-- ACT-XIV-1972: National Press Trust (Appointment of Chairman) Act, 1972
def instr_527_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:National Press Trust", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Trust Deed", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩]
def instr_527_defs : List String :=
  ["National Press Trust", "Trust Deed"]
def instr_527_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1", 3, 0, "body"⟩]
def instr_527_externalRefs : List (String × String × Nat) :=
  []
def instr_527_defRefs : List (String × String × Nat) :=
  []
def instr_527 : Instr :=
  { code := "ACT-XIV-1972",
    title := "National Press Trust (Appointment of Chairman) Act, 1972",
    year := 1972,
    sections := instr_527_sections,
    defs := instr_527_defs,
    internalRefs := instr_527_internalRefs,
    externalRefs := instr_527_externalRefs,
    defRefs := instr_527_defRefs }
theorem instr_527_missing_sec : internalMissingSectionFaults instr_527 = [] := by decide +kernel
theorem instr_527_omitted_sec : internalOmittedSectionFaults instr_527 = [] := by decide +kernel
theorem instr_527_missing_sub : internalMissingSubFaults instr_527 = [] := by decide +kernel
theorem instr_527_omitted_sub : internalOmittedSubFaults instr_527 = [] := by decide +kernel
theorem instr_527_external : externalFaults statuteIndex statuteIndexTree instr_527 = [] := by decide +kernel
theorem instr_527_defrefs : defRefFaults instr_527 = [] := by decide +kernel
theorem instr_527_dup_secs : duplicateSectionKeys instr_527 = [] := by decide +kernel
theorem instr_527_dup_subs : duplicateSubPaths instr_527 = [] := by decide +kernel
theorem instr_527_body_gaps : bodySectionGaps instr_527 = [] := by decide +kernel

-- ACT-XV-2022: National Rahmatul-Lil-Aalameen Wa Khatamun Nabiyyin Authority Act, 2022
def instr_528_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Advisory Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Director General", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:staff", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩, ⟨"u", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩]
def instr_528_defs : List String :=
  ["Authority", "Advisory Board", "Chairperson", "Director General", "Government", "member", "prescribed", "regulations", "rules", "staff"]
def instr_528_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 4, "body"⟩, ⟨"body:3", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "4", 5, 3, "body"⟩, ⟨"body:11", "9", "", 8, 11, "body"⟩]
def instr_528_externalRefs : List (String × String × Nat) :=
  [("body:13", "ACT-XLV-1860", 399), ("body:16", "the Constitution", 962)]
def instr_528_defRefs : List (String × String × Nat) :=
  []
def instr_528 : Instr :=
  { code := "ACT-XV-2022",
    title := "National Rahmatul-Lil-Aalameen Wa Khatamun Nabiyyin Authority Act, 2022",
    year := 2022,
    sections := instr_528_sections,
    defs := instr_528_defs,
    internalRefs := instr_528_internalRefs,
    externalRefs := instr_528_externalRefs,
    defRefs := instr_528_defRefs }
theorem instr_528_missing_sec : internalMissingSectionFaults instr_528 = [] := by decide +kernel
theorem instr_528_omitted_sec : internalOmittedSectionFaults instr_528 = [] := by decide +kernel
theorem instr_528_missing_sub : internalMissingSubFaults instr_528 = [] := by decide +kernel
theorem instr_528_omitted_sub : internalOmittedSubFaults instr_528 = [] := by decide +kernel
theorem instr_528_external : externalFaults statuteIndex statuteIndexTree instr_528 = [("body:16", "the Constitution")] := by decide +kernel
theorem instr_528_defrefs : defRefFaults instr_528 = [] := by decide +kernel
theorem instr_528_dup_secs : duplicateSectionKeys instr_528 = [] := by decide +kernel
theorem instr_528_dup_subs : duplicateSubPaths instr_528 = [] := by decide +kernel
theorem instr_528_body_gaps : bodySectionGaps instr_528 = [] := by decide +kernel

-- ORD-XCIX-2002: National School of Public Policy Ordinance, 2002
def instr_529_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"def:directing staff", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Rector", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:School", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/ea", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "16A", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/ca", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩]
def instr_529_defs : List String :=
  ["Board", "directing staff", "member", "prescribed", "Rector", "School"]
def instr_529_internalRefs : List InternalRef :=
  [⟨"body:2", "11", "2", 10, 1, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "5", "1", 4, 0, "body"⟩, ⟨"body:12", "7", "e", 6, 4, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:18", "17", "", 17, 8, "body"⟩]
def instr_529_externalRefs : List (String × String × Nat) :=
  [("body:19", "National School of Public Policy (Amendment) Ordinance, 2016", 962)]
def instr_529_defRefs : List (String × String × Nat) :=
  []
def instr_529 : Instr :=
  { code := "ORD-XCIX-2002",
    title := "National School of Public Policy Ordinance, 2002",
    year := 2002,
    sections := instr_529_sections,
    defs := instr_529_defs,
    internalRefs := instr_529_internalRefs,
    externalRefs := instr_529_externalRefs,
    defRefs := instr_529_defRefs }
theorem instr_529_missing_sec : internalMissingSectionFaults instr_529 = [] := by decide +kernel
theorem instr_529_omitted_sec : internalOmittedSectionFaults instr_529 = [] := by decide +kernel
theorem instr_529_missing_sub : internalMissingSubFaults instr_529 = [] := by decide +kernel
theorem instr_529_omitted_sub : internalOmittedSubFaults instr_529 = [] := by decide +kernel
theorem instr_529_external : externalFaults statuteIndex statuteIndexTree instr_529 = [("body:19", "National School of Public Policy (Amendment) Ordinance, 2016")] := by decide +kernel
theorem instr_529_defrefs : defRefFaults instr_529 = [] := by decide +kernel
theorem instr_529_dup_secs : duplicateSectionKeys instr_529 = [] := by decide +kernel
theorem instr_529_dup_subs : duplicateSubPaths instr_529 = [] := by decide +kernel
theorem instr_529_body_gaps : bodySectionGaps instr_529 = [] := by decide +kernel

-- ACT-I-2004: National Security Council Act, 2004
def instr_530_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:President", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩]
def instr_530_defs : List String :=
  ["Chairman", "Council", "Government", "President", "Rules"]
def instr_530_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩]
def instr_530_externalRefs : List (String × String × Nat) :=
  [("body:9", "National Security Council Order, 2001", 962)]
def instr_530_defRefs : List (String × String × Nat) :=
  []
def instr_530 : Instr :=
  { code := "ACT-I-2004",
    title := "National Security Council Act, 2004",
    year := 2004,
    sections := instr_530_sections,
    defs := instr_530_defs,
    internalRefs := instr_530_internalRefs,
    externalRefs := instr_530_externalRefs,
    defRefs := instr_530_defRefs }
theorem instr_530_missing_sec : internalMissingSectionFaults instr_530 = [] := by decide +kernel
theorem instr_530_omitted_sec : internalOmittedSectionFaults instr_530 = [] := by decide +kernel
theorem instr_530_missing_sub : internalMissingSubFaults instr_530 = [] := by decide +kernel
theorem instr_530_omitted_sub : internalOmittedSubFaults instr_530 = [] := by decide +kernel
theorem instr_530_external : externalFaults statuteIndex statuteIndexTree instr_530 = [("body:9", "National Security Council Order, 2001")] := by decide +kernel
theorem instr_530_defrefs : defRefFaults instr_530 = [] := by decide +kernel
theorem instr_530_dup_secs : duplicateSectionKeys instr_530 = [] := by decide +kernel
theorem instr_530_dup_subs : duplicateSubPaths instr_530 = [] := by decide +kernel
theorem instr_530_body_gaps : bodySectionGaps instr_530 = [] := by decide +kernel

end PkLaw.Gen
