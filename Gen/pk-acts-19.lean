-- shard-weight: 78825 heavy=false
-- Generated shard pk-acts-19 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-VIII-2018, ORD-XXXIII-1980, ACT-XII-2015, ORD-CXXIV-2002, ORD-IX-1980, ORD-XXIII-2000, ACT-XVII-2015, ORD-XVIII-2000, ACT-XV-2023, ACT-XX-1997, ACT-VI-2018, ACT-XV-2011, ORD-XVIII-2001, ORD-I-1967, ORD-I-2000, ACT-VII-1926, ACT-VII-1923, ACT-V-2020, ACT-XXVI-1881, ORD-I-1983, ACT-XIX-2025-2, ACT-LVIII-1973, ORD-XI-1971, ACT-XIII-2012, ACT-XXI-2026, ORD-LVIII-2000, ACT-XIII-1915, ORD-XIX-1961, ACT-X-1873, ACT-XVI-1881, ACT-XIV-2025, ORD-VIII-1979, ORD-VII-1979, ORD-VI-1979, ORD-IX-1984, ACT-XIX-1923, ACT-II-1913, ORD-XXVIII-2001, ORD-V-2026, ORD-XVII-2002, ACT-IX-1946, ACT-XV-1977, ACT-XVI-2021, ACT-XLVII-1950, ORD-XII-1948, ACT-IV-2013, ORD-XXVIII-2000, ORD-XXXVIII-1981, ACT-VI-1953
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

-- ACT-VIII-2018: National Skills University Islamabad Act, 2018
def instr_531_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:affiliated college", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Campus", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:chairperson", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:college", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:employees", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:faculty", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:Pro-Chancellor", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:Review Committee", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:Representation Committee", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:Senate", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:Teachers", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"def:University Teacher", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"xxxii", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩]
def instr_531_sections_1 : List Section :=
  [⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/m/i", .inForce⟩, ⟨"2/m/ii", .inForce⟩, ⟨"2/m/iii", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩]⟩]
def instr_531_sections_2 : List Section :=
  [⟨"sch1", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch1", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"sch1", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch1", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩]
def instr_531_sections : List Section :=
  instr_531_sections_0 ++ (instr_531_sections_1 ++ (instr_531_sections_2))
def instr_531_defs : List String :=
  ["Academic Council", "affiliated college", "Authority", "Campus", "chairperson", "Chancellor", "college", "Commission", "Dean", "Department", "Director", "employees", "faculty", "Government", "Institute", "prescribed", "Pro-Chancellor", "Principal", "Review Committee", "Representation Committee", "Schedule", "Search Committee", "Senate", "Rules", "Syndicate", "Teachers", "University", "University Teacher", "Vice-Chancellor"]
def instr_531_internalRefs : List InternalRef :=
  [⟨"body:2", "8", "", 7, 9, "body"⟩, ⟨"body:2", "12", "", 11, 7, "body"⟩, ⟨"body:3", "3", "9", 2, 15, "body"⟩, ⟨"body:8", "12", "2", 11, 1, "body"⟩, ⟨"body:8", "17", "", 16, 20, "body"⟩, ⟨"body:9", "8", "6", 7, 5, "body"⟩, ⟨"body:17", "17", "1/t", 16, 20, "body"⟩, ⟨"body:17", "17", "1/g", 16, 8, "body"⟩, ⟨"body:17", "17", "1/h", 16, 9, "body"⟩, ⟨"body:18", "25", "", 24, 19, "body"⟩, ⟨"body:18", "26", "", 25, 13, "body"⟩, ⟨"body:25", "25", "1/a", 24, 1, "body"⟩, ⟨"body:25", "25", "1/l", 24, 12, "body"⟩, ⟨"body:26", "6", "1", 5, 0, "body"⟩, ⟨"body:26", "26", "3/i/g", 25, 13, "body"⟩, ⟨"body:26", "26", "3/i/i", 25, 13, "body"⟩, ⟨"body:39", "25", "", 24, 19, "body"⟩, ⟨"body:39", "26", "", 25, 13, "body"⟩, ⟨"body:39", "16", "3", 15, 14, "body"⟩, ⟨"sch1:8", "3", "8", 2, 14, "body"⟩, ⟨"sch1:8", "3", "9", 2, 15, "body"⟩, ⟨"sch1:8", "3", "10", 2, 16, "body"⟩]
def instr_531_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:3", "ORD-LIII-2002", 717), ("body:21", "ACT-II-1882", 23), ("body:33", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:34", "ACT-XIX-1925", 359)]
def instr_531_defRefs : List (String × String × Nat) :=
  []
def instr_531 : Instr :=
  { code := "ACT-VIII-2018",
    title := "National Skills University Islamabad Act, 2018",
    year := 2018,
    sections := instr_531_sections,
    defs := instr_531_defs,
    internalRefs := instr_531_internalRefs,
    externalRefs := instr_531_externalRefs,
    defRefs := instr_531_defRefs }
theorem instr_531_missing_sec : internalMissingSectionFaults instr_531 = [] := by decide +kernel
theorem instr_531_omitted_sec : internalOmittedSectionFaults instr_531 = [] := by decide +kernel
theorem instr_531_missing_sub : internalMissingSubFaults instr_531 = [("body:17", "17", "1/t"), ("body:26", "26", "3/i/g"), ("body:26", "26", "3/i/i"), ("body:39", "16", "3")] := by decide +kernel
theorem instr_531_omitted_sub : internalOmittedSubFaults instr_531 = [] := by decide +kernel
theorem instr_531_external : externalFaults statuteIndex statuteIndexTree instr_531 = [("body:33", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_531_defrefs : defRefFaults instr_531 = [] := by decide +kernel
theorem instr_531_dup_secs : duplicateSectionKeys instr_531 = [] := by decide +kernel
def instr_531_dup_subs_expected_0 : List (String × String) := []
theorem instr_531_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_531_sections_0, [], [], [], []⟩ = instr_531_dup_subs_expected_0 := by decide +kernel
def instr_531_dup_subs_expected_1 : List (String × String) := []
theorem instr_531_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_531_sections_1, [], [], [], []⟩ = instr_531_dup_subs_expected_1 := by decide +kernel
def instr_531_dup_subs_expected_2 : List (String × String) := []
theorem instr_531_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_531_sections_2, [], [], [], []⟩ = instr_531_dup_subs_expected_2 := by decide +kernel
theorem instr_531_dup_subs : duplicateSubPaths instr_531 = instr_531_dup_subs_expected_0 ++ (instr_531_dup_subs_expected_1 ++ (instr_531_dup_subs_expected_2)) := ((splitDupSub instr_531_sections_0 (instr_531_sections_1 ++ (instr_531_sections_2))).trans (appEq instr_531_dup_subs_0 ((splitDupSub instr_531_sections_1 (instr_531_sections_2)).trans (appEq instr_531_dup_subs_1 instr_531_dup_subs_2))))
theorem instr_531_body_gaps : bodySectionGaps instr_531 = [] := by decide +kernel

-- ORD-XXXIII-1980: National Sports Trust (Repeal) Ordinance, 1980
def instr_532_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_532_defs : List String :=
  []
def instr_532_internalRefs : List InternalRef :=
  [⟨"body:2", "2", "2", 1, 1, "body"⟩]
def instr_532_externalRefs : List (String × String × Nat) :=
  [("body:2", "National Sports Trust Act, 1972", 962), ("body:2", "ORD-XVI-1962", 837)]
def instr_532_defRefs : List (String × String × Nat) :=
  []
def instr_532 : Instr :=
  { code := "ORD-XXXIII-1980",
    title := "National Sports Trust (Repeal) Ordinance, 1980",
    year := 1980,
    sections := instr_532_sections,
    defs := instr_532_defs,
    internalRefs := instr_532_internalRefs,
    externalRefs := instr_532_externalRefs,
    defRefs := instr_532_defRefs }
theorem instr_532_missing_sec : internalMissingSectionFaults instr_532 = [] := by decide +kernel
theorem instr_532_omitted_sec : internalOmittedSectionFaults instr_532 = [] := by decide +kernel
theorem instr_532_missing_sub : internalMissingSubFaults instr_532 = [] := by decide +kernel
theorem instr_532_omitted_sub : internalOmittedSubFaults instr_532 = [] := by decide +kernel
theorem instr_532_external : externalFaults statuteIndex statuteIndexTree instr_532 = [("body:2", "National Sports Trust Act, 1972")] := by decide +kernel
theorem instr_532_defrefs : defRefFaults instr_532 = [] := by decide +kernel
theorem instr_532_dup_secs : duplicateSectionKeys instr_532 = [] := by decide +kernel
theorem instr_532_dup_subs : duplicateSubPaths instr_532 = [] := by decide +kernel
theorem instr_532_body_gaps : bodySectionGaps instr_532 = [] := by decide +kernel

-- ACT-XII-2015: National Tariff Commission Act, 2015
def instr_533_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Interested party", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Repealed Act", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Trade Remedy Laws", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩]
def instr_533_defs : List String :=
  ["Commission", "Interested party", "Member", "prescribed", "Repealed Act", "Trade Remedy Laws"]
def instr_533_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:17", "8", "", 7, 13, "body"⟩, ⟨"body:17", "17", "3", 16, 2, "body"⟩, ⟨"body:23", "23", "1", 22, 0, "body"⟩, ⟨"body:24", "24", "2", 23, 1, "body"⟩, ⟨"body:24", "24", "7", 23, 8, "body"⟩, ⟨"body:24", "24", "8", 23, 9, "body"⟩, ⟨"body:24", "24", "7", 23, 8, "body"⟩, ⟨"body:29", "28", "", 27, 0, "body"⟩]
def instr_533_externalRefs : List (String × String × Nat) :=
  [("body:2", "National Tariff Commission Act, 1990", 962), ("body:11", "ACT-V-1908", 165), ("body:17", "ACT-XLV-1860", 399), ("body:22", "ACT-V-1898", 164), ("body:28", "National Tariff Commission Act, 1990", 962)]
def instr_533_defRefs : List (String × String × Nat) :=
  []
def instr_533 : Instr :=
  { code := "ACT-XII-2015",
    title := "National Tariff Commission Act, 2015",
    year := 2015,
    sections := instr_533_sections,
    defs := instr_533_defs,
    internalRefs := instr_533_internalRefs,
    externalRefs := instr_533_externalRefs,
    defRefs := instr_533_defRefs }
theorem instr_533_missing_sec : internalMissingSectionFaults instr_533 = [] := by decide +kernel
theorem instr_533_omitted_sec : internalOmittedSectionFaults instr_533 = [] := by decide +kernel
theorem instr_533_missing_sub : internalMissingSubFaults instr_533 = [] := by decide +kernel
theorem instr_533_omitted_sub : internalOmittedSubFaults instr_533 = [] := by decide +kernel
theorem instr_533_external : externalFaults statuteIndex statuteIndexTree instr_533 = [("body:2", "National Tariff Commission Act, 1990"), ("body:28", "National Tariff Commission Act, 1990")] := by decide +kernel
theorem instr_533_defrefs : defRefFaults instr_533 = [] := by decide +kernel
theorem instr_533_dup_secs : duplicateSectionKeys instr_533 = [] := by decide +kernel
theorem instr_533_dup_subs : duplicateSubPaths instr_533 = [("body:20", "1")] := by decide +kernel
theorem instr_533_body_gaps : bodySectionGaps instr_533 = [] := by decide +kernel

-- ORD-CXXIV-2002: National Textile University Ordinance, 2002
def instr_534_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:College", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Director of Examination and Academics", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Director Finance", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Pro-Chancellor", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Rector", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:statures", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:University", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"4/i", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩, ⟨"6/f", .inForce⟩, ⟨"6/g", .inForce⟩, ⟨"6/h", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"6/j", .inForce⟩, ⟨"6/k", .inForce⟩, ⟨"6/l", .inForce⟩, ⟨"6/m", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_534_defs : List String :=
  ["Academic Council", "Board", "Chancellor", "College", "Commission", "Committee", "Dean", "Director of Examination and Academics", "Director Finance", "Institute", "prescribed", "Pro-Chancellor", "Rector", "Registrar", "regulations", "Rules", "statures", "University"]
def instr_534_internalRefs : List InternalRef :=
  [⟨"body:2", "14", "", 13, 7, "body"⟩, ⟨"body:2", "11", "", 10, 30, "body"⟩, ⟨"body:2", "8", "", 7, 13, "body"⟩, ⟨"body:2", "19", "", 18, 7, "body"⟩, ⟨"body:3", "4", "2/v", 3, 24, "body"⟩, ⟨"body:4", "4", "2/v", 3, 24, "body"⟩, ⟨"body:4", "4", "3", 3, 25, "body"⟩, ⟨"body:8", "4", "4", 3, 26, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩]
def instr_534_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:3", "National College of Textile Engineering (Governing Body and Cess) Order, 1983", 962), ("body:18", "ACT-XIX-1925", 359)]
def instr_534_defRefs : List (String × String × Nat) :=
  []
def instr_534 : Instr :=
  { code := "ORD-CXXIV-2002",
    title := "National Textile University Ordinance, 2002",
    year := 2002,
    sections := instr_534_sections,
    defs := instr_534_defs,
    internalRefs := instr_534_internalRefs,
    externalRefs := instr_534_externalRefs,
    defRefs := instr_534_defRefs }
theorem instr_534_missing_sec : internalMissingSectionFaults instr_534 = [] := by decide +kernel
theorem instr_534_omitted_sec : internalOmittedSectionFaults instr_534 = [] := by decide +kernel
theorem instr_534_missing_sub : internalMissingSubFaults instr_534 = [] := by decide +kernel
theorem instr_534_omitted_sub : internalOmittedSubFaults instr_534 = [] := by decide +kernel
theorem instr_534_external : externalFaults statuteIndex statuteIndexTree instr_534 = [("body:3", "National College of Textile Engineering (Governing Body and Cess) Order, 1983")] := by decide +kernel
theorem instr_534_defrefs : defRefFaults instr_534 = [] := by decide +kernel
theorem instr_534_dup_secs : duplicateSectionKeys instr_534 = [] := by decide +kernel
theorem instr_534_dup_subs : duplicateSubPaths instr_534 = [("body:4", "2")] := by decide +kernel
theorem instr_534_body_gaps : bodySectionGaps instr_534 = [] := by decide +kernel

-- ORD-IX-1980: National Training Ordinance, 1980
def instr_535_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:establishment", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:industry", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:institution", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:National Board", .inForce⟩, ⟨"da", .inForce⟩, ⟨"def:National Trade Testing Board", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Provincial Board", .inForce⟩, ⟨"fa", .inForce⟩, ⟨"def:Provincial Trade Testing Board", .inForce⟩, ⟨"fb", .inForce⟩, ⟨"def:Skill Development Council", .inForce⟩, ⟨"fc", .inForce⟩, ⟨"def:Technical Education and Vocational Training Authority", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Vocational Training", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/k", .inForce⟩, ⟨"3/l", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"1/xii", .inForce⟩, ⟨"1/xiii", .inForce⟩, ⟨"1/xiiia", .inForce⟩, ⟨"1/xiiib", .inForce⟩, ⟨"1/xiiib/xiiic", .inForce⟩, ⟨"1/xiv", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩]
def instr_535_defs : List String :=
  ["establishment", "industry", "institution", "National Board", "National Trade Testing Board", "Prescribed", "Provincial Board", "Provincial Trade Testing Board", "Skill Development Council", "Technical Education and Vocational Training Authority", "Vocational Training"]
def instr_535_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 16, "body"⟩, ⟨"body:2", "4", "2", 3, 18, "body"⟩, ⟨"body:2", "5", "2", 4, 10, "body"⟩, ⟨"body:2", "4", "2", 3, 18, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "2", 7, 1, "body"⟩]
def instr_535_externalRefs : List (String × String × Nat) :=
  [("body:10", "ACT-XLV-1860", 399)]
def instr_535_defRefs : List (String × String × Nat) :=
  []
def instr_535 : Instr :=
  { code := "ORD-IX-1980",
    title := "National Training Ordinance, 1980",
    year := 1980,
    sections := instr_535_sections,
    defs := instr_535_defs,
    internalRefs := instr_535_internalRefs,
    externalRefs := instr_535_externalRefs,
    defRefs := instr_535_defRefs }
theorem instr_535_missing_sec : internalMissingSectionFaults instr_535 = [] := by decide +kernel
theorem instr_535_omitted_sec : internalOmittedSectionFaults instr_535 = [] := by decide +kernel
theorem instr_535_missing_sub : internalMissingSubFaults instr_535 = [] := by decide +kernel
theorem instr_535_omitted_sub : internalOmittedSubFaults instr_535 = [] := by decide +kernel
theorem instr_535_external : externalFaults statuteIndex statuteIndexTree instr_535 = [] := by decide +kernel
theorem instr_535_defrefs : defRefFaults instr_535 = [] := by decide +kernel
theorem instr_535_dup_secs : duplicateSectionKeys instr_535 = [] := by decide +kernel
theorem instr_535_dup_subs : duplicateSubPaths instr_535 = [] := by decide +kernel
theorem instr_535_body_gaps : bodySectionGaps instr_535 = [] := by decide +kernel

-- ORD-XXIII-2000: National University of Computer and Emerging Sciences Ordinance, 2000
def instr_536_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Board of Trustees", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Foundation", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Head", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Patron", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Rector", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Regulations and Rules", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:teachers", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:teaching department", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:University", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_536_sections_1 : List Section :=
  [⟨"sch1", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"sch1", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch1", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩]
def instr_536_sections : List Section :=
  instr_536_sections_0 ++ (instr_536_sections_1)
def instr_536_defs : List String :=
  ["Academic Council", "Authority", "Board", "Board of Trustees", "Chancellor", "Dean", "Faculty", "Foundation", "Head", "Patron", "prescribed", "Rector", "Registrar", "Regulations and Rules", "teachers", "teaching department", "University"]
def instr_536_internalRefs : List InternalRef :=
  [⟨"body:2", "7", "", 6, 7, "body"⟩, ⟨"body:23", "23", "2", 22, 5, "body"⟩]
def instr_536_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXI-1860", 494)]
def instr_536_defRefs : List (String × String × Nat) :=
  []
def instr_536 : Instr :=
  { code := "ORD-XXIII-2000",
    title := "National University of Computer and Emerging Sciences Ordinance, 2000",
    year := 2000,
    sections := instr_536_sections,
    defs := instr_536_defs,
    internalRefs := instr_536_internalRefs,
    externalRefs := instr_536_externalRefs,
    defRefs := instr_536_defRefs }
theorem instr_536_missing_sec : internalMissingSectionFaults instr_536 = [] := by decide +kernel
theorem instr_536_omitted_sec : internalOmittedSectionFaults instr_536 = [] := by decide +kernel
theorem instr_536_missing_sub : internalMissingSubFaults instr_536 = [] := by decide +kernel
theorem instr_536_omitted_sub : internalOmittedSubFaults instr_536 = [] := by decide +kernel
theorem instr_536_external : externalFaults statuteIndex statuteIndexTree instr_536 = [] := by decide +kernel
theorem instr_536_defrefs : defRefFaults instr_536 = [] := by decide +kernel
theorem instr_536_dup_secs : duplicateSectionKeys instr_536 = [] := by decide +kernel
def instr_536_dup_subs_expected_0 : List (String × String) := []
theorem instr_536_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_536_sections_0, [], [], [], []⟩ = instr_536_dup_subs_expected_0 := by decide +kernel
def instr_536_dup_subs_expected_1 : List (String × String) := []
theorem instr_536_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_536_sections_1, [], [], [], []⟩ = instr_536_dup_subs_expected_1 := by decide +kernel
theorem instr_536_dup_subs : duplicateSubPaths instr_536 = instr_536_dup_subs_expected_0 ++ (instr_536_dup_subs_expected_1) := ((splitDupSub instr_536_sections_0 (instr_536_sections_1)).trans (appEq instr_536_dup_subs_0 instr_536_dup_subs_1))
theorem instr_536_body_gaps : bodySectionGaps instr_536 = [] := by decide +kernel

-- ACT-XVII-2015: National University of Medical Sciences Act, 2015
def instr_537_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Affiliated College", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Board of Governors", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Campus", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:College", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:Constituent College", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Controller of Examinations", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:Commandant", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:Director General", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:Pro-Vice Chancellor", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:Regulation", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:Representation Committees", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:Teachers", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"def:University Hospitals or Institutes", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/xiv", .inForce⟩, ⟨"2/xv", .inForce⟩, ⟨"2/xvi", .inForce⟩, ⟨"2/xvii", .inForce⟩, ⟨"2/xviii", .inForce⟩, ⟨"2/xix", .inForce⟩, ⟨"2/xx", .inForce⟩, ⟨"2/xxi", .inForce⟩, ⟨"2/xxii", .inForce⟩, ⟨"2/xxiii", .inForce⟩, ⟨"2/xxiv", .inForce⟩, ⟨"2/xxv", .inForce⟩, ⟨"2/xxvi", .inForce⟩, ⟨"2/xxvii", .inForce⟩, ⟨"2/xxviii", .inForce⟩, ⟨"2/xxix", .inForce⟩, ⟨"2/xxx", .inForce⟩, ⟨"2/xxxi", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/k", .inForce⟩, ⟨"3/l", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_537_sections_1 : List Section :=
  [⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/prov", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"13/a", .inForce⟩, ⟨"13/b", .inForce⟩, ⟨"13/c", .inForce⟩, ⟨"13/d", .inForce⟩, ⟨"13/e", .inForce⟩, ⟨"13/f", .inForce⟩, ⟨"13/g", .inForce⟩, ⟨"13/h", .inForce⟩, ⟨"13/i", .inForce⟩, ⟨"13/j", .inForce⟩, ⟨"13/k", .inForce⟩, ⟨"13/l", .inForce⟩, ⟨"13/m", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/xiv", .inForce⟩, ⟨"2/xv", .inForce⟩, ⟨"2/xvi", .inForce⟩, ⟨"2/xvii", .inForce⟩, ⟨"2/xviii", .inForce⟩, ⟨"2/xix", .inForce⟩, ⟨"2/xx", .inForce⟩, ⟨"2/xxi", .inForce⟩, ⟨"2/xxii", .inForce⟩, ⟨"2/xxiii", .inForce⟩, ⟨"2/xxiv", .inForce⟩, ⟨"2/xxv", .inForce⟩, ⟨"2/xxvi", .inForce⟩, ⟨"2/xxvii", .inForce⟩, ⟨"2/xxviii", .inForce⟩, ⟨"2/xxix", .inForce⟩, ⟨"2/xxx", .inForce⟩, ⟨"2/xxxi", .inForce⟩, ⟨"2/xxxii", .inForce⟩, ⟨"2/xxxiii", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_537_sections : List Section :=
  instr_537_sections_0 ++ (instr_537_sections_1)
def instr_537_defs : List String :=
  ["Affiliated College", "Authority", "Board of Governors", "Campus", "Chancellor", "College", "Commission", "Constituent College", "Controller of Examinations", "Commandant", "Dean", "Department", "Director", "Director General", "Faculty", "Government", "Institute", "prescribed", "Principal", "Pro-Vice Chancellor", "Registrar", "Regulation", "Representation Committees", "Search Committee", "Rules", "Syndicate", "Teachers", "University Hospitals or Institutes", "University", "Vice-Chancellor"]
def instr_537_internalRefs : List InternalRef :=
  [⟨"body:2", "16", "", 15, 7, "body"⟩, ⟨"body:2", "23", "", 22, 13, "body"⟩, ⟨"body:2", "11", "2", 10, 1, "body"⟩, ⟨"body:2", "10", "", 9, 23, "body"⟩, ⟨"body:8", "17", "", 16, 49, "body"⟩, ⟨"body:17", "23", "", 22, 13, "body"⟩, ⟨"body:17", "17", "1/i", 16, 9, "body"⟩, ⟨"body:17", "17", "1/j", 16, 10, "body"⟩, ⟨"body:17", "17", "1/k", 16, 11, "body"⟩, ⟨"body:17", "17", "1/l", 16, 12, "body"⟩, ⟨"body:17", "17", "1/m", 16, 14, "body"⟩, ⟨"body:17", "17", "1/n", 16, 15, "body"⟩, ⟨"body:17", "17", "1/o", 16, 16, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "1/o", 16, 16, "body"⟩, ⟨"body:21", "23", "", 22, 13, "body"⟩, ⟨"body:23", "17", "", 16, 49, "body"⟩, ⟨"body:23", "19", "", 18, 17, "body"⟩, ⟨"body:23", "21", "", 20, 17, "body"⟩]
def instr_537_externalRefs : List (String × String × Nat) :=
  [("body:2", "Higher Education Commission Act, 2002", 962), ("body:20", "ACT-II-1882", 23), ("body:28", "ACT-XIX-1925", 359)]
def instr_537_defRefs : List (String × String × Nat) :=
  []
def instr_537 : Instr :=
  { code := "ACT-XVII-2015",
    title := "National University of Medical Sciences Act, 2015",
    year := 2015,
    sections := instr_537_sections,
    defs := instr_537_defs,
    internalRefs := instr_537_internalRefs,
    externalRefs := instr_537_externalRefs,
    defRefs := instr_537_defRefs }
theorem instr_537_missing_sec : internalMissingSectionFaults instr_537 = [] := by decide +kernel
theorem instr_537_omitted_sec : internalOmittedSectionFaults instr_537 = [] := by decide +kernel
theorem instr_537_missing_sub : internalMissingSubFaults instr_537 = [] := by decide +kernel
theorem instr_537_omitted_sub : internalOmittedSubFaults instr_537 = [] := by decide +kernel
theorem instr_537_external : externalFaults statuteIndex statuteIndexTree instr_537 = [("body:2", "Higher Education Commission Act, 2002")] := by decide +kernel
theorem instr_537_defrefs : defRefFaults instr_537 = [] := by decide +kernel
theorem instr_537_dup_secs : duplicateSectionKeys instr_537 = [] := by decide +kernel
def instr_537_dup_subs_expected_0 : List (String × String) := [("body:10", "3")]
theorem instr_537_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_537_sections_0, [], [], [], []⟩ = instr_537_dup_subs_expected_0 := by decide +kernel
def instr_537_dup_subs_expected_1 : List (String × String) := [("body:17", "4"), ("body:17", "5"), ("body:17", "6")]
theorem instr_537_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_537_sections_1, [], [], [], []⟩ = instr_537_dup_subs_expected_1 := by decide +kernel
theorem instr_537_dup_subs : duplicateSubPaths instr_537 = instr_537_dup_subs_expected_0 ++ (instr_537_dup_subs_expected_1) := ((splitDupSub instr_537_sections_0 (instr_537_sections_1)).trans (appEq instr_537_dup_subs_0 instr_537_dup_subs_1))
theorem instr_537_body_gaps : bodySectionGaps instr_537 = [] := by decide +kernel

-- ORD-XVIII-2000: National University of Modern Languages Ordinance, 2000
def instr_538_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:College", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Constituent Colleges and Institutes", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Dean or Commandant", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Director of Examinations", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Director of Administration", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Director of Academics", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Director Finance", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Director-General", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Director of Technical and Library Facilities", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Pro-Chancellor", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Rector", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:University", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩, ⟨"6/f", .inForce⟩, ⟨"6/g", .inForce⟩, ⟨"6/h", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"6/j", .inForce⟩, ⟨"6/k", .inForce⟩, ⟨"6/l", .inForce⟩, ⟨"6/m", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/k", .inForce⟩, ⟨"3/l", .inForce⟩, ⟨"3/m", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_538_sections_1 : List Section :=
  [⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩]
def instr_538_sections : List Section :=
  instr_538_sections_0 ++ (instr_538_sections_1)
def instr_538_defs : List String :=
  ["Academic Council", "Board", "Chancellor", "College", "Committee", "Constituent Colleges and Institutes", "Dean or Commandant", "Director of Examinations", "Director of Administration", "Director of Academics", "Director Finance", "Director-General", "Director of Technical and Library Facilities", "Institute", "Prescribed", "Pro-Chancellor", "Rector", "Registrar", "University"]
def instr_538_internalRefs : List InternalRef :=
  [⟨"body:2", "16", "", 15, 10, "body"⟩, ⟨"body:2", "13", "", 12, 33, "body"⟩, ⟨"body:2", "15", "", 14, 28, "body"⟩, ⟨"body:2", "8", "", 7, 3, "body"⟩, ⟨"body:2", "10", "", 9, 12, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "3", 8, 6, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:37", "37", "2/c", 36, 4, "body"⟩]
def instr_538_externalRefs : List (String × String × Nat) :=
  [("body:26", "ACT-XIX-1925", 359)]
def instr_538_defRefs : List (String × String × Nat) :=
  []
def instr_538 : Instr :=
  { code := "ORD-XVIII-2000",
    title := "National University of Modern Languages Ordinance, 2000",
    year := 2000,
    sections := instr_538_sections,
    defs := instr_538_defs,
    internalRefs := instr_538_internalRefs,
    externalRefs := instr_538_externalRefs,
    defRefs := instr_538_defRefs }
theorem instr_538_missing_sec : internalMissingSectionFaults instr_538 = [] := by decide +kernel
theorem instr_538_omitted_sec : internalOmittedSectionFaults instr_538 = [] := by decide +kernel
theorem instr_538_missing_sub : internalMissingSubFaults instr_538 = [] := by decide +kernel
theorem instr_538_omitted_sub : internalOmittedSubFaults instr_538 = [] := by decide +kernel
theorem instr_538_external : externalFaults statuteIndex statuteIndexTree instr_538 = [] := by decide +kernel
theorem instr_538_defrefs : defRefFaults instr_538 = [] := by decide +kernel
theorem instr_538_dup_secs : duplicateSectionKeys instr_538 = [] := by decide +kernel
def instr_538_dup_subs_expected_0 : List (String × String) := []
theorem instr_538_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_538_sections_0, [], [], [], []⟩ = instr_538_dup_subs_expected_0 := by decide +kernel
def instr_538_dup_subs_expected_1 : List (String × String) := []
theorem instr_538_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_538_sections_1, [], [], [], []⟩ = instr_538_dup_subs_expected_1 := by decide +kernel
theorem instr_538_dup_subs : duplicateSubPaths instr_538 = instr_538_dup_subs_expected_0 ++ (instr_538_dup_subs_expected_1) := ((splitDupSub instr_538_sections_0 (instr_538_sections_1)).trans (appEq instr_538_dup_subs_0 instr_538_dup_subs_1))
theorem instr_538_body_gaps : bodySectionGaps instr_538 = [] := by decide +kernel

-- ACT-XV-2023: National University of Pakistan Act, 2023
def instr_539_sections_0 : List Section :=
  [⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:affiliated college", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:campus", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:college", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:constituent college", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:Controller of Examinations", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:department", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:division concerned", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:faculty", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:Government'", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:institute", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:principal", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:Pro-Chancellor", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:Pro-Rector", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:Representation Committee", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:Rector", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:registered graduate", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"def:sub-campus", .inForce⟩, ⟨"xxxv", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"xxxvi", .inForce⟩, ⟨"def:teachers", .inForce⟩, ⟨"xxxvii", .inForce⟩, ⟨"def:Treasurer", .inForce⟩, ⟨"xxxviii", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"xxxix", .inForce⟩, ⟨"def:University teacher", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"xxxv", .inForce⟩, ⟨"xxxvi", .inForce⟩, ⟨"xxxvii", .inForce⟩, ⟨"xxxviii", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/j", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def instr_539_sections_1 : List Section :=
  [⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/i/ii", .inForce⟩, ⟨"3/i/iii", .inForce⟩, ⟨"3/i/iv", .inForce⟩, ⟨"3/i/v", .inForce⟩, ⟨"3/i/vi", .inForce⟩, ⟨"3/i/vii", .inForce⟩, ⟨"3/i/viii", .inForce⟩, ⟨"3/i/ix", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/m/i", .inForce⟩, ⟨"2/m/ii", .inForce⟩, ⟨"2/m/iii", .inForce⟩, ⟨"2/m/iv", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩, ⟨"2/x", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_539_sections_2 : List Section :=
  [⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch1", "11", .inForce, []⟩]
def instr_539_sections : List Section :=
  instr_539_sections_0 ++ (instr_539_sections_1 ++ (instr_539_sections_2))
def instr_539_defs : List String :=
  ["Academic Council", "affiliated college", "Authority", "Board", "campus", "Chancellor", "Chairman", "Chairperson", "college", "Commission", "constituent college", "Controller of Examinations", "Dean", "department", "Director", "division concerned", "faculty", "Government'", "institute", "prescribed", "principal", "Pro-Chancellor", "Pro-Rector", "Representation Committee", "Rector", "registered graduate", "Registrar", "Review Panel", "Schedule", "Search Committee", "rules", "sub-campus", "Syndicate", "teachers", "Treasurer", "University", "University teacher"]
def instr_539_internalRefs : List InternalRef :=
  [⟨"body:2", "24", "", 21, 17, "body"⟩, ⟨"body:2", "25", "", 22, 24, "body"⟩, ⟨"body:2", "32", "", 29, 14, "body"⟩, ⟨"body:25", "32", "", 29, 14, "body"⟩, ⟨"body:25", "25", "1/k", 22, 12, "body"⟩, ⟨"body:25", "25", "1/l", 22, 13, "body"⟩, ⟨"body:25", "25", "1/m", 22, 14, "body"⟩, ⟨"body:25", "25", "1", 22, 0, "body"⟩, ⟨"body:25", "25", "1/k", 22, 12, "body"⟩, ⟨"body:25", "25", "1/i", 22, 9, "body"⟩, ⟨"body:25", "25", "1/m", 22, 14, "body"⟩, ⟨"body:25", "25", "1/m", 22, 14, "body"⟩, ⟨"body:26", "33", "", 30, 19, "body"⟩, ⟨"body:26", "34", "", 31, 17, "body"⟩, ⟨"body:28", "32", "", 29, 14, "body"⟩, ⟨"body:32", "26", "", 23, 22, "body"⟩, ⟨"body:32", "28", "", 25, 23, "body"⟩, ⟨"body:32", "30", "", 27, 16, "body"⟩, ⟨"body:46", "33", "", 30, 19, "body"⟩, ⟨"body:46", "34", "", 31, 17, "body"⟩]
def instr_539_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:3", "ORD-LIII-2002", 717), ("body:29", "ACT-V-2019-2", 186), ("body:29", "ACT-XXV-2020", 556), ("body:29", "ACT-XXV-2020", 556), ("body:35", "ACT-XIX-1925", 359), ("body:39", "the Constitution", 962), ("body:44", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_539_defRefs : List (String × String × Nat) :=
  []
def instr_539 : Instr :=
  { code := "ACT-XV-2023",
    title := "National University of Pakistan Act, 2023",
    year := 2023,
    sections := instr_539_sections,
    defs := instr_539_defs,
    internalRefs := instr_539_internalRefs,
    externalRefs := instr_539_externalRefs,
    defRefs := instr_539_defRefs }
theorem instr_539_missing_sec : internalMissingSectionFaults instr_539 = [] := by decide +kernel
theorem instr_539_omitted_sec : internalOmittedSectionFaults instr_539 = [] := by decide +kernel
theorem instr_539_missing_sub : internalMissingSubFaults instr_539 = [] := by decide +kernel
theorem instr_539_omitted_sub : internalOmittedSubFaults instr_539 = [] := by decide +kernel
theorem instr_539_external : externalFaults statuteIndex statuteIndexTree instr_539 = [("body:39", "the Constitution"), ("body:44", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_539_defrefs : defRefFaults instr_539 = [] := by decide +kernel
theorem instr_539_dup_secs : duplicateSectionKeys instr_539 = [] := by decide +kernel
def instr_539_dup_subs_expected_0 : List (String × String) := [("body:12", "1"), ("body:12", "2"), ("body:12", "3"), ("body:12", "4"), ("body:12", "5"), ("body:12", "6"), ("body:12", "7"), ("body:18", "4")]
theorem instr_539_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_539_sections_0, [], [], [], []⟩ = instr_539_dup_subs_expected_0 := by decide +kernel
def instr_539_dup_subs_expected_1 : List (String × String) := [("body:28", "1/l")]
theorem instr_539_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_539_sections_1, [], [], [], []⟩ = instr_539_dup_subs_expected_1 := by decide +kernel
def instr_539_dup_subs_expected_2 : List (String × String) := []
theorem instr_539_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_539_sections_2, [], [], [], []⟩ = instr_539_dup_subs_expected_2 := by decide +kernel
theorem instr_539_dup_subs : duplicateSubPaths instr_539 = instr_539_dup_subs_expected_0 ++ (instr_539_dup_subs_expected_1 ++ (instr_539_dup_subs_expected_2)) := ((splitDupSub instr_539_sections_0 (instr_539_sections_1 ++ (instr_539_sections_2))).trans (appEq instr_539_dup_subs_0 ((splitDupSub instr_539_sections_1 (instr_539_sections_2)).trans (appEq instr_539_dup_subs_1 instr_539_dup_subs_2))))
theorem instr_539_body_gaps : bodySectionGaps instr_539 = [13] := by decide +kernel

-- ACT-XX-1997: National University of Science and Technology Act (NUST) , 1997
def instr_540_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:college", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:constituent colleges and institutes", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Dean or Commandant", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Director of Examinations and Academics", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Director Finance", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Director General", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:institute", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Patron-in-Chief", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Pro-Chancellor", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Rector", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:University", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩, ⟨"6/f", .inForce⟩, ⟨"6/g", .inForce⟩, ⟨"6/h", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"6/j", .inForce⟩, ⟨"6/k", .inForce⟩, ⟨"6/l", .inForce⟩, ⟨"6/m", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/j", .inForce⟩, ⟨"4/k", .inForce⟩, ⟨"4/l", .inForce⟩, ⟨"4/m", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩]
def instr_540_sections_1 : List Section :=
  [⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩]
def instr_540_sections : List Section :=
  instr_540_sections_0 ++ (instr_540_sections_1)
def instr_540_defs : List String :=
  ["Academic Council", "Board", "Chancellor", "college", "constituent colleges and institutes", "Committee", "Dean or Commandant", "Director of Examinations and Academics", "Director Finance", "Director General", "institute", "Patron-in-Chief", "prescribed", "Pro-Chancellor", "Rector", "Registrar", "regulations", "University"]
def instr_540_internalRefs : List InternalRef :=
  [⟨"body:2", "15", "", 14, 13, "body"⟩, ⟨"body:2", "12", "", 11, 31, "body"⟩, ⟨"body:2", "14", "", 13, 25, "body"⟩, ⟨"body:2", "9", "", 8, 3, "body"⟩, ⟨"body:2", "10", "", 9, 12, "body"⟩, ⟨"body:4", "4", "3", 3, 23, "body"⟩, ⟨"body:10", "4", "4", 3, 24, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩]
def instr_540_externalRefs : List (String × String × Nat) :=
  [("body:20", "ACT-XIX-1925", 359), ("body:27", "National University of Sciences and Technology Ordinance, 1996", 962)]
def instr_540_defRefs : List (String × String × Nat) :=
  []
def instr_540 : Instr :=
  { code := "ACT-XX-1997",
    title := "National University of Science and Technology Act (NUST) , 1997",
    year := 1997,
    sections := instr_540_sections,
    defs := instr_540_defs,
    internalRefs := instr_540_internalRefs,
    externalRefs := instr_540_externalRefs,
    defRefs := instr_540_defRefs }
theorem instr_540_missing_sec : internalMissingSectionFaults instr_540 = [] := by decide +kernel
theorem instr_540_omitted_sec : internalOmittedSectionFaults instr_540 = [] := by decide +kernel
theorem instr_540_missing_sub : internalMissingSubFaults instr_540 = [] := by decide +kernel
theorem instr_540_omitted_sub : internalOmittedSubFaults instr_540 = [] := by decide +kernel
theorem instr_540_external : externalFaults statuteIndex statuteIndexTree instr_540 = [("body:27", "National University of Sciences and Technology Ordinance, 1996")] := by decide +kernel
theorem instr_540_defrefs : defRefFaults instr_540 = [] := by decide +kernel
theorem instr_540_dup_secs : duplicateSectionKeys instr_540 = [] := by decide +kernel
def instr_540_dup_subs_expected_0 : List (String × String) := []
theorem instr_540_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_540_sections_0, [], [], [], []⟩ = instr_540_dup_subs_expected_0 := by decide +kernel
def instr_540_dup_subs_expected_1 : List (String × String) := []
theorem instr_540_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_540_sections_1, [], [], [], []⟩ = instr_540_dup_subs_expected_1 := by decide +kernel
theorem instr_540_dup_subs : duplicateSubPaths instr_540 = instr_540_dup_subs_expected_0 ++ (instr_540_dup_subs_expected_1) := ((splitDupSub instr_540_sections_0 (instr_540_sections_1)).trans (appEq instr_540_dup_subs_0 instr_540_dup_subs_1))
theorem instr_540_body_gaps : bodySectionGaps instr_540 = [] := by decide +kernel

-- ACT-VI-2018: National University of Technology Act, 2018
def instr_541_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:affiliated college", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:campus", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:constituent institute", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:convocation", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:department", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:director", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:faculty", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:head of department", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:institute", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:Ministry", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:principal", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:Pro-Rector", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:Rector", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:search committee", .inForce⟩, ⟨"xxiii/a", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:teachers", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:skills development department", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:University", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/xiv", .inForce⟩, ⟨"2/xv", .inForce⟩, ⟨"2/xvi", .inForce⟩, ⟨"2/xvii", .inForce⟩, ⟨"2/xviii", .inForce⟩, ⟨"2/xix", .inForce⟩, ⟨"2/xx", .inForce⟩, ⟨"2/xxi", .inForce⟩, ⟨"2/xxii", .inForce⟩, ⟨"2/xxiii", .inForce⟩, ⟨"2/xxiv", .inForce⟩, ⟨"2/xxv", .inForce⟩, ⟨"2/xxvi", .inForce⟩, ⟨"2/xxvii", .inForce⟩, ⟨"2/xxviii", .inForce⟩, ⟨"2/xxix", .inForce⟩, ⟨"2/xxx", .inForce⟩, ⟨"2/xxxi", .inForce⟩, ⟨"2/xxxii", .inForce⟩, ⟨"2/xxxiii", .inForce⟩, ⟨"2/xxxiv", .inForce⟩, ⟨"2/xxxv", .inForce⟩, ⟨"2/xxxvi", .inForce⟩, ⟨"2/xxxvii", .inForce⟩, ⟨"2/xxviii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/k", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩]
def instr_541_sections_1 : List Section :=
  [⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩, ⟨"6/f", .inForce⟩, ⟨"6/g", .inForce⟩, ⟨"6/h", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"6/j", .inForce⟩, ⟨"6/k", .inForce⟩, ⟨"6/l", .inForce⟩, ⟨"6/m", .inForce⟩, ⟨"6/n", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"6/o", .inForce⟩, ⟨"6/p", .inForce⟩, ⟨"6/p/i", .inForce⟩, ⟨"6/p/ii", .inForce⟩, ⟨"6/p/iii", .inForce⟩, ⟨"6/p/iv", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_541_sections : List Section :=
  instr_541_sections_0 ++ (instr_541_sections_1)
def instr_541_defs : List String :=
  ["Academic Council", "affiliated college", "Authority", "Board", "campus", "Chairman", "Chancellor", "Commission", "constituent institute", "convocation", "Dean", "department", "director", "faculty", "Government", "head of department", "institute", "Ministry", "prescribed", "principal", "Pro-Rector", "Rector", "search committee", "Syndicate", "teachers", "skills development department", "University"]
def instr_541_internalRefs : List InternalRef :=
  [⟨"body:2", "21", "", 20, 18, "body"⟩, ⟨"body:2", "17", "", 16, 49, "body"⟩, ⟨"body:2", "12", "", 11, 4, "body"⟩, ⟨"body:2", "10", "", 9, 19, "body"⟩, ⟨"body:2", "11", "1/a", 10, 1, "body"⟩, ⟨"body:2", "3", "4", 2, 7, "body"⟩, ⟨"body:4", "4", "3", 3, 40, "body"⟩, ⟨"body:17", "27", "", 32, 0, "body"⟩, ⟨"body:17", "28", "", 27, 12, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩]
def instr_541_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:3", "ORD-LIII-2002", 717), ("body:20", "ACT-II-1882", 23), ("body:26", "ACT-XIX-1925", 359)]
def instr_541_defRefs : List (String × String × Nat) :=
  []
def instr_541 : Instr :=
  { code := "ACT-VI-2018",
    title := "National University of Technology Act, 2018",
    year := 2018,
    sections := instr_541_sections,
    defs := instr_541_defs,
    internalRefs := instr_541_internalRefs,
    externalRefs := instr_541_externalRefs,
    defRefs := instr_541_defRefs }
theorem instr_541_missing_sec : internalMissingSectionFaults instr_541 = [("body:17", "27")] := by decide +kernel
theorem instr_541_omitted_sec : internalOmittedSectionFaults instr_541 = [] := by decide +kernel
theorem instr_541_missing_sub : internalMissingSubFaults instr_541 = [] := by decide +kernel
theorem instr_541_omitted_sub : internalOmittedSubFaults instr_541 = [] := by decide +kernel
theorem instr_541_external : externalFaults statuteIndex statuteIndexTree instr_541 = [] := by decide +kernel
theorem instr_541_defrefs : defRefFaults instr_541 = [] := by decide +kernel
theorem instr_541_dup_secs : duplicateSectionKeys instr_541 = [] := by decide +kernel
def instr_541_dup_subs_expected_0 : List (String × String) := [("body:4", "2/xxviii")]
theorem instr_541_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_541_sections_0, [], [], [], []⟩ = instr_541_dup_subs_expected_0 := by decide +kernel
def instr_541_dup_subs_expected_1 : List (String × String) := []
theorem instr_541_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_541_sections_1, [], [], [], []⟩ = instr_541_dup_subs_expected_1 := by decide +kernel
theorem instr_541_dup_subs : duplicateSubPaths instr_541 = instr_541_dup_subs_expected_0 ++ (instr_541_dup_subs_expected_1) := ((splitDupSub instr_541_sections_0 (instr_541_sections_1)).trans (appEq instr_541_dup_subs_0 instr_541_dup_subs_1))
theorem instr_541_body_gaps : bodySectionGaps instr_541 = [27, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] := by decide +kernel

-- ACT-XV-2011: National Vocational and Technical Training Commission (NAVTTC) Act, 2011
def instr_542_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:technical and vocational training", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩, ⟨"u", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩]
def instr_542_defs : List String :=
  ["Board", "Chairman", "Commission", "member", "prescribed", "regulations", "rules", "technical and vocational training"]
def instr_542_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 21, "body"⟩, ⟨"body:2", "3", "", 2, 4, "body"⟩]
def instr_542_externalRefs : List (String × String × Nat) :=
  [("body:15", "ACT-XLV-1860", 399), ("body:22", "National Vocational and Technical Training Commission (Amendment) Act, 2021", 962), ("body:22", "ORD-IX-1980", 702), ("body:22", "ORD-IX-1980", 702), ("body:23", "National Vocational and Training Commission (Amendment) Act, 2021", 962), ("body:23", "National Vocational and Technical Training Commission (Amendment) Act, 2021", 962)]
def instr_542_defRefs : List (String × String × Nat) :=
  []
def instr_542 : Instr :=
  { code := "ACT-XV-2011",
    title := "National Vocational and Technical Training Commission (NAVTTC) Act, 2011",
    year := 2011,
    sections := instr_542_sections,
    defs := instr_542_defs,
    internalRefs := instr_542_internalRefs,
    externalRefs := instr_542_externalRefs,
    defRefs := instr_542_defRefs }
theorem instr_542_missing_sec : internalMissingSectionFaults instr_542 = [] := by decide +kernel
theorem instr_542_omitted_sec : internalOmittedSectionFaults instr_542 = [] := by decide +kernel
theorem instr_542_missing_sub : internalMissingSubFaults instr_542 = [] := by decide +kernel
theorem instr_542_omitted_sub : internalOmittedSubFaults instr_542 = [] := by decide +kernel
theorem instr_542_external : externalFaults statuteIndex statuteIndexTree instr_542 = [("body:22", "National Vocational and Technical Training Commission (Amendment) Act, 2021"), ("body:23", "National Vocational and Training Commission (Amendment) Act, 2021"), ("body:23", "National Vocational and Technical Training Commission (Amendment) Act, 2021")] := by decide +kernel
theorem instr_542_defrefs : defRefFaults instr_542 = [] := by decide +kernel
theorem instr_542_dup_secs : duplicateSectionKeys instr_542 = [] := by decide +kernel
theorem instr_542_dup_subs : duplicateSubPaths instr_542 = [] := by decide +kernel
theorem instr_542_body_gaps : bodySectionGaps instr_542 = [] := by decide +kernel

-- ORD-XVIII-2001: National Zakat Foundation (Merger in Bait-ul-Mal) Ordinance, 2001
def instr_543_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:appointed day", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Bait-ul-Mal", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Foundation", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩]
def instr_543_defs : List String :=
  ["appointed day", "Bait-ul-Mal", "Foundation"]
def instr_543_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "3", 3, 3, "body"⟩, ⟨"body:4", "4", "4", 3, 4, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩]
def instr_543_externalRefs : List (String × String × Nat) :=
  [("body:2", "Pakistan Bait-ul- Mal Act, 1991", 962)]
def instr_543_defRefs : List (String × String × Nat) :=
  []
def instr_543 : Instr :=
  { code := "ORD-XVIII-2001",
    title := "National Zakat Foundation (Merger in Bait-ul-Mal) Ordinance, 2001",
    year := 2001,
    sections := instr_543_sections,
    defs := instr_543_defs,
    internalRefs := instr_543_internalRefs,
    externalRefs := instr_543_externalRefs,
    defRefs := instr_543_defRefs }
theorem instr_543_missing_sec : internalMissingSectionFaults instr_543 = [] := by decide +kernel
theorem instr_543_omitted_sec : internalOmittedSectionFaults instr_543 = [] := by decide +kernel
theorem instr_543_missing_sub : internalMissingSubFaults instr_543 = [] := by decide +kernel
theorem instr_543_omitted_sub : internalOmittedSubFaults instr_543 = [] := by decide +kernel
theorem instr_543_external : externalFaults statuteIndex statuteIndexTree instr_543 = [("body:2", "Pakistan Bait-ul- Mal Act, 1991")] := by decide +kernel
theorem instr_543_defrefs : defRefFaults instr_543 = [] := by decide +kernel
theorem instr_543_dup_secs : duplicateSectionKeys instr_543 = [] := by decide +kernel
theorem instr_543_dup_subs : duplicateSubPaths instr_543 = [] := by decide +kernel
theorem instr_543_body_gaps : bodySectionGaps instr_543 = [] := by decide +kernel

-- ORD-I-1967: Natural Gas (Development Surcharge) Ordinance, 1967
def instr_544_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:company", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:development surcharge", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:differential margin", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:fixed sale price", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:natural gas", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:prescribed price", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩]
def instr_544_defs : List String :=
  ["company", "development surcharge", "differential margin", "fixed sale price", "natural gas", "prescribed price"]
def instr_544_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 4, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "2", 2, 1, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩]
def instr_544_externalRefs : List (String × String × Nat) :=
  []
def instr_544_defRefs : List (String × String × Nat) :=
  []
def instr_544 : Instr :=
  { code := "ORD-I-1967",
    title := "Natural Gas (Development Surcharge) Ordinance, 1967",
    year := 1967,
    sections := instr_544_sections,
    defs := instr_544_defs,
    internalRefs := instr_544_internalRefs,
    externalRefs := instr_544_externalRefs,
    defRefs := instr_544_defRefs }
theorem instr_544_missing_sec : internalMissingSectionFaults instr_544 = [] := by decide +kernel
theorem instr_544_omitted_sec : internalOmittedSectionFaults instr_544 = [] := by decide +kernel
theorem instr_544_missing_sub : internalMissingSubFaults instr_544 = [] := by decide +kernel
theorem instr_544_omitted_sub : internalOmittedSubFaults instr_544 = [] := by decide +kernel
theorem instr_544_external : externalFaults statuteIndex statuteIndexTree instr_544 = [] := by decide +kernel
theorem instr_544_defrefs : defRefFaults instr_544 = [] := by decide +kernel
theorem instr_544_dup_secs : duplicateSectionKeys instr_544 = [] := by decide +kernel
theorem instr_544_dup_subs : duplicateSubPaths instr_544 = [] := by decide +kernel
theorem instr_544_body_gaps : bodySectionGaps instr_544 = [] := by decide +kernel

-- ORD-I-2000: Natural Gas Regulatory Authority Ordinance, 2000
def instr_545_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:category of retail consumer", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:consumers", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:development surcharge", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:distribution", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:existing companies", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:existing gas purification facilities", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:financial year", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:licence", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:licensee", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:minimum charges", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:natural gas", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:prescribed period", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:prescribed price", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:public emergency", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:purification", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:regulated activity", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:retail consumer", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:sale", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:sale price", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:tariff", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:total revenue requirement", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:transmission", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:wholesale consumer", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"6/ii", .inForce⟩, ⟨"6/iii", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/i", .inForce⟩, ⟨"8/ii", .inForce⟩, ⟨"8/iii", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩]
def instr_545_defs : List String :=
  ["Authority", "category of retail consumer", "Chairman", "consumers", "development surcharge", "distribution", "existing companies", "existing gas purification facilities", "financial year", "licence", "licensee", "Member", "minimum charges", "natural gas", "person", "prescribed period", "prescribed price", "public emergency", "purification", "regulated activity", "retail consumer", "rules", "sale", "sale price", "tariff", "total revenue requirement", "transmission", "wholesale consumer"]
def instr_545_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 21, "body"⟩, ⟨"body:2", "19", "6", 18, 8, "body"⟩, ⟨"body:2", "19", "9", 18, 9, "body"⟩, ⟨"body:2", "19", "", 18, 9, "body"⟩, ⟨"body:2", "19", "3", 18, 3, "body"⟩, ⟨"body:3", "3", "9", 2, 14, "body"⟩, ⟨"body:5", "5", "3", 4, 2, "body"⟩, ⟨"body:5", "5", "4", 4, 3, "body"⟩, ⟨"body:5", "5", "5", 4, 4, "body"⟩, ⟨"body:6", "4", "2/a", 3, 2, "body"⟩, ⟨"body:6", "4", "2/b", 3, 3, "body"⟩, ⟨"body:6", "4", "2/n", 3, 15, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:9", "4", "3", 3, 21, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:17", "4", "", 3, 22, "body"⟩, ⟨"body:19", "18", "3", 17, 9, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:19", "19", "5", 18, 6, "body"⟩, ⟨"body:19", "19", "2", 18, 1, "body"⟩, ⟨"body:19", "19", "3", 18, 3, "body"⟩, ⟨"body:19", "19", "3", 18, 3, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:19", "19", "3", 18, 3, "body"⟩]
def instr_545_externalRefs : List (String × String × Nat) :=
  [("body:8", "ACT-XLV-1860", 399), ("body:13", "Companies Ordinance, 1984", 962)]
def instr_545_defRefs : List (String × String × Nat) :=
  []
def instr_545 : Instr :=
  { code := "ORD-I-2000",
    title := "Natural Gas Regulatory Authority Ordinance, 2000",
    year := 2000,
    sections := instr_545_sections,
    defs := instr_545_defs,
    internalRefs := instr_545_internalRefs,
    externalRefs := instr_545_externalRefs,
    defRefs := instr_545_defRefs }
theorem instr_545_missing_sec : internalMissingSectionFaults instr_545 = [] := by decide +kernel
theorem instr_545_omitted_sec : internalOmittedSectionFaults instr_545 = [] := by decide +kernel
theorem instr_545_missing_sub : internalMissingSubFaults instr_545 = [("body:2", "19", "9")] := by decide +kernel
theorem instr_545_omitted_sub : internalOmittedSubFaults instr_545 = [] := by decide +kernel
theorem instr_545_external : externalFaults statuteIndex statuteIndexTree instr_545 = [("body:13", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_545_defrefs : defRefFaults instr_545 = [] := by decide +kernel
theorem instr_545_dup_secs : duplicateSectionKeys instr_545 = [] := by decide +kernel
theorem instr_545_dup_subs : duplicateSubPaths instr_545 = [("body:1", "1"), ("body:2", "xxvi")] := by decide +kernel
theorem instr_545_body_gaps : bodySectionGaps instr_545 = [] := by decide +kernel

-- ACT-VII-1926: Naturalization Act, 1926
def instr_546_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .omitted⟩, ⟨"b", .inForce⟩, ⟨"def:certificate of naturalization", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:minor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "14A", .omitted, []⟩,
   ⟨"body", "14B", .inForce, []⟩,
   ⟨"body", "14C", .inForce, []⟩,
   ⟨"body", "15", .omitted, []⟩]
def instr_546_defs : List String :=
  ["certificate of naturalization", "minor"]
def instr_546_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1/c", 2, 3, "body"⟩, ⟨"body:3", "3", "1/f", 2, 6, "body"⟩, ⟨"body:4", "3", "1/a", 2, 1, "body"⟩, ⟨"body:4", "3", "1/b", 2, 2, "body"⟩, ⟨"body:4", "3", "1/c", 2, 3, "body"⟩, ⟨"body:4", "3", "1/d", 2, 4, "body"⟩, ⟨"body:4", "3", "1/e", 2, 5, "body"⟩, ⟨"body:4", "3", "1/f", 2, 6, "body"⟩, ⟨"body:5", "3", "", 2, 9, "body"⟩, ⟨"body:7", "6", "", 5, 1, "body"⟩, ⟨"body:7", "5", "2", 4, 1, "body"⟩, ⟨"body:7", "6", "", 5, 1, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:8", "5", "2", 4, 1, "body"⟩, ⟨"body:8", "7", "2", 6, 1, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "2/a", 7, 2, "body"⟩, ⟨"body:8", "8", "2/c", 7, 4, "body"⟩, ⟨"body:8", "8", "2/e", 7, 6, "body"⟩, ⟨"body:9", "8", "", 7, 12, "body"⟩, ⟨"body:9", "8", "", 7, 12, "body"⟩, ⟨"body:10", "5", "2", 4, 1, "body"⟩, ⟨"body:10", "7", "2", 6, 1, "body"⟩, ⟨"body:11", "4", "3", 3, 11, "body"⟩, ⟨"body:11", "8", "5", 7, 9, "body"⟩, ⟨"body:12", "6", "", 5, 1, "body"⟩]
def instr_546_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IX-1875", 103), ("body:3", "Indian Naturalization Act, 1852", 962), ("body:4", "Pakistan Citizenship Act, 1950", 962), ("body:6", "the Constitution", 962), ("body:7", "(Amendment) Act, 1935", 962), ("body:7", "ACT-II-1951", 33), ("body:9", "ACT-II-1951", 33), ("body:11", "ACT-XLV-1860", 399), ("body:11", "ACT-V-1908", 165), ("body:11", "ACT-XLV-1860", 399), ("body:14B", "Indian Naturalisation Act, 1852", 962), ("body:14C", "Indian Naturalization Act, 1852", 962), ("body:14C", "Naturalisation (Amendment) Act, 1952", 962), ("body:14C", "Naturalisation (Amendment) Act, 1952", 962)]
def instr_546_defRefs : List (String × String × Nat) :=
  []
def instr_546 : Instr :=
  { code := "ACT-VII-1926",
    title := "Naturalization Act, 1926",
    year := 1926,
    sections := instr_546_sections,
    defs := instr_546_defs,
    internalRefs := instr_546_internalRefs,
    externalRefs := instr_546_externalRefs,
    defRefs := instr_546_defRefs }
theorem instr_546_missing_sec : internalMissingSectionFaults instr_546 = [] := by decide +kernel
theorem instr_546_omitted_sec : internalOmittedSectionFaults instr_546 = [] := by decide +kernel
theorem instr_546_missing_sub : internalMissingSubFaults instr_546 = [] := by decide +kernel
theorem instr_546_omitted_sub : internalOmittedSubFaults instr_546 = [] := by decide +kernel
theorem instr_546_external : externalFaults statuteIndex statuteIndexTree instr_546 = [("body:3", "Indian Naturalization Act, 1852"), ("body:4", "Pakistan Citizenship Act, 1950"), ("body:6", "the Constitution"), ("body:7", "(Amendment) Act, 1935"), ("body:14B", "Indian Naturalisation Act, 1852"), ("body:14C", "Indian Naturalization Act, 1852"), ("body:14C", "Naturalisation (Amendment) Act, 1952"), ("body:14C", "Naturalisation (Amendment) Act, 1952")] := by decide +kernel
theorem instr_546_defrefs : defRefFaults instr_546 = [] := by decide +kernel
theorem instr_546_dup_secs : duplicateSectionKeys instr_546 = [] := by decide +kernel
theorem instr_546_dup_subs : duplicateSubPaths instr_546 = [] := by decide +kernel
theorem instr_546_body_gaps : bodySectionGaps instr_546 = [] := by decide +kernel

-- ACT-VII-1923: Naval Armaments Act, 1923
def instr_547_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:competent Court", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:ship", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:the Treaty", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩]
def instr_547_defs : List String :=
  ["competent Court", "ship", "the Treaty"]
def instr_547_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "", 2, 2, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "3", "", 2, 2, "body"⟩, ⟨"body:5", "4", "3", 3, 2, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "3", "", 2, 2, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:8", "3", "", 2, 2, "body"⟩, ⟨"body:9", "8", "", 7, 6, "body"⟩, ⟨"body:11", "7", "", 6, 6, "body"⟩, ⟨"body:11", "8", "", 7, 6, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩]
def instr_547_externalRefs : List (String × String × Nat) :=
  [("body:4", "Indian Naval Armament (Amendment) Act, 1937", 962), ("body:5", "ACT-V-1898", 164), ("body:5", "ACT-V-1898", 164), ("body:5", "ACT-V-1898", 164), ("body:8", "ACT-V-1908", 165), ("body:11", "ACT-V-1898", 164), ("body:12", "ACT-V-1898", 164), ("body:12", "ACT-V-1898", 164), ("body:12", "ACT-V-1898", 164)]
def instr_547_defRefs : List (String × String × Nat) :=
  []
def instr_547 : Instr :=
  { code := "ACT-VII-1923",
    title := "Naval Armaments Act, 1923",
    year := 1923,
    sections := instr_547_sections,
    defs := instr_547_defs,
    internalRefs := instr_547_internalRefs,
    externalRefs := instr_547_externalRefs,
    defRefs := instr_547_defRefs }
theorem instr_547_missing_sec : internalMissingSectionFaults instr_547 = [] := by decide +kernel
theorem instr_547_omitted_sec : internalOmittedSectionFaults instr_547 = [] := by decide +kernel
theorem instr_547_missing_sub : internalMissingSubFaults instr_547 = [] := by decide +kernel
theorem instr_547_omitted_sub : internalOmittedSubFaults instr_547 = [] := by decide +kernel
theorem instr_547_external : externalFaults statuteIndex statuteIndexTree instr_547 = [("body:4", "Indian Naval Armament (Amendment) Act, 1937")] := by decide +kernel
theorem instr_547_defrefs : defRefFaults instr_547 = [] := by decide +kernel
theorem instr_547_dup_secs : duplicateSectionKeys instr_547 = [] := by decide +kernel
theorem instr_547_dup_subs : duplicateSubPaths instr_547 = [] := by decide +kernel
theorem instr_547_body_gaps : bodySectionGaps instr_547 = [] := by decide +kernel

-- ACT-V-2020: Naya Pakistan Housing and Development Authority Act (NPHDA), 2020
def instr_548_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"def:Acting Chairman", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Adjudicator", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Appellate Tribunal", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:certificate of title", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:enforcement inspector", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Federal Land Bank", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:house finance", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:management association", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:Policy Board", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:Patron", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"def:scheme", .inForce⟩, ⟨"1/t/i", .inForce⟩, ⟨"1/t/ii", .inForce⟩, ⟨"1/t/iii", .inForce⟩, ⟨"1/t/iv", .inForce⟩, ⟨"1/t/v", .inForce⟩, ⟨"1/t/vi", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"def:Secretary", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:section", .inForce⟩, ⟨"1/w", .inForce⟩, ⟨"def:specified area", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/expl", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/expl", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_548_sections_1 : List Section :=
  [⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"sch1", "partA", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partA/1", .inForce, []⟩,
   ⟨"sch1", "partA/2", .inForce, []⟩,
   ⟨"sch1", "partB", .inForce, [⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩]⟩,
   ⟨"sch1", "partB/3", .inForce, []⟩,
   ⟨"sch1", "partB/4", .inForce, []⟩,
   ⟨"sch1", "partB/5", .inForce, []⟩,
   ⟨"sch1", "partB/6", .inForce, []⟩,
   ⟨"sch1", "partB/7", .inForce, []⟩,
   ⟨"sch1", "partB/8", .inForce, []⟩,
   ⟨"sch1", "partB/9", .inForce, []⟩,
   ⟨"sch1", "partB/10", .inForce, []⟩,
   ⟨"sch1", "partB/11", .inForce, []⟩,
   ⟨"sch1", "partB/12", .inForce, []⟩,
   ⟨"sch1", "partB/13", .inForce, []⟩,
   ⟨"sch1", "partB/14", .inForce, []⟩,
   ⟨"sch1", "partB/15", .inForce, []⟩,
   ⟨"sch1", "partB/16", .inForce, []⟩,
   ⟨"sch1", "partB/17", .inForce, []⟩,
   ⟨"sch1", "partB/18", .inForce, []⟩]
def instr_548_sections : List Section :=
  instr_548_sections_0 ++ (instr_548_sections_1)
def instr_548_defs : List String :=
  ["Acting Chairman", "Adjudicator", "Appellate Tribunal", "Authority", "certificate of title", "Chairman", "enforcement inspector", "Federal Land Bank", "Fund", "house finance", "management association", "member", "Policy Board", "prescribed", "Patron", "Registrar", "Schedule", "scheme", "Secretary", "section", "specified area"]
def instr_548_internalRefs : List InternalRef :=
  [⟨"body:3", "10", "", 9, 15, "body"⟩, ⟨"body:3", "41", "", 40, 2, "body"⟩, ⟨"body:3", "38", "", 37, 4, "body"⟩, ⟨"body:3", "16", "", 15, 3, "body"⟩, ⟨"body:3", "6", "7", 5, 6, "body"⟩, ⟨"body:4", "4", "", 3, 3, "body"⟩, ⟨"body:6", "6", "", 5, 10, "body"⟩, ⟨"body:6", "6", "", 5, 10, "body"⟩, ⟨"body:6", "6", "3", 5, 2, "body"⟩, ⟨"body:6", "6", "3", 5, 2, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:9", "6", "1", 5, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:10", "4", "", 3, 3, "body"⟩, ⟨"body:10", "10", "3", 9, 8, "body"⟩, ⟨"body:16", "16", "2", 15, 1, "body"⟩, ⟨"body:17", "16", "", 15, 3, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:25", "25", "1", 24, 0, "body"⟩, ⟨"body:28", "4", "1", 3, 0, "body"⟩, ⟨"body:28", "28", "1", 27, 0, "body"⟩, ⟨"body:32", "32", "1", 31, 0, "body"⟩, ⟨"body:33", "33", "1", 32, 0, "body"⟩, ⟨"body:36", "33", "", 32, 4, "body"⟩, ⟨"body:37", "36", "", 35, 11, "body"⟩, ⟨"body:40", "40", "1", 39, 0, "body"⟩, ⟨"body:40", "40", "2", 39, 1, "body"⟩, ⟨"body:43", "45", "", 44, 3, "body"⟩, ⟨"body:44", "25", "", 24, 3, "body"⟩, ⟨"body:50", "50", "2", 49, 1, "body"⟩, ⟨"body:51", "51", "1", 50, 0, "body"⟩, ⟨"body:53", "53", "1", 52, 0, "body"⟩]
def instr_548_externalRefs : List (String × String × Nat) :=
  [("body:3", "ORD-XLVI-2001", 832), ("body:3", "ORD-XLVI-2001", 832), ("body:12", "ACT-LXXI-1973", 151), ("body:20", "ACT-VIII-2017", 254), ("body:20", "ORD-XXII-2002", 873), ("body:22", "ACT-V-1908", 165), ("body:32", "ACT-V-1898", 164), ("body:32", "ACT-V-1898", 164), ("body:34", "ACT-V-1898", 164), ("body:42", "ACT-V-1908", 165), ("body:42", "ACT-V-1908", 165), ("body:44", "ACT-XVII-1967", 452), ("body:44", "ACT-XVII-1967", 452), ("body:54", "ACT-XLV-1860", 399)]
def instr_548_defRefs : List (String × String × Nat) :=
  []
def instr_548 : Instr :=
  { code := "ACT-V-2020",
    title := "Naya Pakistan Housing and Development Authority Act (NPHDA), 2020",
    year := 2020,
    sections := instr_548_sections,
    defs := instr_548_defs,
    internalRefs := instr_548_internalRefs,
    externalRefs := instr_548_externalRefs,
    defRefs := instr_548_defRefs }
theorem instr_548_missing_sec : internalMissingSectionFaults instr_548 = [] := by decide +kernel
theorem instr_548_omitted_sec : internalOmittedSectionFaults instr_548 = [] := by decide +kernel
theorem instr_548_missing_sub : internalMissingSubFaults instr_548 = [] := by decide +kernel
theorem instr_548_omitted_sub : internalOmittedSubFaults instr_548 = [] := by decide +kernel
theorem instr_548_external : externalFaults statuteIndex statuteIndexTree instr_548 = [] := by decide +kernel
theorem instr_548_defrefs : defRefFaults instr_548 = [] := by decide +kernel
theorem instr_548_dup_secs : duplicateSectionKeys instr_548 = [] := by decide +kernel
def instr_548_dup_subs_expected_0 : List (String × String) := [("body:5", "1/a"), ("body:5", "1/b"), ("body:5", "1/c"), ("body:5", "1/d"), ("body:5", "1/e"), ("body:5", "1/f"), ("body:5", "1/g"), ("body:5", "1/h"), ("body:5", "1/i"), ("body:5", "1/j"), ("body:5", "1/k"), ("body:5", "1/l"), ("body:5", "1/m"), ("body:5", "1/n"), ("body:5", "1/o"), ("body:5", "1/p"), ("body:5", "1/q"), ("body:5", "1/r"), ("body:5", "1/s"), ("body:5", "1/t")]
theorem instr_548_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_548_sections_0, [], [], [], []⟩ = instr_548_dup_subs_expected_0 := by decide +kernel
def instr_548_dup_subs_expected_1 : List (String × String) := []
theorem instr_548_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_548_sections_1, [], [], [], []⟩ = instr_548_dup_subs_expected_1 := by decide +kernel
theorem instr_548_dup_subs : duplicateSubPaths instr_548 = instr_548_dup_subs_expected_0 ++ (instr_548_dup_subs_expected_1) := ((splitDupSub instr_548_sections_0 (instr_548_sections_1)).trans (appEq instr_548_dup_subs_0 instr_548_dup_subs_1))
theorem instr_548_body_gaps : bodySectionGaps instr_548 = [] := by decide +kernel

-- ACT-XXVI-1881: Negotiable Instruments Act, 1881
def instr_549_sections_0 : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "1A", .inForce, []⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"def:accommodation party", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:banker", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:bearer", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:delivery", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:issue", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:notary public", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "21A", .inForce, []⟩,
   ⟨"body", "21B", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "21C", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "27A", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "29A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "29B", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "29C", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "38A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "45A", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "53A", .inForce, []⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "57A", .inForce, []⟩,
   ⟨"body", "57B", .inForce, []⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, []⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "64", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, []⟩,
   ⟨"body", "66", .inForce, []⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, []⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "71A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, []⟩,
   ⟨"body", "73", .inForce, []⟩,
   ⟨"body", "74", .inForce, []⟩,
   ⟨"body", "75", .inForce, []⟩,
   ⟨"body", "75A", .inForce, []⟩,
   ⟨"body", "76", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, []⟩,
   ⟨"body", "78", .inForce, []⟩,
   ⟨"body", "79", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "81", .inForce, []⟩,
   ⟨"body", "82", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, []⟩,
   ⟨"body", "84", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "85", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "85A", .inForce, []⟩,
   ⟨"body", "86", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "87", .inForce, []⟩,
   ⟨"body", "88", .inForce, []⟩,
   ⟨"body", "89", .inForce, []⟩,
   ⟨"body", "90", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, []⟩,
   ⟨"body", "92", .inForce, []⟩,
   ⟨"body", "93", .inForce, []⟩,
   ⟨"body", "94", .inForce, []⟩,
   ⟨"body", "95", .inForce, []⟩,
   ⟨"body", "96", .inForce, []⟩,
   ⟨"body", "97", .inForce, []⟩,
   ⟨"body", "98", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "99", .inForce, []⟩,
   ⟨"body", "100", .inForce, []⟩]
def instr_549_sections_1 : List Section :=
  [⟨"body", "101", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "102", .inForce, []⟩,
   ⟨"body", "103", .inForce, []⟩,
   ⟨"body", "104", .inForce, []⟩,
   ⟨"body", "104A", .inForce, []⟩,
   ⟨"body", "105", .inForce, []⟩,
   ⟨"body", "106", .inForce, []⟩,
   ⟨"body", "107", .inForce, []⟩,
   ⟨"body", "108", .inForce, []⟩,
   ⟨"body", "109", .inForce, []⟩,
   ⟨"body", "110", .inForce, []⟩,
   ⟨"body", "111", .inForce, []⟩,
   ⟨"body", "112", .inForce, []⟩,
   ⟨"body", "113", .inForce, []⟩,
   ⟨"body", "114", .inForce, []⟩,
   ⟨"body", "115", .inForce, []⟩,
   ⟨"body", "116", .inForce, []⟩,
   ⟨"body", "117", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "118", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "119", .inForce, []⟩,
   ⟨"body", "120", .inForce, []⟩,
   ⟨"body", "121", .inForce, []⟩,
   ⟨"body", "122", .inForce, []⟩,
   ⟨"body", "122A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "123", .inForce, []⟩,
   ⟨"body", "123A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "124", .inForce, []⟩,
   ⟨"body", "125", .inForce, []⟩,
   ⟨"body", "125A", .inForce, []⟩,
   ⟨"body", "126", .inForce, []⟩,
   ⟨"body", "127", .inForce, []⟩,
   ⟨"body", "128", .inForce, []⟩,
   ⟨"body", "129", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "130", .inForce, []⟩,
   ⟨"body", "131", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "131A", .inForce, []⟩,
   ⟨"body", "131B", .inForce, []⟩,
   ⟨"body", "131C", .inForce, []⟩,
   ⟨"body", "131D", .inForce, []⟩,
   ⟨"body", "131E", .inForce, []⟩,
   ⟨"body", "131F", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "131H", .inForce, []⟩,
   ⟨"body", "131I", .inForce, []⟩,
   ⟨"body", "132", .inForce, []⟩,
   ⟨"body", "133", .inForce, []⟩,
   ⟨"body", "134", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩, ⟨"b/v", .inForce⟩, ⟨"b/vi", .inForce⟩]⟩,
   ⟨"body", "135", .omitted, []⟩,
   ⟨"body", "136", .inForce, []⟩,
   ⟨"body", "137", .inForce, []⟩,
   ⟨"body", "138", .inForce, []⟩,
   ⟨"body", "139", .inForce, []⟩]
def instr_549_sections : List Section :=
  instr_549_sections_0 ++ (instr_549_sections_1)
def instr_549_defs : List String :=
  ["accommodation party", "banker", "bearer", "delivery", "issue", "notary public"]
def instr_549_internalRefs : List InternalRef :=
  [⟨"body:5", "4", "", 4, 8, "body"⟩, ⟨"body:5", "4", "", 4, 8, "body"⟩, ⟨"body:5", "4", "", 4, 8, "body"⟩, ⟨"body:5", "4", "", 4, 8, "body"⟩, ⟨"body:9", "58", "", 71, 0, "body"⟩, ⟨"body:20", "20", "3", 20, 3, "body"⟩, ⟨"body:28", "28", "1", 32, 0, "body"⟩, ⟨"body:47", "58", "", 71, 0, "body"⟩, ⟨"body:48", "58", "", 71, 0, "body"⟩, ⟨"body:51", "50", "", 60, 12, "body"⟩, ⟨"body:64", "76", "", 91, 8, "body"⟩, ⟨"body:70", "68", "", 81, 0, "body"⟩, ⟨"body:70", "69", "", 82, 0, "body"⟩, ⟨"body:71", "68", "", 81, 0, "body"⟩, ⟨"body:71", "69", "", 82, 0, "body"⟩, ⟨"body:72", "84", "", 99, 5, "body"⟩, ⟨"body:74", "31", "", 39, 0, "body"⟩, ⟨"body:78", "82", "c", 97, 2, "body"⟩, ⟨"body:79", "79", "a", 94, 0, "body"⟩, ⟨"body:79", "79", "b", 94, 1, "body"⟩, ⟨"body:87", "20", "", 20, 5, "body"⟩, ⟨"body:87", "49", "", 59, 0, "body"⟩, ⟨"body:87", "86", "", 102, 5, "body"⟩, ⟨"body:87", "125", "", 144, 0, "body"⟩, ⟨"body:90", "39", "", 48, 0, "body"⟩, ⟨"body:95", "93", "", 109, 0, "body"⟩, ⟨"body:101", "100", "", 116, 0, "body"⟩, ⟨"body:101", "101", "c", 117, 2, "body"⟩, ⟨"body:131A", "85A", "", 101, 0, "body"⟩, ⟨"body:134", "136", "", 164, 0, "body"⟩]
def instr_549_externalRefs : List (String × String × Nat) :=
  [("body:1", "ACT-XXXIII-1956", 617), ("body:1", "ACT-XXXIII-1956", 617), ("body:3", "ORD-XIX-1961", 806), ("body:39", "ACT-IX-1872", 102), ("body:39", "ACT-IX-1872", 102), ("body:79", "ACT-V-1908", 165), ("body:139", "Amending Act, 1891", 962)]
def instr_549_defRefs : List (String × String × Nat) :=
  []
def instr_549 : Instr :=
  { code := "ACT-XXVI-1881",
    title := "Negotiable Instruments Act, 1881",
    year := 1881,
    sections := instr_549_sections,
    defs := instr_549_defs,
    internalRefs := instr_549_internalRefs,
    externalRefs := instr_549_externalRefs,
    defRefs := instr_549_defRefs }
theorem instr_549_missing_sec : internalMissingSectionFaults instr_549 = [] := by decide +kernel
theorem instr_549_omitted_sec : internalOmittedSectionFaults instr_549 = [] := by decide +kernel
theorem instr_549_missing_sub : internalMissingSubFaults instr_549 = [] := by decide +kernel
theorem instr_549_omitted_sub : internalOmittedSubFaults instr_549 = [] := by decide +kernel
theorem instr_549_external : externalFaults statuteIndex statuteIndexTree instr_549 = [("body:139", "Amending Act, 1891")] := by decide +kernel
theorem instr_549_defrefs : defRefFaults instr_549 = [] := by decide +kernel
theorem instr_549_dup_secs : duplicateSectionKeys instr_549 = [] := by decide +kernel
def instr_549_dup_subs_expected_0 : List (String × String) := [("body:50", "2/a"), ("body:50", "2/b")]
theorem instr_549_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_549_sections_0, [], [], [], []⟩ = instr_549_dup_subs_expected_0 := by decide +kernel
def instr_549_dup_subs_expected_1 : List (String × String) := []
theorem instr_549_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_549_sections_1, [], [], [], []⟩ = instr_549_dup_subs_expected_1 := by decide +kernel
theorem instr_549_dup_subs : duplicateSubPaths instr_549 = instr_549_dup_subs_expected_0 ++ (instr_549_dup_subs_expected_1) := ((splitDupSub instr_549_sections_0 (instr_549_sections_1)).trans (appEq instr_549_dup_subs_0 instr_549_dup_subs_1))
theorem instr_549_body_gaps : bodySectionGaps instr_549 = [] := by decide +kernel

-- ORD-I-1983: Net work Analyser Study Centre (Transfer to WAPD) Ordinance, 1983
def instr_550_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:appointed day", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Centre", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩]
def instr_550_defs : List String :=
  ["appointed day", "Authority", "Centre"]
def instr_550_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "3", 3, 4, "body"⟩, ⟨"body:4", "4", "4", 3, 5, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩]
def instr_550_externalRefs : List (String × String × Nat) :=
  []
def instr_550_defRefs : List (String × String × Nat) :=
  []
def instr_550 : Instr :=
  { code := "ORD-I-1983",
    title := "Net work Analyser Study Centre (Transfer to WAPD) Ordinance, 1983",
    year := 1983,
    sections := instr_550_sections,
    defs := instr_550_defs,
    internalRefs := instr_550_internalRefs,
    externalRefs := instr_550_externalRefs,
    defRefs := instr_550_defRefs }
theorem instr_550_missing_sec : internalMissingSectionFaults instr_550 = [] := by decide +kernel
theorem instr_550_omitted_sec : internalOmittedSectionFaults instr_550 = [] := by decide +kernel
theorem instr_550_missing_sub : internalMissingSubFaults instr_550 = [] := by decide +kernel
theorem instr_550_omitted_sub : internalOmittedSubFaults instr_550 = [] := by decide +kernel
theorem instr_550_external : externalFaults statuteIndex statuteIndexTree instr_550 = [] := by decide +kernel
theorem instr_550_defrefs : defRefFaults instr_550 = [] := by decide +kernel
theorem instr_550_dup_secs : duplicateSectionKeys instr_550 = [] := by decide +kernel
theorem instr_550_dup_subs : duplicateSubPaths instr_550 = [("body:4", "1")] := by decide +kernel
theorem instr_550_body_gaps : bodySectionGaps instr_550 = [] := by decide +kernel

-- ACT-XIX-2025-2: New Energy Vehicles Adoption Levy Act, 2025
def instr_551_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:bus", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:division concerned", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:internal combustion engine motor vehicle", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:levy", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:manufacturer", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:motor vehicle", .inForce⟩, ⟨"g", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"g/ii", .inForce⟩, ⟨"g/iii", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:truck", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩]
def instr_551_defs : List String :=
  ["bus", "division concerned", "internal combustion engine motor vehicle", "levy", "manufacturer", "motor vehicle", "truck"]
def instr_551_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "3", 2, 4, "body"⟩]
def instr_551_externalRefs : List (String × String × Nat) :=
  [("body:3", "Diplomatic and Consular Privileges Ordinance, 1972", 962), ("body:4", "ACT-IV-1969", 87), ("body:4", "ACT-VII-1990", 228), ("body:4", "ACT-IV-1969", 87), ("body:4", "ACT-VII-1990", 228)]
def instr_551_defRefs : List (String × String × Nat) :=
  []
def instr_551 : Instr :=
  { code := "ACT-XIX-2025-2",
    title := "New Energy Vehicles Adoption Levy Act, 2025",
    year := 2025,
    sections := instr_551_sections,
    defs := instr_551_defs,
    internalRefs := instr_551_internalRefs,
    externalRefs := instr_551_externalRefs,
    defRefs := instr_551_defRefs }
theorem instr_551_missing_sec : internalMissingSectionFaults instr_551 = [] := by decide +kernel
theorem instr_551_omitted_sec : internalOmittedSectionFaults instr_551 = [] := by decide +kernel
theorem instr_551_missing_sub : internalMissingSubFaults instr_551 = [] := by decide +kernel
theorem instr_551_omitted_sub : internalOmittedSubFaults instr_551 = [] := by decide +kernel
theorem instr_551_external : externalFaults statuteIndex statuteIndexTree instr_551 = [("body:3", "Diplomatic and Consular Privileges Ordinance, 1972")] := by decide +kernel
theorem instr_551_defrefs : defRefFaults instr_551 = [] := by decide +kernel
theorem instr_551_dup_secs : duplicateSectionKeys instr_551 = [] := by decide +kernel
theorem instr_551_dup_subs : duplicateSubPaths instr_551 = [] := by decide +kernel
theorem instr_551_body_gaps : bodySectionGaps instr_551 = [] := by decide +kernel

-- ACT-LVIII-1973: Newspaper Employees (Conditions of Service) Act, 1973
def instr_552_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"ba", .inForce⟩, ⟨"def:division concerned", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:newspaper", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:newspaper employee", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:newspaper establishment", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Ordinance", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"gg", .inForce⟩, ⟨"def:Tribunal", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:wages", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "12A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "13A", .inForce, []⟩,
   ⟨"body", "13B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16A", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"prov", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21A", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/gg", .inForce⟩, ⟨"2/h", .inForce⟩]⟩,
   ⟨"body", "23A", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_552_defs : List String :=
  ["Board", "Commission", "division concerned", "newspaper", "newspaper employee", "newspaper establishment", "Ordinance", "prescribed", "Tribunal", "wages"]
def instr_552_internalRefs : List InternalRef :=
  [⟨"body:2", "9", "", 8, 3, "body"⟩, ⟨"body:2", "12A", "", 12, 5, "body"⟩, ⟨"body:8", "8", "2/a", 7, 2, "body"⟩, ⟨"body:8", "8", "2/b", 7, 3, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:12", "11", "", 10, 2, "body"⟩, ⟨"body:13", "13", "1/c", 13, 3, "body"⟩, ⟨"body:13", "13", "1", 13, 0, "body"⟩, ⟨"body:16", "11", "2", 10, 1, "body"⟩, ⟨"body:16", "16", "1", 18, 0, "body"⟩, ⟨"body:16", "16", "1", 18, 0, "body"⟩, ⟨"body:20", "11", "", 10, 2, "body"⟩, ⟨"body:20", "11", "", 10, 2, "body"⟩]
def instr_552_externalRefs : List (String × String × Nat) :=
  [("body:2", "Industrial Relations Ordinance, 1969", 962), ("body:2", "ACT-IV-1936", 84), ("body:5", "ACT-XIX-1925", 359), ("body:6", "ACT-XXV-1934", 550), ("body:8", "Medical and Dental Council Ordinance, 1962", 962), ("body:17", "ORD-VI-1968", 755), ("body:19", "ORD-X-1965", 776), ("body:21A", "ACT-XLV-1860", 399), ("body:24", "ACT-X-1897", 260)]
def instr_552_defRefs : List (String × String × Nat) :=
  []
def instr_552 : Instr :=
  { code := "ACT-LVIII-1973",
    title := "Newspaper Employees (Conditions of Service) Act, 1973",
    year := 1973,
    sections := instr_552_sections,
    defs := instr_552_defs,
    internalRefs := instr_552_internalRefs,
    externalRefs := instr_552_externalRefs,
    defRefs := instr_552_defRefs }
theorem instr_552_missing_sec : internalMissingSectionFaults instr_552 = [] := by decide +kernel
theorem instr_552_omitted_sec : internalOmittedSectionFaults instr_552 = [] := by decide +kernel
theorem instr_552_missing_sub : internalMissingSubFaults instr_552 = [] := by decide +kernel
theorem instr_552_omitted_sub : internalOmittedSubFaults instr_552 = [] := by decide +kernel
theorem instr_552_external : externalFaults statuteIndex statuteIndexTree instr_552 = [("body:2", "Industrial Relations Ordinance, 1969"), ("body:8", "Medical and Dental Council Ordinance, 1962")] := by decide +kernel
theorem instr_552_defrefs : defRefFaults instr_552 = [] := by decide +kernel
theorem instr_552_dup_secs : duplicateSectionKeys instr_552 = [] := by decide +kernel
theorem instr_552_dup_subs : duplicateSubPaths instr_552 = [] := by decide +kernel
theorem instr_552_body_gaps : bodySectionGaps instr_552 = [] := by decide +kernel

-- ORD-XI-1971: Newsprint Control Ordinance, 1971
def instr_553_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"def:daily newspaper", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:newspaper", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:newsprint", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩]
def instr_553_defs : List String :=
  ["daily newspaper", "newspaper", "newsprint"]
def instr_553_internalRefs : List InternalRef :=
  [⟨"body:5", "4", "a", 3, 0, "body"⟩, ⟨"body:5", "4", "c", 3, 2, "body"⟩, ⟨"body:5", "5", "3", 4, 7, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "2/b", 4, 3, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "2", 9, 2, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩]
def instr_553_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXIX-1977", 547)]
def instr_553_defRefs : List (String × String × Nat) :=
  []
def instr_553 : Instr :=
  { code := "ORD-XI-1971",
    title := "Newsprint Control Ordinance, 1971",
    year := 1971,
    sections := instr_553_sections,
    defs := instr_553_defs,
    internalRefs := instr_553_internalRefs,
    externalRefs := instr_553_externalRefs,
    defRefs := instr_553_defRefs }
theorem instr_553_missing_sec : internalMissingSectionFaults instr_553 = [] := by decide +kernel
theorem instr_553_omitted_sec : internalOmittedSectionFaults instr_553 = [] := by decide +kernel
theorem instr_553_missing_sub : internalMissingSubFaults instr_553 = [] := by decide +kernel
theorem instr_553_omitted_sub : internalOmittedSubFaults instr_553 = [] := by decide +kernel
theorem instr_553_external : externalFaults statuteIndex statuteIndexTree instr_553 = [] := by decide +kernel
theorem instr_553_defrefs : defRefFaults instr_553 = [] := by decide +kernel
theorem instr_553_dup_secs : duplicateSectionKeys instr_553 = [] := by decide +kernel
theorem instr_553_dup_subs : duplicateSubPaths instr_553 = [] := by decide +kernel
theorem instr_553_body_gaps : bodySectionGaps instr_553 = [] := by decide +kernel

-- ACT-XIII-2012: NFC Institute of Engineering and Technology Multan Act, 2012
def instr_554_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:affiliated college", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:college", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:constituent college", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Institute teacher", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:NFC Institute", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:Prochancellor", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Representation Committees", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Senate", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"y", .inForce⟩, ⟨"def:teachers", .inForce⟩, ⟨"z", .inForce⟩, ⟨"def:ViceChancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"xxxi", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩]
def instr_554_sections_1 : List Section :=
  [⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/o/i", .inForce⟩, ⟨"2/o/ii", .inForce⟩, ⟨"2/o/iii", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_554_sections : List Section :=
  instr_554_sections_0 ++ (instr_554_sections_1)
def instr_554_defs : List String :=
  ["Academic Council", "affiliated college", "Authority", "Chancellor", "college", "Commission", "constituent college", "Dean", "Department", "Director", "Faculty", "Government", "Institute", "Institute teacher", "NFC Institute", "prescribed", "Principal", "Prochancellor", "Representation Committees", "Review Panel", "Search Committee", "Senate", "rules", "Syndicate", "teachers", "ViceChancellor"]
def instr_554_internalRefs : List InternalRef :=
  [⟨"body:2", "16", "", 15, 14, "body"⟩, ⟨"body:2", "24", "", 23, 14, "body"⟩, ⟨"body:2", "8", "", 7, 8, "body"⟩, ⟨"body:2", "12", "", 11, 10, "body"⟩, ⟨"body:3", "40", "", 39, 1, "body"⟩, ⟨"body:3", "16", "", 15, 14, "body"⟩, ⟨"body:8", "19", "", 18, 0, "body"⟩, ⟨"body:17", "24", "", 23, 14, "body"⟩, ⟨"body:17", "17", "1/g", 16, 8, "body"⟩, ⟨"body:17", "17", "1/h", 16, 9, "body"⟩, ⟨"body:17", "17", "1/i", 16, 10, "body"⟩, ⟨"body:17", "17", "1/j", 16, 11, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "1/g", 16, 8, "body"⟩, ⟨"body:17", "17", "1/h", 16, 9, "body"⟩, ⟨"body:17", "17", "1/i", 16, 10, "body"⟩, ⟨"body:17", "17", "1/g", 16, 8, "body"⟩, ⟨"body:17", "17", "1/h", 16, 9, "body"⟩, ⟨"body:18", "26", "", 25, 19, "body"⟩, ⟨"body:18", "27", "", 26, 13, "body"⟩, ⟨"body:20", "24", "", 23, 14, "body"⟩, ⟨"body:20", "20", "1/c", 19, 3, "body"⟩, ⟨"body:22", "24", "", 23, 14, "body"⟩, ⟨"body:24", "17", "", 16, 23, "body"⟩, ⟨"body:24", "20", "", 19, 12, "body"⟩, ⟨"body:24", "22", "", 21, 14, "body"⟩, ⟨"body:26", "26", "1/a", 25, 1, "body"⟩, ⟨"body:26", "26", "1/l", 25, 12, "body"⟩, ⟨"body:27", "6", "1", 5, 0, "body"⟩, ⟨"body:39", "26", "", 25, 19, "body"⟩, ⟨"body:39", "27", "", 26, 13, "body"⟩]
def instr_554_externalRefs : List (String × String × Nat) :=
  [("body:2", "Higher Education Commission Act, 2002", 962), ("body:3", "Higher Education Commission Act, 2002", 962), ("body:21", "ACT-II-1882", 23), ("body:34", "ACT-XIX-1925", 359), ("body:44", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_554_defRefs : List (String × String × Nat) :=
  []
def instr_554 : Instr :=
  { code := "ACT-XIII-2012",
    title := "NFC Institute of Engineering and Technology Multan Act, 2012",
    year := 2012,
    sections := instr_554_sections,
    defs := instr_554_defs,
    internalRefs := instr_554_internalRefs,
    externalRefs := instr_554_externalRefs,
    defRefs := instr_554_defRefs }
theorem instr_554_missing_sec : internalMissingSectionFaults instr_554 = [] := by decide +kernel
theorem instr_554_omitted_sec : internalOmittedSectionFaults instr_554 = [] := by decide +kernel
theorem instr_554_missing_sub : internalMissingSubFaults instr_554 = [] := by decide +kernel
theorem instr_554_omitted_sub : internalOmittedSubFaults instr_554 = [] := by decide +kernel
theorem instr_554_external : externalFaults statuteIndex statuteIndexTree instr_554 = [("body:2", "Higher Education Commission Act, 2002"), ("body:3", "Higher Education Commission Act, 2002"), ("body:44", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_554_defrefs : defRefFaults instr_554 = [] := by decide +kernel
theorem instr_554_dup_secs : duplicateSectionKeys instr_554 = [] := by decide +kernel
def instr_554_dup_subs_expected_0 : List (String × String) := []
theorem instr_554_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_554_sections_0, [], [], [], []⟩ = instr_554_dup_subs_expected_0 := by decide +kernel
def instr_554_dup_subs_expected_1 : List (String × String) := []
theorem instr_554_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_554_sections_1, [], [], [], []⟩ = instr_554_dup_subs_expected_1 := by decide +kernel
theorem instr_554_dup_subs : duplicateSubPaths instr_554 = instr_554_dup_subs_expected_0 ++ (instr_554_dup_subs_expected_1) := ((splitDupSub instr_554_sections_0 (instr_554_sections_1)).trans (appEq instr_554_dup_subs_0 instr_554_dup_subs_1))
theorem instr_554_body_gaps : bodySectionGaps instr_554 = [] := by decide +kernel

-- ACT-XXI-2026: Nippon Institute of Advanced Sciences Act, 2026
def instr_555_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Chairperson", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:Company", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:Constituent College", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:department", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:faculty", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:NIAS", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:Institute teacher", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:Patron", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:Pro vice-Chancellor", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:Representation Committees", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:teachers", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"c", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"8/d", .inForce⟩, ⟨"8/e", .inForce⟩, ⟨"8/f", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/a", .inForce⟩, ⟨"10/b", .inForce⟩, ⟨"10/c", .inForce⟩, ⟨"10/d", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/j", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/i/ii", .inForce⟩, ⟨"3/i/iii", .inForce⟩, ⟨"3/i/iv", .inForce⟩, ⟨"3/i/v", .inForce⟩, ⟨"3/i/vi", .inForce⟩, ⟨"3/i/vii", .inForce⟩, ⟨"3/i/viii", .inForce⟩, ⟨"3/i/ix", .inForce⟩, ⟨"3/i/i", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_555_sections_1 : List Section :=
  [⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/n/i", .inForce⟩, ⟨"2/n/ii", .inForce⟩, ⟨"2/n/iii", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩]
def instr_555_sections_2 : List Section :=
  [⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, []⟩]
def instr_555_sections : List Section :=
  instr_555_sections_0 ++ (instr_555_sections_1 ++ (instr_555_sections_2))
def instr_555_defs : List String :=
  ["Board", "Chancellor", "Chairman", "Chairperson", "Council", "Company", "Commission", "Constituent College", "Dean", "department", "Director", "faculty", "Government", "NIAS", "Institute teacher", "Patron", "Prescribed", "Principal", "Pro vice-Chancellor", "Representation Committees", "Review Panel", "Search Committee", "Schedule", "Syndicate", "teachers", "Vice-Chancellor"]
def instr_555_internalRefs : List InternalRef :=
  [⟨"body:2", "20", "", 19, 15, "body"⟩, ⟨"body:2", "21", "", 20, 22, "body"⟩, ⟨"body:2", "28", "", 27, 13, "body"⟩, ⟨"body:9", "22", "", 21, 22, "body"⟩, ⟨"body:21", "28", "", 27, 13, "body"⟩, ⟨"body:21", "21", "1/f", 20, 6, "body"⟩, ⟨"body:21", "21", "1/g", 20, 7, "body"⟩, ⟨"body:21", "21", "1/h", 20, 8, "body"⟩, ⟨"body:21", "21", "1/i", 20, 9, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:21", "21", "1/f", 20, 6, "body"⟩, ⟨"body:21", "21", "1/g", 20, 7, "body"⟩, ⟨"body:21", "21", "1/h", 20, 8, "body"⟩, ⟨"body:21", "21", "1/f", 20, 6, "body"⟩, ⟨"body:21", "21", "1/g", 20, 7, "body"⟩, ⟨"body:22", "31", "", 30, 12, "body"⟩, ⟨"body:22", "32", "", 31, 0, "body"⟩, ⟨"body:24", "28", "", 27, 13, "body"⟩, ⟨"body:24", "24", "1/d", 23, 4, "body"⟩, ⟨"body:26", "28", "", 27, 13, "body"⟩, ⟨"body:30", "30", "1/a", 29, 1, "body"⟩, ⟨"body:30", "30", "1/i", 29, 9, "body"⟩, ⟨"body:31", "31", "1/f", 30, 6, "body"⟩, ⟨"body:31", "31", "1/h", 30, 8, "body"⟩]
def instr_555_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:3", "Higher Education Commission Act, 2002", 962), ("body:25", "ACT-II-1882", 23)]
def instr_555_defRefs : List (String × String × Nat) :=
  []
def instr_555 : Instr :=
  { code := "ACT-XXI-2026",
    title := "Nippon Institute of Advanced Sciences Act, 2026",
    year := 2026,
    sections := instr_555_sections,
    defs := instr_555_defs,
    internalRefs := instr_555_internalRefs,
    externalRefs := instr_555_externalRefs,
    defRefs := instr_555_defRefs }
theorem instr_555_missing_sec : internalMissingSectionFaults instr_555 = [] := by decide +kernel
theorem instr_555_omitted_sec : internalOmittedSectionFaults instr_555 = [] := by decide +kernel
theorem instr_555_missing_sub : internalMissingSubFaults instr_555 = [] := by decide +kernel
theorem instr_555_omitted_sub : internalOmittedSubFaults instr_555 = [] := by decide +kernel
theorem instr_555_external : externalFaults statuteIndex statuteIndexTree instr_555 = [("body:3", "Higher Education Commission Act, 2002")] := by decide +kernel
theorem instr_555_defrefs : defRefFaults instr_555 = [] := by decide +kernel
theorem instr_555_dup_secs : duplicateSectionKeys instr_555 = [] := by decide +kernel
def instr_555_dup_subs_expected_0 : List (String × String) := [("body:7", "c")]
theorem instr_555_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_555_sections_0, [], [], [], []⟩ = instr_555_dup_subs_expected_0 := by decide +kernel
def instr_555_dup_subs_expected_1 : List (String × String) := [("body:20", "2"), ("body:24", "1/c"), ("body:31", "1/c")]
theorem instr_555_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_555_sections_1, [], [], [], []⟩ = instr_555_dup_subs_expected_1 := by decide +kernel
def instr_555_dup_subs_expected_2 : List (String × String) := []
theorem instr_555_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_555_sections_2, [], [], [], []⟩ = instr_555_dup_subs_expected_2 := by decide +kernel
theorem instr_555_dup_subs : duplicateSubPaths instr_555 = instr_555_dup_subs_expected_0 ++ (instr_555_dup_subs_expected_1 ++ (instr_555_dup_subs_expected_2)) := ((splitDupSub instr_555_sections_0 (instr_555_sections_1 ++ (instr_555_sections_2))).trans (appEq instr_555_dup_subs_0 ((splitDupSub instr_555_sections_1 (instr_555_sections_2)).trans (appEq instr_555_dup_subs_1 instr_555_dup_subs_2))))
theorem instr_555_body_gaps : bodySectionGaps instr_555 = [] := by decide +kernel

-- ORD-LVIII-2000: Non-Performing Assets and Rehabilitation of Industrial Undertaking (Legal Proceedings) Ordinance, 2000
def instr_556_sections : List Section :=
  [⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:chief Executive", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:CIRC Ordinance", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Corporation", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:industrial undertaking", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:financial asset", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:financial institution", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:non-performing asset", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:obligor", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"i", .inForce⟩, ⟨"i/a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"i/b", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩]
def instr_556_defs : List String :=
  ["chief Executive", "CIRC Ordinance", "Corporation", "industrial undertaking", "financial asset", "financial institution", "non-performing asset", "obligor", "rules", "Schedule"]
def instr_556_internalRefs : List InternalRef :=
  [⟨"body:4", "6", "", 4, 7, "body"⟩, ⟨"body:4", "4", "2", 2, 3, "body"⟩, ⟨"body:4", "4", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "2", 2, 3, "body"⟩, ⟨"body:4", "4", "3", 2, 5, "body"⟩, ⟨"body:6", "6", "1", 4, 0, "body"⟩, ⟨"body:6", "6", "1", 4, 0, "body"⟩, ⟨"body:6", "6", "5", 4, 4, "body"⟩, ⟨"body:8", "6", "", 4, 7, "body"⟩, ⟨"body:8", "8", "3", 6, 3, "body"⟩, ⟨"body:9", "9", "1", 7, 0, "body"⟩, ⟨"body:10", "10", "1", 8, 0, "body"⟩, ⟨"body:10", "10", "2", 8, 1, "body"⟩, ⟨"body:10", "10", "3", 8, 2, "body"⟩, ⟨"body:10", "10", "6", 8, 5, "body"⟩, ⟨"body:18", "18", "1", 16, 0, "body"⟩]
def instr_556_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-L-2000", 708), ("body:4", "ACT-V-1908", 165), ("body:4", "Banking Companies (Recovery of Loans, Advances, Credits and Finances) Act, 1997", 962), ("body:4", "Companies Ordinance, 1984", 962), ("body:4", "ACT-V-1898", 164), ("body:4", "ORD-IX-1984", 704), ("body:4", "Banking Companies (Recovery of Loans, Advances, Credits and Finance) Act 1997", 962), ("body:5", "ACT-V-1908", 165), ("body:5", "ACT-V-1908", 165), ("body:5", "Code of Criminal Procedure, 1898", 962), ("body:5", "ORD-IX-1984", 704), ("body:5", "Banking Companies (Recovery of Loans, Advances, Credits and Finances) Act, 1997", 962), ("body:5", "Companies Ordinance, 1984", 962), ("body:6", "ACT-V-1908", 165), ("body:6", "Credits and Finances Act, 1997", 962), ("body:6", "Companies Ordinance, 1984", 962), ("body:6", "Companies Ordinance, 1984", 962), ("body:8", "ACT-V-1908", 165), ("body:8", "Companies Ordinance, 1984", 962), ("body:8", "Companies Ordinance, 1984", 962), ("body:8", "ORD-IX-1984", 704), ("body:8", "Banking Companies (Recovery of Loans, Advances, Credits and Finances) Act, 1997", 962), ("body:8", "Companies Ordinance, 1984", 962), ("body:8", "ORD-IX-1984", 704), ("body:9", "ACT-V-1908", 165), ("body:9", "Banking Companies (Recovery of Loans, Advances. Credits and Finances) Act, 1997", 962), ("body:9", "Companies Ordinance, 1984", 962), ("body:9", "ACT-V-1908", 165), ("body:9", "Companies Ordinance, 1984", 962), ("body:11", "Companies Ordinance 1984", 962), ("body:11", "Companies Ordinance, 1984", 962), ("body:11", "Companies Ordinance, 1984", 962)]
def instr_556_defRefs : List (String × String × Nat) :=
  []
def instr_556 : Instr :=
  { code := "ORD-LVIII-2000",
    title := "Non-Performing Assets and Rehabilitation of Industrial Undertaking (Legal Proceedings) Ordinance, 2000",
    year := 2000,
    sections := instr_556_sections,
    defs := instr_556_defs,
    internalRefs := instr_556_internalRefs,
    externalRefs := instr_556_externalRefs,
    defRefs := instr_556_defRefs }
theorem instr_556_missing_sec : internalMissingSectionFaults instr_556 = [] := by decide +kernel
theorem instr_556_omitted_sec : internalOmittedSectionFaults instr_556 = [] := by decide +kernel
theorem instr_556_missing_sub : internalMissingSubFaults instr_556 = [] := by decide +kernel
theorem instr_556_omitted_sub : internalOmittedSubFaults instr_556 = [] := by decide +kernel
theorem instr_556_external : externalFaults statuteIndex statuteIndexTree instr_556 = [("body:4", "Banking Companies (Recovery of Loans, Advances, Credits and Finances) Act, 1997"), ("body:4", "Companies Ordinance, 1984"), ("body:4", "Banking Companies (Recovery of Loans, Advances, Credits and Finance) Act 1997"), ("body:5", "Code of Criminal Procedure, 1898"), ("body:5", "Banking Companies (Recovery of Loans, Advances, Credits and Finances) Act, 1997"), ("body:5", "Companies Ordinance, 1984"), ("body:6", "Credits and Finances Act, 1997"), ("body:6", "Companies Ordinance, 1984"), ("body:6", "Companies Ordinance, 1984"), ("body:8", "Companies Ordinance, 1984"), ("body:8", "Companies Ordinance, 1984"), ("body:8", "Banking Companies (Recovery of Loans, Advances, Credits and Finances) Act, 1997"), ("body:8", "Companies Ordinance, 1984"), ("body:9", "Banking Companies (Recovery of Loans, Advances. Credits and Finances) Act, 1997"), ("body:9", "Companies Ordinance, 1984"), ("body:9", "Companies Ordinance, 1984"), ("body:11", "Companies Ordinance 1984"), ("body:11", "Companies Ordinance, 1984"), ("body:11", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_556_defrefs : defRefFaults instr_556 = [] := by decide +kernel
theorem instr_556_dup_secs : duplicateSectionKeys instr_556 = [] := by decide +kernel
theorem instr_556_dup_subs : duplicateSubPaths instr_556 = [("body:2", "1/a"), ("body:2", "1/b"), ("body:2", "1/c")] := by decide +kernel
theorem instr_556_body_gaps : bodySectionGaps instr_556 = [] := by decide +kernel

-- ACT-XIII-1915: North-West Frontier Constabulary Act, 1915
def instr_557_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:member of the Constabulary", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Commandant", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:active service", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "3A", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩, ⟨"u", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "22", .repealed, []⟩]
def instr_557_defs : List String :=
  ["member of the Constabulary", "Commandant", "active service"]
def instr_557_internalRefs : List InternalRef :=
  [⟨"body:3A", "3", "", 2, 0, "body"⟩, ⟨"body:6", "5", "1", 5, 0, "body"⟩, ⟨"body:7", "3A", "", 3, 0, "body"⟩, ⟨"body:7", "7", "2", 7, 1, "body"⟩, ⟨"body:8", "5", "", 5, 2, "body"⟩, ⟨"body:8", "5", "", 5, 2, "body"⟩, ⟨"body:8", "8", "1", 8, 0, "body"⟩, ⟨"body:8", "8", "2", 8, 13, "body"⟩, ⟨"body:10", "10", "1", 10, 0, "body"⟩, ⟨"body:10", "10", "2", 10, 6, "body"⟩, ⟨"body:12", "10", "", 10, 10, "body"⟩, ⟨"body:12", "10", "", 10, 10, "body"⟩, ⟨"body:21", "10", "", 10, 10, "body"⟩, ⟨"body:21", "12", "", 12, 5, "body"⟩]
def instr_557_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 399), ("body:17", "ACT-XXXIX-1952", 632), ("body:17", "ACT-VI-1953", 199), ("body:17", "ORD-XXXV-1961", 933), ("body:18", "ACT-V-1898", 164), ("body:19", "Code of Criminal Procedure, 1998", 962)]
def instr_557_defRefs : List (String × String × Nat) :=
  []
def instr_557 : Instr :=
  { code := "ACT-XIII-1915",
    title := "North-West Frontier Constabulary Act, 1915",
    year := 1915,
    sections := instr_557_sections,
    defs := instr_557_defs,
    internalRefs := instr_557_internalRefs,
    externalRefs := instr_557_externalRefs,
    defRefs := instr_557_defRefs }
theorem instr_557_missing_sec : internalMissingSectionFaults instr_557 = [] := by decide +kernel
theorem instr_557_omitted_sec : internalOmittedSectionFaults instr_557 = [] := by decide +kernel
theorem instr_557_missing_sub : internalMissingSubFaults instr_557 = [] := by decide +kernel
theorem instr_557_omitted_sub : internalOmittedSubFaults instr_557 = [] := by decide +kernel
theorem instr_557_external : externalFaults statuteIndex statuteIndexTree instr_557 = [("body:19", "Code of Criminal Procedure, 1998")] := by decide +kernel
theorem instr_557_defrefs : defRefFaults instr_557 = [] := by decide +kernel
theorem instr_557_dup_secs : duplicateSectionKeys instr_557 = [] := by decide +kernel
theorem instr_557_dup_subs : duplicateSubPaths instr_557 = [("body:17", "1"), ("body:17", "2")] := by decide +kernel
theorem instr_557_body_gaps : bodySectionGaps instr_557 = [] := by decide +kernel

-- ORD-XIX-1961: Notaries Ordinance, 1961
def instr_558_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:instrument", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Legal practitioner", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:notary", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Register", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩]
def instr_558_defs : List String :=
  ["instrument", "Legal practitioner", "notary", "prescribed", "Register"]
def instr_558_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 6, "body"⟩, ⟨"body:5", "4", "", 3, 6, "body"⟩, ⟨"body:5", "5", "1/b", 4, 2, "body"⟩, ⟨"body:5", "5", "2", 4, 3, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:9", "5", "", 4, 6, "body"⟩, ⟨"body:10", "4", "", 3, 6, "body"⟩, ⟨"body:11", "16", "", 15, 0, "body"⟩, ⟨"body:12", "9", "", 8, 2, "body"⟩, ⟨"body:15", "8", "", 7, 11, "body"⟩]
def instr_558_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXV-1973", 638), ("body:8", "ACT-XXVI-1881", 561), ("body:16", "ACT-XXVI-1881", 561)]
def instr_558_defRefs : List (String × String × Nat) :=
  []
def instr_558 : Instr :=
  { code := "ORD-XIX-1961",
    title := "Notaries Ordinance, 1961",
    year := 1961,
    sections := instr_558_sections,
    defs := instr_558_defs,
    internalRefs := instr_558_internalRefs,
    externalRefs := instr_558_externalRefs,
    defRefs := instr_558_defRefs }
theorem instr_558_missing_sec : internalMissingSectionFaults instr_558 = [] := by decide +kernel
theorem instr_558_omitted_sec : internalOmittedSectionFaults instr_558 = [] := by decide +kernel
theorem instr_558_missing_sub : internalMissingSubFaults instr_558 = [] := by decide +kernel
theorem instr_558_omitted_sub : internalOmittedSubFaults instr_558 = [] := by decide +kernel
theorem instr_558_external : externalFaults statuteIndex statuteIndexTree instr_558 = [] := by decide +kernel
theorem instr_558_defrefs : defRefFaults instr_558 = [] := by decide +kernel
theorem instr_558_dup_secs : duplicateSectionKeys instr_558 = [] := by decide +kernel
theorem instr_558_dup_subs : duplicateSubPaths instr_558 = [] := by decide +kernel
theorem instr_558_body_gaps : bodySectionGaps instr_558 = [] := by decide +kernel

-- ACT-X-1873: Oath Act, 1873
def instr_559_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .repealed, []⟩,
   ⟨"body", "16", .inForce, []⟩]
def instr_559_defs : List String :=
  []
def instr_559_internalRefs : List InternalRef :=
  [⟨"body:5", "6", "", 5, 2, "body"⟩, ⟨"body:7", "5", "", 4, 3, "body"⟩, ⟨"body:9", "8", "", 7, 0, "body"⟩, ⟨"body:12", "8", "", 7, 0, "body"⟩, ⟨"body:16", "3", "", 2, 0, "body"⟩, ⟨"body:16", "5", "", 4, 3, "body"⟩]
def instr_559_externalRefs : List (String × String × Nat) :=
  []
def instr_559_defRefs : List (String × String × Nat) :=
  []
def instr_559 : Instr :=
  { code := "ACT-X-1873",
    title := "Oath Act, 1873",
    year := 1873,
    sections := instr_559_sections,
    defs := instr_559_defs,
    internalRefs := instr_559_internalRefs,
    externalRefs := instr_559_externalRefs,
    defRefs := instr_559_defRefs }
theorem instr_559_missing_sec : internalMissingSectionFaults instr_559 = [] := by decide +kernel
theorem instr_559_omitted_sec : internalOmittedSectionFaults instr_559 = [] := by decide +kernel
theorem instr_559_missing_sub : internalMissingSubFaults instr_559 = [] := by decide +kernel
theorem instr_559_omitted_sub : internalOmittedSubFaults instr_559 = [] := by decide +kernel
theorem instr_559_external : externalFaults statuteIndex statuteIndexTree instr_559 = [] := by decide +kernel
theorem instr_559_defrefs : defRefFaults instr_559 = [] := by decide +kernel
theorem instr_559_dup_secs : duplicateSectionKeys instr_559 = [] := by decide +kernel
theorem instr_559_dup_subs : duplicateSubPaths instr_559 = [] := by decide +kernel
theorem instr_559_body_gaps : bodySectionGaps instr_559 = [] := by decide +kernel

-- ACT-XVI-1881: Obstructions in Fairways Act, 1881
def instr_560_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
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
   ⟨"body", "13", .inForce, []⟩]
def instr_560_defs : List String :=
  []
def instr_560_internalRefs : List InternalRef :=
  [⟨"body:3", "2", "", 1, 2, "body"⟩, ⟨"body:4", "2", "", 1, 2, "body"⟩, ⟨"body:9", "8", "", 7, 0, "body"⟩, ⟨"body:10", "2", "", 1, 2, "body"⟩, ⟨"body:10", "8", "", 7, 0, "body"⟩]
def instr_560_externalRefs : List (String × String × Nat) :=
  []
def instr_560_defRefs : List (String × String × Nat) :=
  []
def instr_560 : Instr :=
  { code := "ACT-XVI-1881",
    title := "Obstructions in Fairways Act, 1881",
    year := 1881,
    sections := instr_560_sections,
    defs := instr_560_defs,
    internalRefs := instr_560_internalRefs,
    externalRefs := instr_560_externalRefs,
    defRefs := instr_560_defRefs }
theorem instr_560_missing_sec : internalMissingSectionFaults instr_560 = [] := by decide +kernel
theorem instr_560_omitted_sec : internalOmittedSectionFaults instr_560 = [] := by decide +kernel
theorem instr_560_missing_sub : internalMissingSubFaults instr_560 = [] := by decide +kernel
theorem instr_560_omitted_sub : internalOmittedSubFaults instr_560 = [] := by decide +kernel
theorem instr_560_external : externalFaults statuteIndex statuteIndexTree instr_560 = [] := by decide +kernel
theorem instr_560_defrefs : defRefFaults instr_560 = [] := by decide +kernel
theorem instr_560_dup_secs : duplicateSectionKeys instr_560 = [] := by decide +kernel
theorem instr_560_dup_subs : duplicateSubPaths instr_560 = [] := by decide +kernel
theorem instr_560_body_gaps : bodySectionGaps instr_560 = [] := by decide +kernel

-- ACT-XIV-2025: Off the Grid (Captive Power Plants) Levy Act, 2025
def instr_561_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:agent", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:bulk-power consumer", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:captive power plant", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:distribution company", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:levy", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:LNG", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:natural gas", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:NEPRA", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"def:RLNG", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:self-power generation cost", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩]
def instr_561_defs : List String :=
  ["agent", "bulk-power consumer", "captive power plant", "distribution company", "levy", "LNG", "natural gas", "NEPRA", "prescribed", "RLNG", "rules", "Schedule", "self-power generation cost"]
def instr_561_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 2, "body"⟩, ⟨"body:3", "4", "", 3, 1, "body"⟩, ⟨"body:4", "3", "1", 2, 0, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩]
def instr_561_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XL-1997", 381), ("body:2", "ACT-XL-1997", 381), ("body:2", "ACT-XL-1997", 381), ("body:3", "ORD-XVII-2002", 844), ("body:3", "ORD-XVII-2002", 844), ("body:6", "ACT-V-2019-2", 186), ("body:7", "ORD-XLIX-2001", 824)]
def instr_561_defRefs : List (String × String × Nat) :=
  []
def instr_561 : Instr :=
  { code := "ACT-XIV-2025",
    title := "Off the Grid (Captive Power Plants) Levy Act, 2025",
    year := 2025,
    sections := instr_561_sections,
    defs := instr_561_defs,
    internalRefs := instr_561_internalRefs,
    externalRefs := instr_561_externalRefs,
    defRefs := instr_561_defRefs }
theorem instr_561_missing_sec : internalMissingSectionFaults instr_561 = [] := by decide +kernel
theorem instr_561_omitted_sec : internalOmittedSectionFaults instr_561 = [] := by decide +kernel
theorem instr_561_missing_sub : internalMissingSubFaults instr_561 = [] := by decide +kernel
theorem instr_561_omitted_sub : internalOmittedSubFaults instr_561 = [] := by decide +kernel
theorem instr_561_external : externalFaults statuteIndex statuteIndexTree instr_561 = [] := by decide +kernel
theorem instr_561_defrefs : defRefFaults instr_561 = [] := by decide +kernel
theorem instr_561_dup_secs : duplicateSectionKeys instr_561 = [] := by decide +kernel
theorem instr_561_dup_subs : duplicateSubPaths instr_561 = [] := by decide +kernel
theorem instr_561_body_gaps : bodySectionGaps instr_561 = [] := by decide +kernel

-- ORD-VIII-1979: Offence of Qazf (Enforcement of Hadd) Ordinance, 1979
def instr_562_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/kabair", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .omitted, []⟩,
   ⟨"body", "11", .omitted, []⟩,
   ⟨"body", "12", .omitted, []⟩,
   ⟨"body", "13", .omitted, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .omitted⟩]⟩,
   ⟨"body", "15", .omitted, []⟩,
   ⟨"body", "16", .omitted, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩]
def instr_562_defs : List String :=
  []
def instr_562_internalRefs : List InternalRef :=
  [⟨"body:7", "7", "1", 5, 0, "body"⟩, ⟨"body:14", "14", "1/a", 12, 1, "body"⟩, ⟨"body:14", "14", "1", 12, 0, "body"⟩, ⟨"body:17", "7", "", 5, 3, "body"⟩]
def instr_562_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-VII-1979", 765), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-V-1898", 164), ("body:6", "ACT-V-1898", 164), ("body:6", "ORD-VII-1979", 765), ("body:7", "ACT-V-1898", 164), ("body:17", "ACT-V-1898", 164)]
def instr_562_defRefs : List (String × String × Nat) :=
  []
def instr_562 : Instr :=
  { code := "ORD-VIII-1979",
    title := "Offence of Qazf (Enforcement of Hadd) Ordinance, 1979",
    year := 1979,
    sections := instr_562_sections,
    defs := instr_562_defs,
    internalRefs := instr_562_internalRefs,
    externalRefs := instr_562_externalRefs,
    defRefs := instr_562_defRefs }
theorem instr_562_missing_sec : internalMissingSectionFaults instr_562 = [] := by decide +kernel
theorem instr_562_omitted_sec : internalOmittedSectionFaults instr_562 = [] := by decide +kernel
theorem instr_562_missing_sub : internalMissingSubFaults instr_562 = [] := by decide +kernel
theorem instr_562_omitted_sub : internalOmittedSubFaults instr_562 = [] := by decide +kernel
theorem instr_562_external : externalFaults statuteIndex statuteIndexTree instr_562 = [] := by decide +kernel
theorem instr_562_defrefs : defRefFaults instr_562 = [] := by decide +kernel
theorem instr_562_dup_secs : duplicateSectionKeys instr_562 = [] := by decide +kernel
theorem instr_562_dup_subs : duplicateSubPaths instr_562 = [] := by decide +kernel
theorem instr_562_body_gaps : bodySectionGaps instr_562 = [4, 19] := by decide +kernel

-- ORD-VII-1979: Offence of Zina (Enforcement of Hudood) Ordinance,1979
def instr_563_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:adult", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"def:confession", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .omitted⟩, ⟨"d", .inForce⟩, ⟨"def:Muhsan", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"e", .omitted⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5A", .inForce, []⟩,
   ⟨"body", "6", .omitted, []⟩,
   ⟨"body", "7", .omitted, []⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .omitted⟩]⟩,
   ⟨"body", "10", .omitted, []⟩,
   ⟨"body", "11", .omitted, []⟩,
   ⟨"body", "12", .omitted, []⟩,
   ⟨"body", "13", .omitted, []⟩,
   ⟨"body", "14", .omitted, []⟩,
   ⟨"body", "15", .omitted, []⟩,
   ⟨"body", "16", .omitted, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .omitted, []⟩,
   ⟨"body", "19", .omitted, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .inForce⟩, ⟨"5", .omitted⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩]
def instr_563_defs : List String :=
  ["adult", "confession", "Muhsan"]
def instr_563_internalRefs : List InternalRef :=
  [⟨"body:5", "5", "2", 3, 3, "body"⟩, ⟨"body:5A", "5", "", 3, 7, "body"⟩, ⟨"body:17", "5", "", 3, 7, "body"⟩]
def instr_563_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:5A", "ACT-V-1898", 164), ("body:5A", "ACT-XLV-1860", 399), ("body:20", "ACT-V-1898", 164)]
def instr_563_defRefs : List (String × String × Nat) :=
  []
def instr_563 : Instr :=
  { code := "ORD-VII-1979",
    title := "Offence of Zina (Enforcement of Hudood) Ordinance,1979",
    year := 1979,
    sections := instr_563_sections,
    defs := instr_563_defs,
    internalRefs := instr_563_internalRefs,
    externalRefs := instr_563_externalRefs,
    defRefs := instr_563_defRefs }
theorem instr_563_missing_sec : internalMissingSectionFaults instr_563 = [] := by decide +kernel
theorem instr_563_omitted_sec : internalOmittedSectionFaults instr_563 = [] := by decide +kernel
theorem instr_563_missing_sub : internalMissingSubFaults instr_563 = [] := by decide +kernel
theorem instr_563_omitted_sub : internalOmittedSubFaults instr_563 = [] := by decide +kernel
theorem instr_563_external : externalFaults statuteIndex statuteIndexTree instr_563 = [] := by decide +kernel
theorem instr_563_defrefs : defRefFaults instr_563 = [] := by decide +kernel
theorem instr_563_dup_secs : duplicateSectionKeys instr_563 = [] := by decide +kernel
theorem instr_563_dup_subs : duplicateSubPaths instr_563 = [] := by decide +kernel
theorem instr_563_body_gaps : bodySectionGaps instr_563 = [3] := by decide +kernel

-- ORD-VI-1979: Offences Against Property (Enforcement of Hudood) Ordinance, 1979
def instr_564_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:adult", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:authorised medical officer", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Hadd", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Hirz", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Imprisonment for life", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:tazir", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"kabair", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"a/v", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"g/ii", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩]
def instr_564_defs : List String :=
  ["adult", "authorised medical officer", "Hadd", "Hirz", "Imprisonment for life", "tazir"]
def instr_564_internalRefs : List InternalRef :=
  [⟨"body:2", "6", "", 5, 3, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "2", 8, 1, "body"⟩, ⟨"body:9", "9", "3", 8, 2, "body"⟩, ⟨"body:11", "11", "1/a", 10, 1, "body"⟩, ⟨"body:11", "11", "1/b", 10, 2, "body"⟩, ⟨"body:11", "11", "1/c", 10, 3, "body"⟩, ⟨"body:11", "11", "1/d", 10, 4, "body"⟩, ⟨"body:13", "7", "", 6, 5, "body"⟩, ⟨"body:16", "7", "", 6, 5, "body"⟩, ⟨"body:17", "9", "6", 8, 5, "body"⟩, ⟨"body:17", "9", "7", 8, 6, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "3", 16, 3, "body"⟩, ⟨"body:17", "17", "4", 16, 5, "body"⟩, ⟨"body:18", "10", "", 9, 16, "body"⟩, ⟨"body:18", "11", "", 10, 7, "body"⟩, ⟨"body:19", "12", "", 11, 2, "body"⟩, ⟨"body:20", "17", "", 16, 8, "body"⟩, ⟨"body:20", "7", "", 6, 5, "body"⟩, ⟨"body:24", "9", "", 8, 7, "body"⟩, ⟨"body:24", "17", "", 16, 8, "body"⟩, ⟨"body:24", "17", "", 16, 8, "body"⟩]
def instr_564_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-V-1898", 164), ("body:14", "ACT-XLV-1860", 399), ("body:20", "ACT-XLV-1860", 399), ("body:23", "ACT-XLV-1860", 399), ("body:24", "ACT-V-1898", 164), ("body:24", "ACT-V-1898", 164), ("body:24", "ACT-V-1898", 164), ("body:24", "ACT-V-1898", 164), ("body:24", "ACT-V-1898", 164)]
def instr_564_defRefs : List (String × String × Nat) :=
  [("body:19", "Hadd", 2)]
def instr_564 : Instr :=
  { code := "ORD-VI-1979",
    title := "Offences Against Property (Enforcement of Hudood) Ordinance, 1979",
    year := 1979,
    sections := instr_564_sections,
    defs := instr_564_defs,
    internalRefs := instr_564_internalRefs,
    externalRefs := instr_564_externalRefs,
    defRefs := instr_564_defRefs }
theorem instr_564_missing_sec : internalMissingSectionFaults instr_564 = [] := by decide +kernel
theorem instr_564_omitted_sec : internalOmittedSectionFaults instr_564 = [] := by decide +kernel
theorem instr_564_missing_sub : internalMissingSubFaults instr_564 = [] := by decide +kernel
theorem instr_564_omitted_sub : internalOmittedSubFaults instr_564 = [] := by decide +kernel
theorem instr_564_external : externalFaults statuteIndex statuteIndexTree instr_564 = [] := by decide +kernel
theorem instr_564_defrefs : defRefFaults instr_564 = [] := by decide +kernel
theorem instr_564_dup_secs : duplicateSectionKeys instr_564 = [] := by decide +kernel
theorem instr_564_dup_subs : duplicateSubPaths instr_564 = [] := by decide +kernel
theorem instr_564_body_gaps : bodySectionGaps instr_564 = [] := by decide +kernel

-- ORD-IX-1984: Offences in Respect of Banks (Special Courts) Ordinance, 1984
def instr_565_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"c/iv", .inForce⟩, ⟨"c/v", .inForce⟩, ⟨"c/vi", .inForce⟩, ⟨"c/vii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:scheduled offence", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Special Court", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10A", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩]
def instr_565_defs : List String :=
  ["Code", "scheduled offence", "Special Court"]
def instr_565_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 7, "body"⟩, ⟨"body:2", "2", "c/ii", 1, 9, "body"⟩, ⟨"body:2", "2", "c/iii", 1, 10, "body"⟩, ⟨"body:2", "2", "c/iv", 1, 11, "body"⟩, ⟨"body:2", "2", "c/v", 1, 12, "body"⟩, ⟨"body:2", "2", "c/ii", 1, 9, "body"⟩, ⟨"body:2", "2", "c/iii", 1, 10, "body"⟩, ⟨"body:4", "4", "2", 3, 1, "body"⟩, ⟨"body:4", "4", "3", 3, 2, "body"⟩, ⟨"body:4", "4", "4", 3, 3, "body"⟩, ⟨"body:4", "4", "3", 3, 2, "body"⟩, ⟨"body:4", "4", "4", 3, 3, "body"⟩, ⟨"body:5", "5", "4", 4, 3, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:6", "6", "3", 5, 2, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩]
def instr_565_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XIX-1974", 369), ("body:2", "ACT-XXXIII-1956", 617), ("body:2", "ACT-V-1873", 162), ("body:2", "ACT-V-1898", 164), ("body:6", "ACT-XLV-1860", 399)]
def instr_565_defRefs : List (String × String × Nat) :=
  []
def instr_565 : Instr :=
  { code := "ORD-IX-1984",
    title := "Offences in Respect of Banks (Special Courts) Ordinance, 1984",
    year := 1984,
    sections := instr_565_sections,
    defs := instr_565_defs,
    internalRefs := instr_565_internalRefs,
    externalRefs := instr_565_externalRefs,
    defRefs := instr_565_defRefs }
theorem instr_565_missing_sec : internalMissingSectionFaults instr_565 = [] := by decide +kernel
theorem instr_565_omitted_sec : internalOmittedSectionFaults instr_565 = [] := by decide +kernel
theorem instr_565_missing_sub : internalMissingSubFaults instr_565 = [] := by decide +kernel
theorem instr_565_omitted_sub : internalOmittedSubFaults instr_565 = [] := by decide +kernel
theorem instr_565_external : externalFaults statuteIndex statuteIndexTree instr_565 = [] := by decide +kernel
theorem instr_565_defrefs : defRefFaults instr_565 = [] := by decide +kernel
theorem instr_565_dup_secs : duplicateSectionKeys instr_565 = [] := by decide +kernel
theorem instr_565_dup_subs : duplicateSubPaths instr_565 = [] := by decide +kernel
theorem instr_565_body_gaps : bodySectionGaps instr_565 = [] := by decide +kernel

-- ACT-XIX-1923: Official Secrets Act, 1923
def instr_566_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"def:appropriate Government", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:document", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"def:intelligence agency", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:model", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:Munitions of war", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:photograph", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:prohibited place", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"8/d", .inForce⟩, ⟨"8/prov", .inForce⟩, ⟨"8/e", .inForce⟩, ⟨"8/f", .inForce⟩, ⟨"8A", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:sketch", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:Superintendent of Police", .inForce⟩, ⟨"11", .inForce⟩, ⟨"def:unauthorized access", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "3A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .omitted⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12A", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩]
def instr_566_defs : List String :=
  ["appropriate Government", "document", "intelligence agency", "model", "Munitions of war", "photograph", "prohibited place", "sketch", "Superintendent of Police", "unauthorized access"]
def instr_566_internalRefs : List InternalRef :=
  [⟨"body:2", "2", "8/c", 1, 19, "body"⟩, ⟨"body:2", "2", "8/d", 1, 20, "body"⟩, ⟨"body:3A", "3A", "1", 3, 0, "body"⟩, ⟨"body:4", "3", "", 2, 11, "body"⟩, ⟨"body:5", "5", "1/a", 5, 1, "body"⟩, ⟨"body:6", "3", "2", 2, 7, "body"⟩, ⟨"body:6A", "6A", "1", 7, 0, "body"⟩, ⟨"body:6A", "6A", "1", 7, 0, "body"⟩, ⟨"body:6A", "6A", "2", 7, 1, "body"⟩, ⟨"body:8", "3", "", 2, 11, "body"⟩, ⟨"body:8", "3", "", 2, 11, "body"⟩, ⟨"body:8", "9", "", 10, 0, "body"⟩, ⟨"body:10", "3", "", 2, 11, "body"⟩, ⟨"body:10", "3", "", 2, 11, "body"⟩, ⟨"body:10", "9", "", 10, 0, "body"⟩, ⟨"body:11", "11", "2", 12, 1, "body"⟩, ⟨"body:12", "3", "", 2, 11, "body"⟩, ⟨"body:12", "3", "", 2, 11, "body"⟩, ⟨"body:12", "9", "", 10, 0, "body"⟩, ⟨"body:12", "5", "1/a", 5, 1, "body"⟩, ⟨"body:12", "5", "1/b", 5, 2, "body"⟩, ⟨"body:12", "6", "1/a", 6, 1, "body"⟩, ⟨"body:12A", "13", "", 15, 6, "body"⟩, ⟨"body:12A", "12A", "1", 14, 0, "body"⟩, ⟨"body:13", "3", "", 2, 11, "body"⟩, ⟨"body:13", "3", "", 2, 11, "body"⟩, ⟨"body:13", "9", "", 10, 0, "body"⟩, ⟨"body:13", "5", "1/a", 5, 1, "body"⟩, ⟨"body:13", "5", "1/b", 5, 2, "body"⟩]
def instr_566_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:13", "ORD-I-1943", 666)]
def instr_566_defRefs : List (String × String × Nat) :=
  []
def instr_566 : Instr :=
  { code := "ACT-XIX-1923",
    title := "Official Secrets Act, 1923",
    year := 1923,
    sections := instr_566_sections,
    defs := instr_566_defs,
    internalRefs := instr_566_internalRefs,
    externalRefs := instr_566_externalRefs,
    defRefs := instr_566_defRefs }
theorem instr_566_missing_sec : internalMissingSectionFaults instr_566 = [] := by decide +kernel
theorem instr_566_omitted_sec : internalOmittedSectionFaults instr_566 = [] := by decide +kernel
theorem instr_566_missing_sub : internalMissingSubFaults instr_566 = [] := by decide +kernel
theorem instr_566_omitted_sub : internalOmittedSubFaults instr_566 = [] := by decide +kernel
theorem instr_566_external : externalFaults statuteIndex statuteIndexTree instr_566 = [("body:2", "the Constitution")] := by decide +kernel
theorem instr_566_defrefs : defRefFaults instr_566 = [] := by decide +kernel
theorem instr_566_dup_secs : duplicateSectionKeys instr_566 = [] := by decide +kernel
theorem instr_566_dup_subs : duplicateSubPaths instr_566 = [] := by decide +kernel
theorem instr_566_body_gaps : bodySectionGaps instr_566 = [] := by decide +kernel

-- ACT-II-1913: Official Trustee's Act, 1913
def instr_567_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:the Government", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:Prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "32A", .omitted, []⟩,
   ⟨"body", "33", .repealed, []⟩]
def instr_567_defs : List String :=
  ["the Government", "Prescribed"]
def instr_567_internalRefs : List InternalRef :=
  [⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:30", "20", "", 19, 6, "body"⟩]
def instr_567_externalRefs : List (String × String × Nat) :=
  [("body:10", "ACT-II-1882", 23), ("body:16", "ACT-V-1908", 165), ("body:17", "Official Trustees Act, 1864", 962), ("body:20", "ACT-V-1908", 165), ("body:20", "ACT-XLV-1860", 399), ("body:22", "ACT-II-1882", 23), ("body:32", "ACT-XVI-1908", 433)]
def instr_567_defRefs : List (String × String × Nat) :=
  []
def instr_567 : Instr :=
  { code := "ACT-II-1913",
    title := "Official Trustee's Act, 1913",
    year := 1913,
    sections := instr_567_sections,
    defs := instr_567_defs,
    internalRefs := instr_567_internalRefs,
    externalRefs := instr_567_externalRefs,
    defRefs := instr_567_defRefs }
theorem instr_567_missing_sec : internalMissingSectionFaults instr_567 = [] := by decide +kernel
theorem instr_567_omitted_sec : internalOmittedSectionFaults instr_567 = [] := by decide +kernel
theorem instr_567_missing_sub : internalMissingSubFaults instr_567 = [] := by decide +kernel
theorem instr_567_omitted_sub : internalOmittedSubFaults instr_567 = [] := by decide +kernel
theorem instr_567_external : externalFaults statuteIndex statuteIndexTree instr_567 = [("body:17", "Official Trustees Act, 1864")] := by decide +kernel
theorem instr_567_defrefs : defRefFaults instr_567 = [] := by decide +kernel
theorem instr_567_dup_secs : duplicateSectionKeys instr_567 = [] := by decide +kernel
theorem instr_567_dup_subs : duplicateSubPaths instr_567 = [] := by decide +kernel
theorem instr_567_body_gaps : bodySectionGaps instr_567 = [] := by decide +kernel

-- ORD-XXVIII-2001: Oil and Gas Development Corporation (Re-Organization) Ordinance, 2001
def instr_568_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Company", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Corporation", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:effective date", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:OGDC Ordinance", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩]⟩]
def instr_568_defs : List String :=
  ["Company", "Corporation", "effective date", "OGDC Ordinance"]
def instr_568_internalRefs : List InternalRef :=
  [⟨"body:5", "5", "1", 4, 0, "body"⟩]
def instr_568_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Oil and Gas Development Corporation Ordinance, 1961", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Oil and Gas Development Corporation Ordinance, 1961", 962), ("body:3", "Companies Ordinance, 1984", 962), ("body:7", "Oil and Gas Development Corporation Ordinance, 1961", 962)]
def instr_568_defRefs : List (String × String × Nat) :=
  []
def instr_568 : Instr :=
  { code := "ORD-XXVIII-2001",
    title := "Oil and Gas Development Corporation (Re-Organization) Ordinance, 2001",
    year := 2001,
    sections := instr_568_sections,
    defs := instr_568_defs,
    internalRefs := instr_568_internalRefs,
    externalRefs := instr_568_externalRefs,
    defRefs := instr_568_defRefs }
theorem instr_568_missing_sec : internalMissingSectionFaults instr_568 = [] := by decide +kernel
theorem instr_568_omitted_sec : internalOmittedSectionFaults instr_568 = [] := by decide +kernel
theorem instr_568_missing_sub : internalMissingSubFaults instr_568 = [] := by decide +kernel
theorem instr_568_omitted_sub : internalOmittedSubFaults instr_568 = [] := by decide +kernel
theorem instr_568_external : externalFaults statuteIndex statuteIndexTree instr_568 = [("body:2", "Companies Ordinance, 1984"), ("body:2", "Oil and Gas Development Corporation Ordinance, 1961"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Oil and Gas Development Corporation Ordinance, 1961"), ("body:3", "Companies Ordinance, 1984"), ("body:7", "Oil and Gas Development Corporation Ordinance, 1961")] := by decide +kernel
theorem instr_568_defrefs : defRefFaults instr_568 = [] := by decide +kernel
theorem instr_568_dup_secs : duplicateSectionKeys instr_568 = [] := by decide +kernel
theorem instr_568_dup_subs : duplicateSubPaths instr_568 = [] := by decide +kernel
theorem instr_568_body_gaps : bodySectionGaps instr_568 = [] := by decide +kernel

-- ORD-V-2026: Oil and Gas Regulatory Authority (Amendment) Ordinance, 2026
def instr_569_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"ii", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩]
def instr_569_defs : List String :=
  []
def instr_569_internalRefs : List InternalRef :=
  []
def instr_569_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XVII-2002", 844)]
def instr_569_defRefs : List (String × String × Nat) :=
  []
def instr_569 : Instr :=
  { code := "ORD-V-2026",
    title := "Oil and Gas Regulatory Authority (Amendment) Ordinance, 2026",
    year := 2026,
    sections := instr_569_sections,
    defs := instr_569_defs,
    internalRefs := instr_569_internalRefs,
    externalRefs := instr_569_externalRefs,
    defRefs := instr_569_defRefs }
theorem instr_569_missing_sec : internalMissingSectionFaults instr_569 = [] := by decide +kernel
theorem instr_569_omitted_sec : internalOmittedSectionFaults instr_569 = [] := by decide +kernel
theorem instr_569_missing_sub : internalMissingSubFaults instr_569 = [] := by decide +kernel
theorem instr_569_omitted_sub : internalOmittedSubFaults instr_569 = [] := by decide +kernel
theorem instr_569_external : externalFaults statuteIndex statuteIndexTree instr_569 = [] := by decide +kernel
theorem instr_569_defrefs : defRefFaults instr_569 = [] := by decide +kernel
theorem instr_569_dup_secs : duplicateSectionKeys instr_569 = [] := by decide +kernel
theorem instr_569_dup_subs : duplicateSubPaths instr_569 = [] := by decide +kernel
theorem instr_569_body_gaps : bodySectionGaps instr_569 = [] := by decide +kernel

-- ORD-XVII-2002: Oil and Gas Regulatory Authority (OGRA) Ordinance , 2002
def instr_570_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:CNG", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:consumer", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:crude oil", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:decision", .inForce⟩, ⟨"def:decide", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:distribution", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:facility", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:financial year", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:installation", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:licence", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:licensee", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:LPG", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:LNG", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:marketing of refined oil products", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:natural gas", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:NGRA", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:NGRA Ordinance", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:offshore area", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:oil", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:petroleum", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:petroleum rights", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:pipeline", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:policy guidelines", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:prescribe", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:public emergency", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"def:record", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"def:refined oil products", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"def:refinery", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"def:regulated activity", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"def:retail consumer for natural gas", .inForce⟩, ⟨"xxxv", .inForce⟩, ⟨"def:retail consumer for oil", .inForce⟩, ⟨"xxxva", .inForce⟩, ⟨"def:RLNG", .inForce⟩, ⟨"xxxvi", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"xxxvii", .inForce⟩, ⟨"def:sale", .inForce⟩, ⟨"xxxviii", .inForce⟩, ⟨"def:strategic petroleum storage", .inForce⟩, ⟨"xxxix", .inForce⟩, ⟨"def:tariff", .inForce⟩, ⟨"xl", .inForce⟩, ⟨"def:transmission", .inForce⟩, ⟨"xli", .inForce⟩, ⟨"def:transportation", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/j/i", .inForce⟩, ⟨"2/j/ii", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/r/i", .inForce⟩, ⟨"2/r/ii", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/y", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩, ⟨"6/f", .inForce⟩, ⟨"6/g", .inForce⟩, ⟨"6/h", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_570_sections_1 : List Section :=
  [⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43A", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "43B", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"2/c/iii", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_570_sections : List Section :=
  instr_570_sections_0 ++ (instr_570_sections_1)
def instr_570_defs : List String :=
  ["Authority", "Chairman", "CNG", "consumer", "crude oil", "decision", "decide", "distribution", "facility", "financial year", "installation", "licence", "licensee", "LPG", "LNG", "marketing of refined oil products", "Member", "natural gas", "NGRA", "NGRA Ordinance", "offshore area", "oil", "person", "petroleum", "petroleum rights", "pipeline", "policy guidelines", "prescribe", "public emergency", "record", "refined oil products", "refinery", "regulated activity", "regulations", "retail consumer for natural gas", "retail consumer for oil", "RLNG", "rules", "sale", "strategic petroleum storage", "tariff", "transmission", "transportation"]
def instr_570_internalRefs : List InternalRef :=
  [⟨"body:1", "6", "", 5, 33, "body"⟩, ⟨"body:1", "23", "3", 22, 9, "body"⟩, ⟨"body:1", "44", "", 45, 17, "body"⟩, ⟨"body:1", "44", "", 45, 17, "body"⟩, ⟨"body:1", "23", "3", 22, 9, "body"⟩, ⟨"body:1", "44", "", 45, 17, "body"⟩, ⟨"body:1", "44", "", 45, 17, "body"⟩, ⟨"body:1", "1", "2", 0, 1, "body"⟩, ⟨"body:1", "1", "3", 0, 2, "body"⟩, ⟨"body:1", "1", "3", 0, 2, "body"⟩, ⟨"body:2", "3", "", 2, 16, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩, ⟨"body:5", "5", "3", 4, 2, "body"⟩, ⟨"body:5", "5", "6", 4, 7, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩, ⟨"body:5", "5", "3", 4, 2, "body"⟩, ⟨"body:5", "5", "4", 4, 3, "body"⟩, ⟨"body:6", "41", "", 40, 20, "body"⟩, ⟨"body:6", "42", "", 41, 11, "body"⟩, ⟨"body:6", "21", "", 20, 10, "body"⟩, ⟨"body:6", "6", "2/b", 5, 3, "body"⟩, ⟨"body:6", "6", "2/e", 5, 6, "body"⟩, ⟨"body:8", "43B", "", 44, 0, "body"⟩, ⟨"body:8", "23", "1", 22, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "2", 7, 1, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "2", 7, 1, "body"⟩, ⟨"body:8", "8", "3", 7, 2, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "2", 7, 1, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:12", "10", "", 9, 2, "body"⟩, ⟨"body:12", "12", "2", 11, 1, "body"⟩, ⟨"body:12", "12", "2", 11, 1, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:19", "38", "", 37, 2, "body"⟩, ⟨"body:21", "8", "", 7, 15, "body"⟩, ⟨"body:23", "23", "1", 22, 0, "body"⟩, ⟨"body:23", "23", "2", 22, 19, "body"⟩, ⟨"body:23", "23", "3", 22, 9, "body"⟩, ⟨"body:24", "24", "2", 23, 1, "body"⟩, ⟨"body:25", "25", "1/a", 24, 1, "body"⟩, ⟨"body:25", "25", "1/c", 24, 3, "body"⟩, ⟨"body:25", "25", "1/b", 24, 2, "body"⟩, ⟨"body:25", "25", "1/d", 24, 4, "body"⟩, ⟨"body:25", "25", "1", 24, 0, "body"⟩, ⟨"body:25", "25", "2", 24, 5, "body"⟩, ⟨"body:32", "32", "2", 31, 1, "body"⟩, ⟨"body:32", "32", "1", 31, 0, "body"⟩, ⟨"body:32", "32", "2", 31, 1, "body"⟩, ⟨"body:38", "38", "1", 37, 0, "body"⟩, ⟨"body:42", "10", "", 9, 2, "body"⟩, ⟨"body:44", "3", "", 2, 16, "body"⟩, ⟨"body:44", "5", "2", 4, 1, "body"⟩, ⟨"body:44", "5", "5", 4, 4, "body"⟩, ⟨"body:44", "43", "", 42, 2, "body"⟩, ⟨"body:44", "44", "2/b", 45, 3, "body"⟩, ⟨"body:44", "44", "2/a", 45, 2, "body"⟩]
def instr_570_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-I-2000", 673), ("body:2", "Territorial Waters and Maritime Zones Act, 1976", 962), ("body:2", "Regulation of Mines and Mineral Development (Government Control) Act, 1948", 962), ("body:8", "ORD-I-1967", 667), ("body:8", "ORD-XLIX-2001", 824), ("body:15", "ACT-LXXI-1973", 151), ("body:16", "ACT-XLV-1860", 399), ("body:17", "ORD-X-1961", 775), ("body:21", "Petroleum Products (Petroleum Development Levy) Ordinance, 1961", 962), ("body:33", "ACT-I-1894", 5), ("body:44", "ORD-I-2000", 673), ("body:46", "ORD-I-2000", 673)]
def instr_570_defRefs : List (String × String × Nat) :=
  []
def instr_570 : Instr :=
  { code := "ORD-XVII-2002",
    title := "Oil and Gas Regulatory Authority (OGRA) Ordinance , 2002",
    year := 2002,
    sections := instr_570_sections,
    defs := instr_570_defs,
    internalRefs := instr_570_internalRefs,
    externalRefs := instr_570_externalRefs,
    defRefs := instr_570_defRefs }
theorem instr_570_missing_sec : internalMissingSectionFaults instr_570 = [] := by decide +kernel
theorem instr_570_omitted_sec : internalOmittedSectionFaults instr_570 = [] := by decide +kernel
theorem instr_570_missing_sub : internalMissingSubFaults instr_570 = [("body:23", "23", "2")] := by decide +kernel
theorem instr_570_omitted_sub : internalOmittedSubFaults instr_570 = [] := by decide +kernel
theorem instr_570_external : externalFaults statuteIndex statuteIndexTree instr_570 = [("body:2", "Territorial Waters and Maritime Zones Act, 1976"), ("body:2", "Regulation of Mines and Mineral Development (Government Control) Act, 1948"), ("body:21", "Petroleum Products (Petroleum Development Levy) Ordinance, 1961")] := by decide +kernel
theorem instr_570_defrefs : defRefFaults instr_570 = [] := by decide +kernel
theorem instr_570_dup_secs : duplicateSectionKeys instr_570 = [] := by decide +kernel
def instr_570_dup_subs_expected_0 : List (String × String) := []
theorem instr_570_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_570_sections_0, [], [], [], []⟩ = instr_570_dup_subs_expected_0 := by decide +kernel
def instr_570_dup_subs_expected_1 : List (String × String) := [("body:23", "1/a"), ("body:23", "1/b"), ("body:23", "1/c"), ("body:23", "1/d"), ("body:44", "2/a"), ("body:44", "2/b"), ("body:44", "2/c")]
theorem instr_570_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_570_sections_1, [], [], [], []⟩ = instr_570_dup_subs_expected_1 := by decide +kernel
theorem instr_570_dup_subs : duplicateSubPaths instr_570 = instr_570_dup_subs_expected_0 ++ (instr_570_dup_subs_expected_1) := ((splitDupSub instr_570_sections_0 (instr_570_sections_1)).trans (appEq instr_570_dup_subs_0 instr_570_dup_subs_1))
theorem instr_570_body_gaps : bodySectionGaps instr_570 = [] := by decide +kernel

-- ACT-IX-1946: Oil Seeds Committee Act, 1946
def instr_571_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Collector", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:grower", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:mill", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩]⟩,
   ⟨"body", "4", .omitted, []⟩,
   ⟨"body", "5", .omitted, []⟩,
   ⟨"body", "6", .omitted, []⟩,
   ⟨"body", "7", .omitted, []⟩,
   ⟨"body", "8", .omitted, []⟩,
   ⟨"body", "9", .omitted, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "15", .omitted, []⟩,
   ⟨"body", "16", .omitted, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "17A", .inForce, []⟩,
   ⟨"body", "18", .omitted, []⟩,
   ⟨"body", "19", .inForce, []⟩]
def instr_571_defs : List String :=
  ["Collector", "grower", "mill", "prescribed"]
def instr_571_internalRefs : List InternalRef :=
  [⟨"body:11", "10", "", 9, 3, "body"⟩, ⟨"body:11", "3", "", 2, 4, "body"⟩, ⟨"body:11", "10", "1", 9, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:12", "11", "", 10, 4, "body"⟩, ⟨"body:12", "11", "", 10, 4, "body"⟩, ⟨"body:17A", "17", "", 16, 1, "body"⟩, ⟨"body:19", "17", "", 16, 1, "body"⟩]
def instr_571_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXV-1934", 550)]
def instr_571_defRefs : List (String × String × Nat) :=
  []
def instr_571 : Instr :=
  { code := "ACT-IX-1946",
    title := "Oil Seeds Committee Act, 1946",
    year := 1946,
    sections := instr_571_sections,
    defs := instr_571_defs,
    internalRefs := instr_571_internalRefs,
    externalRefs := instr_571_externalRefs,
    defRefs := instr_571_defRefs }
theorem instr_571_missing_sec : internalMissingSectionFaults instr_571 = [] := by decide +kernel
theorem instr_571_omitted_sec : internalOmittedSectionFaults instr_571 = [] := by decide +kernel
theorem instr_571_missing_sub : internalMissingSubFaults instr_571 = [] := by decide +kernel
theorem instr_571_omitted_sub : internalOmittedSubFaults instr_571 = [] := by decide +kernel
theorem instr_571_external : externalFaults statuteIndex statuteIndexTree instr_571 = [] := by decide +kernel
theorem instr_571_defrefs : defRefFaults instr_571 = [] := by decide +kernel
theorem instr_571_dup_secs : duplicateSectionKeys instr_571 = [] := by decide +kernel
theorem instr_571_dup_subs : duplicateSubPaths instr_571 = [] := by decide +kernel
theorem instr_571_body_gaps : bodySectionGaps instr_571 = [] := by decide +kernel

-- ACT-XV-1977: Organization of the Islamic Conference (Immunities and Privileges) Act, 1977
def instr_572_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .omitted, []⟩]
def instr_572_defs : List String :=
  []
def instr_572_internalRefs : List InternalRef :=
  []
def instr_572_externalRefs : List (String × String × Nat) :=
  []
def instr_572_defRefs : List (String × String × Nat) :=
  []
def instr_572 : Instr :=
  { code := "ACT-XV-1977",
    title := "Organization of the Islamic Conference (Immunities and Privileges) Act, 1977",
    year := 1977,
    sections := instr_572_sections,
    defs := instr_572_defs,
    internalRefs := instr_572_internalRefs,
    externalRefs := instr_572_externalRefs,
    defRefs := instr_572_defRefs }
theorem instr_572_missing_sec : internalMissingSectionFaults instr_572 = [] := by decide +kernel
theorem instr_572_omitted_sec : internalOmittedSectionFaults instr_572 = [] := by decide +kernel
theorem instr_572_missing_sub : internalMissingSubFaults instr_572 = [] := by decide +kernel
theorem instr_572_omitted_sub : internalOmittedSubFaults instr_572 = [] := by decide +kernel
theorem instr_572_external : externalFaults statuteIndex statuteIndexTree instr_572 = [] := by decide +kernel
theorem instr_572_defrefs : defRefFaults instr_572 = [] := by decide +kernel
theorem instr_572_dup_secs : duplicateSectionKeys instr_572 = [] := by decide +kernel
theorem instr_572_dup_subs : duplicateSubPaths instr_572 = [] := by decide +kernel
theorem instr_572_body_gaps : bodySectionGaps instr_572 = [] := by decide +kernel

-- ACT-XVI-2021: PAF Air War College Institute Act, 2021
def instr_573_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Advance Studies and Research Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:affiliated college", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Board of Faculty", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Board of Studies", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:constituent college", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:department", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Deputy President", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:faculty", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Finance and Planning Committee", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:institute", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:Patron", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:President", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:Representation Committee", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Selection Board", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:Senate", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"y", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"z", .inForce⟩, ⟨"def:teachers", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"xxxi", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩]
def instr_573_sections_1 : List Section :=
  [⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_573_sections : List Section :=
  instr_573_sections_0 ++ (instr_573_sections_1)
def instr_573_defs : List String :=
  ["Academic Council", "Advance Studies and Research Board", "affiliated college", "Authority", "Board of Faculty", "Board of Studies", "Chancellor", "Chairman", "Commission", "constituent college", "Dean", "department", "Deputy President", "faculty", "Finance and Planning Committee", "Government", "institute", "Patron", "President", "prescribed", "Representation Committee", "Selection Board", "Senate", "rules", "Syndicate", "teachers"]
def instr_573_internalRefs : List InternalRef :=
  [⟨"body:2", "16", "", 15, 12, "body"⟩, ⟨"body:8", "24", "1", 23, 0, "body"⟩, ⟨"body:8", "18", "", 17, 17, "body"⟩, ⟨"body:9", "18", "", 17, 17, "body"⟩, ⟨"body:17", "24", "", 23, 14, "body"⟩, ⟨"body:17", "17", "1/f", 16, 7, "body"⟩, ⟨"body:17", "17", "1/g", 16, 8, "body"⟩, ⟨"body:17", "17", "1/h", 16, 9, "body"⟩, ⟨"body:17", "17", "1/i", 16, 10, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "1/h", 16, 9, "body"⟩, ⟨"body:17", "17", "1/f", 16, 7, "body"⟩, ⟨"body:17", "17", "1/g", 16, 8, "body"⟩, ⟨"body:18", "26", "", 25, 18, "body"⟩, ⟨"body:20", "24", "", 23, 14, "body"⟩, ⟨"body:22", "24", "", 23, 14, "body"⟩, ⟨"body:24", "17", "", 16, 22, "body"⟩, ⟨"body:24", "20", "", 19, 12, "body"⟩, ⟨"body:24", "22", "", 21, 16, "body"⟩, ⟨"body:26", "26", "1/a", 25, 1, "body"⟩, ⟨"body:26", "26", "1/i", 25, 9, "body"⟩, ⟨"body:27", "6", "1", 5, 0, "body"⟩, ⟨"body:40", "26", "", 25, 18, "body"⟩, ⟨"body:40", "27", "", 26, 12, "body"⟩, ⟨"body:41", "17", "4", 16, 14, "body"⟩]
def instr_573_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-LIII-2002", 717), ("body:21", "ACT-II-1882", 23), ("body:34", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:35", "ACT-XIX-1925", 359)]
def instr_573_defRefs : List (String × String × Nat) :=
  []
def instr_573 : Instr :=
  { code := "ACT-XVI-2021",
    title := "PAF Air War College Institute Act, 2021",
    year := 2021,
    sections := instr_573_sections,
    defs := instr_573_defs,
    internalRefs := instr_573_internalRefs,
    externalRefs := instr_573_externalRefs,
    defRefs := instr_573_defRefs }
theorem instr_573_missing_sec : internalMissingSectionFaults instr_573 = [] := by decide +kernel
theorem instr_573_omitted_sec : internalOmittedSectionFaults instr_573 = [] := by decide +kernel
theorem instr_573_missing_sub : internalMissingSubFaults instr_573 = [] := by decide +kernel
theorem instr_573_omitted_sub : internalOmittedSubFaults instr_573 = [] := by decide +kernel
theorem instr_573_external : externalFaults statuteIndex statuteIndexTree instr_573 = [("body:34", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_573_defrefs : defRefFaults instr_573 = [] := by decide +kernel
theorem instr_573_dup_secs : duplicateSectionKeys instr_573 = [] := by decide +kernel
def instr_573_dup_subs_expected_0 : List (String × String) := [("body:18", "2/m")]
theorem instr_573_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_573_sections_0, [], [], [], []⟩ = instr_573_dup_subs_expected_0 := by decide +kernel
def instr_573_dup_subs_expected_1 : List (String × String) := []
theorem instr_573_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_573_sections_1, [], [], [], []⟩ = instr_573_dup_subs_expected_1 := by decide +kernel
theorem instr_573_dup_subs : duplicateSubPaths instr_573 = instr_573_dup_subs_expected_0 ++ (instr_573_dup_subs_expected_1) := ((splitDupSub instr_573_sections_0 (instr_573_sections_1)).trans (appEq instr_573_dup_subs_0 instr_573_dup_subs_1))
theorem instr_573_body_gaps : bodySectionGaps instr_573 = [] := by decide +kernel

-- ACT-XLVII-1950: Pakistan (Army and Air Force) Reserves Act, 1950
def instr_574_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, [⟨"def:prescribed", .inForce⟩, ⟨"def:Reserves", .inForce⟩, ⟨"def:reservist", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .omitted, []⟩,
   ⟨"body", "9", .omitted, []⟩]
def instr_574_defs : List String :=
  ["prescribed", "Reserves", "reservist"]
def instr_574_internalRefs : List InternalRef :=
  []
def instr_574_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-XXXIX-1952", 632), ("body:4", "ACT-VI-1953", 199)]
def instr_574_defRefs : List (String × String × Nat) :=
  []
def instr_574 : Instr :=
  { code := "ACT-XLVII-1950",
    title := "Pakistan (Army and Air Force) Reserves Act, 1950",
    year := 1950,
    sections := instr_574_sections,
    defs := instr_574_defs,
    internalRefs := instr_574_internalRefs,
    externalRefs := instr_574_externalRefs,
    defRefs := instr_574_defRefs }
theorem instr_574_missing_sec : internalMissingSectionFaults instr_574 = [] := by decide +kernel
theorem instr_574_omitted_sec : internalOmittedSectionFaults instr_574 = [] := by decide +kernel
theorem instr_574_missing_sub : internalMissingSubFaults instr_574 = [] := by decide +kernel
theorem instr_574_omitted_sub : internalOmittedSubFaults instr_574 = [] := by decide +kernel
theorem instr_574_external : externalFaults statuteIndex statuteIndexTree instr_574 = [] := by decide +kernel
theorem instr_574_defrefs : defRefFaults instr_574 = [] := by decide +kernel
theorem instr_574_dup_secs : duplicateSectionKeys instr_574 = [] := by decide +kernel
theorem instr_574_dup_subs : duplicateSubPaths instr_574 = [] := by decide +kernel
theorem instr_574_body_gaps : bodySectionGaps instr_574 = [] := by decide +kernel

-- ORD-XII-1948: Pakistan (Exchange of Prisoners) Ordinance, 1948
def instr_575_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"def:prison", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:prisoner", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:transferable prisoner", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:repatriated prisoner", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩]
def instr_575_defs : List String :=
  ["prison", "prisoner", "transferable prisoner", "repatriated prisoner", "prescribed"]
def instr_575_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "", 2, 1, "body"⟩, ⟨"body:5", "3", "", 2, 1, "body"⟩, ⟨"body:5", "3", "", 2, 1, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:8", "7", "", 6, 2, "body"⟩, ⟨"body:9", "8", "b", 7, 1, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "3", 8, 2, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "2", 10, 2, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:12", "12", "3", 11, 2, "body"⟩, ⟨"body:16", "11", "", 10, 5, "body"⟩, ⟨"body:17", "3", "", 2, 1, "body"⟩, ⟨"body:17", "7", "", 6, 2, "body"⟩, ⟨"body:18", "6", "", 5, 3, "body"⟩, ⟨"body:18", "9", "3", 8, 2, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩]
def instr_575_externalRefs : List (String × String × Nat) :=
  [("body:6", "Code of Criminal Procedure, 1908", 962), ("body:11", "ACT-V-1898", 164), ("body:16", "ACT-V-1898", 164)]
def instr_575_defRefs : List (String × String × Nat) :=
  []
def instr_575 : Instr :=
  { code := "ORD-XII-1948",
    title := "Pakistan (Exchange of Prisoners) Ordinance, 1948",
    year := 1948,
    sections := instr_575_sections,
    defs := instr_575_defs,
    internalRefs := instr_575_internalRefs,
    externalRefs := instr_575_externalRefs,
    defRefs := instr_575_defRefs }
theorem instr_575_missing_sec : internalMissingSectionFaults instr_575 = [] := by decide +kernel
theorem instr_575_omitted_sec : internalOmittedSectionFaults instr_575 = [] := by decide +kernel
theorem instr_575_missing_sub : internalMissingSubFaults instr_575 = [] := by decide +kernel
theorem instr_575_omitted_sub : internalOmittedSubFaults instr_575 = [] := by decide +kernel
theorem instr_575_external : externalFaults statuteIndex statuteIndexTree instr_575 = [("body:6", "Code of Criminal Procedure, 1908")] := by decide +kernel
theorem instr_575_defrefs : defRefFaults instr_575 = [] := by decide +kernel
theorem instr_575_dup_secs : duplicateSectionKeys instr_575 = [] := by decide +kernel
theorem instr_575_dup_subs : duplicateSubPaths instr_575 = [] := by decide +kernel
theorem instr_575_body_gaps : bodySectionGaps instr_575 = [] := by decide +kernel

-- ACT-IV-2013: Pakistan Academy of Letters' Act, 2013
def instr_576_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academy", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chairman of the Board", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chairman of the Academy", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Director-General", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:employees", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:secretary", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩, ⟨"u", .inForce⟩, ⟨"v", .inForce⟩, ⟨"w", .inForce⟩, ⟨"x", .inForce⟩, ⟨"y", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩]
def instr_576_defs : List String :=
  ["Academy", "Board", "Chairman of the Board", "Chairman of the Academy", "Director-General", "employees", "Member", "prescribed", "rules", "regulations", "secretary"]
def instr_576_internalRefs : List InternalRef :=
  [⟨"body:5", "12", "", 11, 25, "body"⟩]
def instr_576_externalRefs : List (String × String × Nat) :=
  [("body:14", "ACT-XLV-1860", 399)]
def instr_576_defRefs : List (String × String × Nat) :=
  []
def instr_576 : Instr :=
  { code := "ACT-IV-2013",
    title := "Pakistan Academy of Letters' Act, 2013",
    year := 2013,
    sections := instr_576_sections,
    defs := instr_576_defs,
    internalRefs := instr_576_internalRefs,
    externalRefs := instr_576_externalRefs,
    defRefs := instr_576_defRefs }
theorem instr_576_missing_sec : internalMissingSectionFaults instr_576 = [] := by decide +kernel
theorem instr_576_omitted_sec : internalOmittedSectionFaults instr_576 = [] := by decide +kernel
theorem instr_576_missing_sub : internalMissingSubFaults instr_576 = [] := by decide +kernel
theorem instr_576_omitted_sub : internalOmittedSubFaults instr_576 = [] := by decide +kernel
theorem instr_576_external : externalFaults statuteIndex statuteIndexTree instr_576 = [] := by decide +kernel
theorem instr_576_defrefs : defRefFaults instr_576 = [] := by decide +kernel
theorem instr_576_dup_secs : duplicateSectionKeys instr_576 = [] := by decide +kernel
theorem instr_576_dup_subs : duplicateSubPaths instr_576 = [] := by decide +kernel
theorem instr_576_body_gaps : bodySectionGaps instr_576 = [] := by decide +kernel

-- ORD-XXVIII-2000: Pakistan Aeronautical Complex Board Ordinance, 2000
def instr_577_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:factory", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:member", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩]
def instr_577_defs : List String :=
  ["Board", "Chairman", "factory", "member"]
def instr_577_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 3, "body"⟩]
def instr_577_externalRefs : List (String × String × Nat) :=
  []
def instr_577_defRefs : List (String × String × Nat) :=
  []
def instr_577 : Instr :=
  { code := "ORD-XXVIII-2000",
    title := "Pakistan Aeronautical Complex Board Ordinance, 2000",
    year := 2000,
    sections := instr_577_sections,
    defs := instr_577_defs,
    internalRefs := instr_577_internalRefs,
    externalRefs := instr_577_externalRefs,
    defRefs := instr_577_defRefs }
theorem instr_577_missing_sec : internalMissingSectionFaults instr_577 = [] := by decide +kernel
theorem instr_577_omitted_sec : internalOmittedSectionFaults instr_577 = [] := by decide +kernel
theorem instr_577_missing_sub : internalMissingSubFaults instr_577 = [] := by decide +kernel
theorem instr_577_omitted_sub : internalOmittedSubFaults instr_577 = [] := by decide +kernel
theorem instr_577_external : externalFaults statuteIndex statuteIndexTree instr_577 = [] := by decide +kernel
theorem instr_577_defrefs : defRefFaults instr_577 = [] := by decide +kernel
theorem instr_577_dup_secs : duplicateSectionKeys instr_577 = [] := by decide +kernel
theorem instr_577_dup_subs : duplicateSubPaths instr_577 = [] := by decide +kernel
theorem instr_577_body_gaps : bodySectionGaps instr_577 = [] := by decide +kernel

-- ORD-XXXVIII-1981: Pakistan Agricultural Research Council Ordinance, 1981
def instr_578_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:agriculture", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Executive Committee", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:President", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:research establishment", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/expl", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2A/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩]
def instr_578_defs : List String :=
  ["agriculture", "Board", "Chairman", "Council", "Executive Committee", "Prescribed", "President", "research establishment", "regulations", "rules"]
def instr_578_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 4, "body"⟩, ⟨"body:8", "8", "2", 7, 1, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:16", "16", "3", 15, 2, "body"⟩, ⟨"body:16", "16", "4", 15, 3, "body"⟩, ⟨"body:16", "16", "5", 15, 4, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩]
def instr_578_externalRefs : List (String × String × Nat) :=
  [("body:15", "ACT-XXVII-1940", 565), ("body:19", "ORD-X-1961", 775), ("body:20", "Business Profits Tax Act, 1947", 962), ("body:20", "Gift-tax Act, 1963", 962), ("body:20", "Wealth-tax Act, 1963", 962), ("body:20", "Income Tax Ordinance, 1979", 962), ("body:21", "ACT-II-1882", 23), ("body:27", "ACT-XLV-1860", 399), ("body:28", "Industrial Relations Ordinance, 1969", 962), ("body:30", "ACT-IX-1908", 106)]
def instr_578_defRefs : List (String × String × Nat) :=
  []
def instr_578 : Instr :=
  { code := "ORD-XXXVIII-1981",
    title := "Pakistan Agricultural Research Council Ordinance, 1981",
    year := 1981,
    sections := instr_578_sections,
    defs := instr_578_defs,
    internalRefs := instr_578_internalRefs,
    externalRefs := instr_578_externalRefs,
    defRefs := instr_578_defRefs }
theorem instr_578_missing_sec : internalMissingSectionFaults instr_578 = [] := by decide +kernel
theorem instr_578_omitted_sec : internalOmittedSectionFaults instr_578 = [] := by decide +kernel
theorem instr_578_missing_sub : internalMissingSubFaults instr_578 = [] := by decide +kernel
theorem instr_578_omitted_sub : internalOmittedSubFaults instr_578 = [] := by decide +kernel
theorem instr_578_external : externalFaults statuteIndex statuteIndexTree instr_578 = [("body:20", "Business Profits Tax Act, 1947"), ("body:20", "Gift-tax Act, 1963"), ("body:20", "Wealth-tax Act, 1963"), ("body:20", "Income Tax Ordinance, 1979"), ("body:28", "Industrial Relations Ordinance, 1969")] := by decide +kernel
theorem instr_578_defrefs : defRefFaults instr_578 = [] := by decide +kernel
theorem instr_578_dup_secs : duplicateSectionKeys instr_578 = [] := by decide +kernel
theorem instr_578_dup_subs : duplicateSubPaths instr_578 = [] := by decide +kernel
theorem instr_578_body_gaps : bodySectionGaps instr_578 = [] := by decide +kernel

-- ACT-VI-1953: Pakistan Air Force (PAF) Act, 1953
def instr_579_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"dd", .inForce⟩, ⟨"dd/i", .inForce⟩, ⟨"dd/ii", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "3A", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"i/a", .inForce⟩, ⟨"i/b", .inForce⟩, ⟨"i/c", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:aircraft", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:aircraft material", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Air Force", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Air Force custody", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Air Force law", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:Air Force reward", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:airman", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:air officer", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:air signal", .inForce⟩, ⟨"xa", .inForce⟩, ⟨"xb", .inForce⟩, ⟨"def:Chief of the Air Staff", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:civil offence", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:civil prison", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:court-martial", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:criminal court", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:enemy", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:the Forces", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:the Government", .inForce⟩, ⟨"xixa", .inForce⟩, ⟨"def:Islamic Law", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:Judge Advocate General", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:non-commissioned officer", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:notification", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:offence", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:officer", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:provost-marshal", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:regulation", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"def:unit", .inForce⟩, ⟨"xxx/a", .inForce⟩, ⟨"xxx/b", .inForce⟩, ⟨"xxx/c", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"def:Warrant officer", .inForce⟩, ⟨"xxxii", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "10A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10C", .inForce, []⟩,
   ⟨"body", "10D", .omitted, []⟩,
   ⟨"body", "10E", .omitted, []⟩,
   ⟨"body", "10F", .omitted, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, []⟩]
def instr_579_sections_1 : List Section :=
  [⟨"body", "52", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, []⟩,
   ⟨"body", "66", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, []⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, []⟩,
   ⟨"body", "75", .inForce, []⟩,
   ⟨"body", "76", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, []⟩,
   ⟨"body", "79", .inForce, []⟩,
   ⟨"body", "80", .inForce, []⟩,
   ⟨"body", "81", .inForce, []⟩,
   ⟨"body", "82", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"dd", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "85", .inForce, []⟩,
   ⟨"body", "86", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "87", .inForce, []⟩,
   ⟨"body", "88", .inForce, []⟩,
   ⟨"body", "89", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "90", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "92", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "93", .inForce, []⟩,
   ⟨"body", "94", .inForce, []⟩,
   ⟨"body", "95", .inForce, []⟩,
   ⟨"body", "96", .inForce, []⟩,
   ⟨"body", "97", .inForce, []⟩,
   ⟨"body", "98", .inForce, []⟩,
   ⟨"body", "99", .inForce, []⟩,
   ⟨"body", "100", .inForce, []⟩,
   ⟨"body", "101", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "102", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "103", .inForce, []⟩,
   ⟨"body", "104", .inForce, []⟩,
   ⟨"body", "105", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "106", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "106A", .inForce, []⟩,
   ⟨"body", "107", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "108", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "109", .inForce, []⟩,
   ⟨"body", "110", .inForce, []⟩,
   ⟨"body", "111", .inForce, []⟩,
   ⟨"body", "112", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "113", .inForce, []⟩,
   ⟨"body", "114", .inForce, []⟩,
   ⟨"body", "115", .inForce, []⟩,
   ⟨"body", "116", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "117", .inForce, []⟩,
   ⟨"body", "118", .inForce, []⟩,
   ⟨"body", "119", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "120", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "121", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "122", .inForce, []⟩,
   ⟨"body", "123", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "124", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "125", .omitted, []⟩,
   ⟨"body", "126", .inForce, []⟩,
   ⟨"body", "126A", .inForce, []⟩,
   ⟨"body", "127", .inForce, []⟩]
def instr_579_sections_2 : List Section :=
  [⟨"body", "128", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "129", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "130", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "131", .inForce, []⟩,
   ⟨"body", "132", .inForce, []⟩,
   ⟨"body", "133", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "134", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "135", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩]⟩,
   ⟨"body", "136", .omitted, []⟩,
   ⟨"body", "137", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "138", .inForce, []⟩,
   ⟨"body", "139", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "140", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "141", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "142", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "143", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "144", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "145", .inForce, []⟩,
   ⟨"body", "146", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"body", "147", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "148", .inForce, []⟩,
   ⟨"body", "149", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "150", .inForce, []⟩,
   ⟨"body", "151", .inForce, []⟩,
   ⟨"body", "152", .inForce, []⟩,
   ⟨"body", "153", .inForce, []⟩,
   ⟨"body", "154", .inForce, []⟩,
   ⟨"body", "155", .inForce, []⟩,
   ⟨"body", "156", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "157", .inForce, []⟩,
   ⟨"body", "158", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "159", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "160", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "161", .inForce, []⟩,
   ⟨"body", "162", .inForce, []⟩,
   ⟨"body", "162A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "162B", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "163", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "163A", .inForce, []⟩,
   ⟨"body", "163B", .inForce, []⟩,
   ⟨"body", "164", .inForce, []⟩,
   ⟨"body", "165", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "166", .inForce, []⟩,
   ⟨"body", "167", .inForce, []⟩,
   ⟨"body", "168", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "169", .inForce, []⟩,
   ⟨"body", "170", .inForce, []⟩,
   ⟨"body", "171", .inForce, []⟩,
   ⟨"body", "172", .inForce, []⟩,
   ⟨"body", "173", .inForce, []⟩,
   ⟨"body", "174", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "175", .inForce, []⟩,
   ⟨"body", "176", .inForce, []⟩,
   ⟨"body", "177", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "178", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "179", .inForce, []⟩,
   ⟨"body", "180", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "181", .inForce, []⟩,
   ⟨"body", "182", .inForce, []⟩,
   ⟨"body", "183", .inForce, []⟩,
   ⟨"body", "184", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "185", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "186", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "187", .inForce, []⟩,
   ⟨"body", "188", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "189", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "190", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "191", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "192", .inForce, []⟩,
   ⟨"body", "193", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "194", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "195", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "196", .inForce, []⟩,
   ⟨"body", "197", .inForce, []⟩,
   ⟨"body", "198", .inForce, []⟩,
   ⟨"body", "199", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "200", .inForce, []⟩,
   ⟨"body", "201", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:service and other debts in camp or quarters", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:representation", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:representative", .inForce⟩]⟩]
def instr_579_sections_3 : List Section :=
  [⟨"body", "202", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "203", .inForce, []⟩,
   ⟨"body", "204", .omitted, []⟩]
def instr_579_sections : List Section :=
  instr_579_sections_0 ++ (instr_579_sections_1 ++ (instr_579_sections_2 ++ (instr_579_sections_3)))
def instr_579_defs : List String :=
  ["aircraft", "aircraft material", "Air Force", "Air Force custody", "Air Force law", "Air Force reward", "airman", "air officer", "air signal", "Chief of the Air Staff", "civil offence", "civil prison", "court-martial", "criminal court", "enemy", "the Forces", "the Government", "Islamic Law", "Judge Advocate General", "non-commissioned officer", "notification", "offence", "officer", "prescribed", "provost-marshal", "regulation", "unit", "Warrant officer", "service and other debts in camp or quarters", "representation", "representative"]
def instr_579_internalRefs_0 : List InternalRef :=
  [⟨"body:3", "2", "a", 1, 0, "body"⟩, ⟨"body:3", "2", "b", 1, 1, "body"⟩, ⟨"body:3", "2", "c", 1, 2, "body"⟩, ⟨"body:3", "2", "e", 1, 7, "body"⟩, ⟨"body:3A", "2", "a", 1, 0, "body"⟩, ⟨"body:3A", "2", "b", 1, 1, "body"⟩, ⟨"body:3A", "2", "c", 1, 2, "body"⟩, ⟨"body:3A", "2", "d", 1, 3, "body"⟩, ⟨"body:4", "10A", "", 11, 2, "body"⟩, ⟨"body:5", "2", "d", 1, 3, "body"⟩, ⟨"body:6", "2", "d", 1, 3, "body"⟩, ⟨"body:7", "2", "d", 1, 3, "body"⟩, ⟨"body:7", "2", "d", 1, 3, "body"⟩, ⟨"body:10", "4", "i", 4, 0, "body"⟩, ⟨"body:14", "13", "", 19, 0, "body"⟩, ⟨"body:18", "10A", "", 11, 2, "body"⟩, ⟨"body:18", "10B", "", 12, 2, "body"⟩, ⟨"body:18", "10C", "", 13, 0, "body"⟩, ⟨"body:18", "10D", "", 14, 0, "body"⟩, ⟨"body:18", "10E", "", 15, 0, "body"⟩, ⟨"body:18", "10F", "", 16, 0, "body"⟩, ⟨"body:23", "23", "2", 29, 1, "body"⟩, ⟨"body:26", "26", "1", 32, 0, "body"⟩, ⟨"body:26", "26", "2", 32, 1, "body"⟩, ⟨"body:31", "28", "", 34, 0, "body"⟩, ⟨"body:31", "29", "", 35, 3, "body"⟩, ⟨"body:52", "52", "a", 58, 0, "body"⟩, ⟨"body:52", "52", "b", 58, 1, "body"⟩, ⟨"body:52", "52", "c", 58, 2, "body"⟩, ⟨"body:54", "54", "a", 60, 0, "body"⟩, ⟨"body:55", "54", "a", 60, 0, "body"⟩, ⟨"body:56", "26", "", 32, 5, "body"⟩, ⟨"body:56", "27", "", 33, 0, "body"⟩, ⟨"body:57", "57", "a", 63, 0, "body"⟩, ⟨"body:67", "34", "", 40, 15, "body"⟩, ⟨"body:67", "66", "", 72, 6, "body"⟩, ⟨"body:68", "34", "", 40, 15, "body"⟩, ⟨"body:68", "66", "", 72, 6, "body"⟩, ⟨"body:69", "34", "", 40, 15, "body"⟩, ⟨"body:69", "37", "", 43, 5, "body"⟩, ⟨"body:70", "34", "", 40, 15, "body"⟩, ⟨"body:70", "66", "", 72, 6, "body"⟩, ⟨"body:71", "72", "", 78, 3, "body"⟩, ⟨"body:71", "82", "", 88, 14, "body"⟩, ⟨"body:71", "86", "", 92, 5, "body"⟩, ⟨"body:71", "2", "dd", 1, 4, "body"⟩, ⟨"body:73", "71", "", 77, 6, "body"⟩, ⟨"body:74", "34", "", 40, 15, "body"⟩, ⟨"body:74", "70", "", 76, 0, "body"⟩, ⟨"body:74", "73", "", 79, 22, "body"⟩, ⟨"body:75", "73", "h", 79, 7, "body"⟩, ⟨"body:78", "73", "", 79, 22, "body"⟩, ⟨"body:81", "82", "", 88, 14, "body"⟩, ⟨"body:81", "86", "", 92, 5, "body"⟩, ⟨"body:82", "83", "", 89, 2, "body"⟩, ⟨"body:82", "84", "", 90, 6, "body"⟩, ⟨"body:82", "91", "g", 97, 6, "body"⟩, ⟨"body:83", "82", "", 88, 14, "body"⟩, ⟨"body:83", "34", "", 40, 15, "body"⟩, ⟨"body:83", "35", "", 41, 5, "body"⟩, ⟨"body:83", "36", "", 42, 7, "body"⟩, ⟨"body:83", "37", "", 43, 5, "body"⟩, ⟨"body:83", "38", "", 44, 2, "body"⟩, ⟨"body:83", "40", "", 46, 3, "body"⟩, ⟨"body:83", "42", "f", 48, 5, "body"⟩, ⟨"body:83", "34", "", 40, 15, "body"⟩, ⟨"body:83", "71", "", 77, 6, "body"⟩, ⟨"body:83", "83", "2", 89, 1, "body"⟩, ⟨"body:84", "82", "a", 88, 0, "body"⟩, ⟨"body:84", "82", "b", 88, 1, "body"⟩, ⟨"body:84", "82", "c", 88, 2, "body"⟩, ⟨"body:84", "82", "e", 88, 6, "body"⟩, ⟨"body:84", "82", "g", 88, 8, "body"⟩, ⟨"body:84", "82", "j", 88, 11, "body"⟩, ⟨"body:84", "84", "2/b", 90, 6, "body"⟩, ⟨"body:84", "84", "2/c", 90, 2, "body"⟩, ⟨"body:84", "84", "2/a", 90, 6, "body"⟩, ⟨"body:85", "82", "", 88, 14, "body"⟩, ⟨"body:86", "42", "e", 48, 4, "body"⟩, ⟨"body:86", "62", "", 68, 5, "body"⟩, ⟨"body:86", "63", "", 69, 3, "body"⟩, ⟨"body:86", "86", "a", 92, 0, "body"⟩, ⟨"body:87", "86", "", 92, 5, "body"⟩, ⟨"body:87", "89", "", 95, 2, "body"⟩, ⟨"body:88", "82", "", 88, 14, "body"⟩, ⟨"body:88", "86", "", 92, 5, "body"⟩, ⟨"body:88", "89", "", 95, 2, "body"⟩, ⟨"body:89", "87", "", 93, 0, "body"⟩, ⟨"body:89", "88", "", 94, 0, "body"⟩, ⟨"body:89", "82", "", 88, 14, "body"⟩, ⟨"body:90", "94", "", 100, 0, "body"⟩, ⟨"body:90", "86", "", 92, 5, "body"⟩, ⟨"body:90", "86", "", 92, 5, "body"⟩, ⟨"body:90", "86", "", 92, 5, "body"⟩, ⟨"body:90", "71", "", 77, 6, "body"⟩, ⟨"body:91", "94", "", 100, 0, "body"⟩, ⟨"body:91", "82", "", 88, 14, "body"⟩, ⟨"body:91", "82", "", 88, 14, "body"⟩, ⟨"body:91", "82", "", 88, 14, "body"⟩, ⟨"body:91", "86", "", 92, 5, "body"⟩, ⟨"body:91", "71", "", 77, 6, "body"⟩, ⟨"body:91", "82", "", 88, 14, "body"⟩, ⟨"body:92", "91", "a", 97, 0, "body"⟩, ⟨"body:92", "91", "b", 97, 1, "body"⟩, ⟨"body:93", "90", "b", 96, 1, "body"⟩, ⟨"body:93", "91", "", 97, 9, "body"⟩, ⟨"body:94", "90", "d", 96, 3, "body"⟩, ⟨"body:94", "90", "e", 96, 4, "body"⟩, ⟨"body:94", "90", "f", 96, 5, "body"⟩, ⟨"body:94", "90", "g", 96, 6, "body"⟩, ⟨"body:94", "90", "i", 96, 8, "body"⟩, ⟨"body:94", "91", "e", 97, 4, "body"⟩, ⟨"body:94", "91", "g", 97, 6, "body"⟩, ⟨"body:94", "91", "h", 97, 7, "body"⟩, ⟨"body:94", "91", "i", 97, 8, "body"⟩, ⟨"body:98", "90", "h", 96, 7, "body"⟩, ⟨"body:98", "91", "a", 97, 0, "body"⟩, ⟨"body:98", "97", "", 103, 0, "body"⟩, ⟨"body:100", "98", "", 104, 0, "body"⟩, ⟨"body:100", "99", "", 105, 0, "body"⟩, ⟨"body:100", "96", "", 102, 0, "body"⟩, ⟨"body:102", "102", "1", 108, 0, "body"⟩, ⟨"body:103", "101", "", 107, 3, "body"⟩, ⟨"body:107", "82", "", 88, 14, "body"⟩, ⟨"body:107", "107", "2", 114, 1, "body"⟩, ⟨"body:107", "107", "3", 114, 2, "body"⟩, ⟨"body:111", "109", "", 116, 0, "body"⟩, ⟨"body:111", "110", "", 117, 0, "body"⟩, ⟨"body:119", "82", "", 88, 14, "body"⟩, ⟨"body:119", "86", "", 92, 5, "body"⟩, ⟨"body:119", "161", "", 169, 0, "body"⟩, ⟨"body:119", "161", "", 169, 0, "body"⟩, ⟨"body:120", "37", "", 43, 5, "body"⟩, ⟨"body:120", "52", "", 58, 6, "body"⟩, ⟨"body:120", "71", "", 77, 6, "body"⟩, ⟨"body:120", "120", "2", 127, 1, "body"⟩, ⟨"body:120", "120", "1", 127, 0, "body"⟩, ⟨"body:120", "120", "1", 127, 0, "body"⟩, ⟨"body:121", "37", "", 43, 5, "body"⟩, ⟨"body:121", "52", "", 58, 6, "body"⟩, ⟨"body:121", "121", "3", 128, 3, "body"⟩, ⟨"body:121", "121", "4", 128, 4, "body"⟩, ⟨"body:121", "121", "2", 128, 2, "body"⟩, ⟨"body:121", "121", "2", 128, 2, "body"⟩, ⟨"body:123", "82", "", 88, 14, "body"⟩, ⟨"body:123", "86", "", 92, 5, "body"⟩, ⟨"body:134", "133", "", 141, 4, "body"⟩, ⟨"body:137", "52", "a", 58, 0, "body"⟩, ⟨"body:137", "52", "b", 58, 1, "body"⟩, ⟨"body:137", "52", "c", 58, 2, "body"⟩, ⟨"body:137", "52", "d", 58, 3, "body"⟩, ⟨"body:137", "71", "", 77, 6, "body"⟩, ⟨"body:142", "82", "", 88, 14, "body"⟩, ⟨"body:142", "86", "", 92, 5, "body"⟩, ⟨"body:143", "143", "2", 151, 1, "body"⟩, ⟨"body:143", "143", "4", 151, 3, "body"⟩, ⟨"body:144", "143", "", 151, 5, "body"⟩, ⟨"body:144", "143", "4", 151, 3, "body"⟩, ⟨"body:145", "144", "", 152, 2, "body"⟩, ⟨"body:146", "143", "4", 151, 3, "body"⟩, ⟨"body:146", "144", "b", 152, 1, "body"⟩, ⟨"body:147", "143", "4", 151, 3, "body"⟩, ⟨"body:149", "149", "1", 157, 0, "body"⟩, ⟨"body:154", "152", "", 160, 0, "body"⟩, ⟨"body:154", "153", "", 161, 0, "body"⟩, ⟨"body:156", "152", "", 160, 0, "body"⟩, ⟨"body:156", "153", "", 161, 0, "body"⟩, ⟨"body:156", "73", "", 79, 22, "body"⟩, ⟨"body:159", "177", "", 189, 3, "body"⟩, ⟨"body:159", "159", "1", 167, 0, "body"⟩, ⟨"body:159", "159", "1", 167, 0, "body"⟩, ⟨"body:159", "159", "1", 167, 0, "body"⟩, ⟨"body:159", "159", "2", 167, 2, "body"⟩, ⟨"body:166", "165", "", 177, 1, "body"⟩, ⟨"body:169", "165", "", 177, 1, "body"⟩, ⟨"body:169", "167", "", 179, 0, "body"⟩, ⟨"body:172", "71", "", 77, 6, "body"⟩, ⟨"body:175", "174", "", 186, 6, "body"⟩, ⟨"body:179", "79", "", 85, 0, "body"⟩, ⟨"body:179", "177", "", 189, 3, "body"⟩, ⟨"body:180", "180", "1", 192, 0, "body"⟩, ⟨"body:180", "180", "1", 192, 0, "body"⟩, ⟨"body:180", "180", "2", 192, 2, "body"⟩, ⟨"body:181", "180", "", 192, 4, "body"⟩, ⟨"body:181", "180", "", 192, 4, "body"⟩, ⟨"body:182", "180", "", 192, 4, "body"⟩, ⟨"body:184", "180", "", 192, 4, "body"⟩, ⟨"body:185", "180", "", 192, 4, "body"⟩, ⟨"body:185", "180", "", 192, 4, "body"⟩, ⟨"body:185", "180", "", 192, 4, "body"⟩, ⟨"body:186", "184", "", 196, 2, "body"⟩, ⟨"body:186", "185", "", 197, 2, "body"⟩, ⟨"body:187", "180", "", 192, 4, "body"⟩, ⟨"body:187", "184", "", 196, 2, "body"⟩, ⟨"body:188", "180", "", 192, 4, "body"⟩, ⟨"body:188", "180", "", 192, 4, "body"⟩, ⟨"body:188", "184", "", 196, 2, "body"⟩, ⟨"body:189", "189", "1", 201, 0, "body"⟩, ⟨"body:189", "189", "2", 201, 1, "body"⟩, ⟨"body:189", "189", "3", 201, 2, "body"⟩]
def instr_579_internalRefs_1 : List InternalRef :=
  [⟨"body:189", "189", "4/l", 201, 8, "body"⟩, ⟨"body:189", "189", "2", 201, 1, "body"⟩, ⟨"body:190", "189", "", 201, 8, "body"⟩, ⟨"body:191", "189", "", 201, 8, "body"⟩, ⟨"body:191", "190", "", 202, 1, "body"⟩, ⟨"body:191", "189", "2", 201, 1, "body"⟩, ⟨"body:191", "189", "3", 201, 2, "body"⟩, ⟨"body:191", "189", "4", 201, 3, "body"⟩, ⟨"body:191", "189", "5", 201, 4, "body"⟩, ⟨"body:192", "193", "", 205, 12, "body"⟩, ⟨"body:192", "198", "", 210, 0, "body"⟩, ⟨"body:193", "193", "1", 205, 0, "body"⟩, ⟨"body:193", "193", "2", 205, 3, "body"⟩, ⟨"body:193", "193", "3", 205, 4, "body"⟩, ⟨"body:193", "193", "4", 205, 5, "body"⟩, ⟨"body:194", "193", "6", 205, 7, "body"⟩, ⟨"body:195", "193", "", 205, 12, "body"⟩, ⟨"body:195", "194", "", 206, 3, "body"⟩, ⟨"body:196", "193", "", 205, 12, "body"⟩, ⟨"body:196", "194", "", 206, 3, "body"⟩, ⟨"body:196", "195", "", 207, 1, "body"⟩, ⟨"body:197", "193", "", 205, 12, "body"⟩, ⟨"body:198", "193", "6", 205, 7, "body"⟩, ⟨"body:198", "193", "", 205, 12, "body"⟩, ⟨"body:199", "193", "", 205, 12, "body"⟩, ⟨"body:199", "198", "", 210, 0, "body"⟩, ⟨"body:199", "193", "2", 205, 3, "body"⟩, ⟨"body:199", "193", "3", 205, 4, "body"⟩, ⟨"body:199", "193", "4", 205, 5, "body"⟩, ⟨"body:199", "193", "5", 205, 6, "body"⟩, ⟨"body:202", "99", "", 105, 0, "body"⟩, ⟨"body:202", "202", "1", 214, 0, "body"⟩, ⟨"body:203", "202", "", 214, 16, "body"⟩]
def instr_579_internalRefs : List InternalRef :=
  instr_579_internalRefs_0 ++ (instr_579_internalRefs_1)
def instr_579_externalRefs : List (String × String × Nat) :=
  [("body:2", "Indian Air Force Act, 1932", 962), ("body:2", "ACT-XLVII-1950", 406), ("body:2", "Secrets Act, 1923", 962), ("body:2", "ACT-XXXIX-1952", 632), ("body:2", "ORD-XXXV-1961", 933), ("body:4", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:4", "ACT-IX-1894", 105), ("body:4", "ACT-XLV-1860", 399), ("body:17", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:107", "ACT-XXXIX-1952", 632), ("body:107", "ORD-XXXV-1961", 933), ("body:134", "Evidence Act, 1872", 962), ("body:134", "Evidence Act, 1872", 962), ("body:135", "ACT-V-1898", 164), ("body:135", "ACT-V-1898", 164), ("body:137", "ACT-V-1898", 164), ("body:149", "ACT-V-1898", 164), ("body:150", "ACT-XLV-1860", 399), ("body:150", "ACT-XLV-1860", 399), ("body:150", "ACT-V-1898", 164), ("body:150", "ACT-V-1898", 164), ("body:162B", "Pakistan Air Force (Amendment) Act, 1992", 962), ("body:163", "ORD-VII-1979", 765), ("body:163A", "ORD-VI-1979", 757), ("body:163B", "ORD-IX-1979", 701), ("body:172", "ACT-V-1898", 164), ("body:174", "ACT-IX-1894", 105), ("body:191", "Lunacy Act, 1912", 962), ("body:199", "Lunacy Act, 1912", 962)]
def instr_579_defRefs : List (String × String × Nat) :=
  []
def instr_579 : Instr :=
  { code := "ACT-VI-1953",
    title := "Pakistan Air Force (PAF) Act, 1953",
    year := 1953,
    sections := instr_579_sections,
    defs := instr_579_defs,
    internalRefs := instr_579_internalRefs,
    externalRefs := instr_579_externalRefs,
    defRefs := instr_579_defRefs }
def instr_579_missing_sec_expected_0 : List (String × String) :=
  []
theorem instr_579_missing_sec_0 : internalMissingSectionFaults ⟨"", "", 0, instr_579_sections, [], instr_579_internalRefs_0, [], []⟩ = instr_579_missing_sec_expected_0 := by decide +kernel
def instr_579_missing_sec_expected_1 : List (String × String) :=
  []
theorem instr_579_missing_sec_1 : internalMissingSectionFaults ⟨"", "", 0, instr_579_sections, [], instr_579_internalRefs_1, [], []⟩ = instr_579_missing_sec_expected_1 := by decide +kernel
theorem instr_579_missing_sec : internalMissingSectionFaults instr_579 = instr_579_missing_sec_expected_0 ++ (instr_579_missing_sec_expected_1) :=
  ((splitMissingSection instr_579 instr_579_sections instr_579_internalRefs_0 (instr_579_internalRefs_1) rfl rfl).trans
    (appEq instr_579_missing_sec_0 instr_579_missing_sec_1))
def instr_579_omitted_sec_expected_0 : List (String × String) :=
  [("body:18", "10D"), ("body:18", "10E"), ("body:18", "10F")]
theorem instr_579_omitted_sec_0 : internalOmittedSectionFaults ⟨"", "", 0, instr_579_sections, [], instr_579_internalRefs_0, [], []⟩ = instr_579_omitted_sec_expected_0 := by decide +kernel
def instr_579_omitted_sec_expected_1 : List (String × String) :=
  []
theorem instr_579_omitted_sec_1 : internalOmittedSectionFaults ⟨"", "", 0, instr_579_sections, [], instr_579_internalRefs_1, [], []⟩ = instr_579_omitted_sec_expected_1 := by decide +kernel
theorem instr_579_omitted_sec : internalOmittedSectionFaults instr_579 = instr_579_omitted_sec_expected_0 ++ (instr_579_omitted_sec_expected_1) :=
  ((splitOmittedSection instr_579 instr_579_sections instr_579_internalRefs_0 (instr_579_internalRefs_1) rfl rfl).trans
    (appEq instr_579_omitted_sec_0 instr_579_omitted_sec_1))
def instr_579_missing_sub_expected_0 : List (String × String × String) :=
  [("body:84", "84", "2/b"), ("body:84", "84", "2/a")]
theorem instr_579_missing_sub_0 : internalMissingSubFaults ⟨"", "", 0, instr_579_sections, [], instr_579_internalRefs_0, [], []⟩ = instr_579_missing_sub_expected_0 := by decide +kernel
def instr_579_missing_sub_expected_1 : List (String × String × String) :=
  [("body:189", "189", "4/l")]
theorem instr_579_missing_sub_1 : internalMissingSubFaults ⟨"", "", 0, instr_579_sections, [], instr_579_internalRefs_1, [], []⟩ = instr_579_missing_sub_expected_1 := by decide +kernel
theorem instr_579_missing_sub : internalMissingSubFaults instr_579 = instr_579_missing_sub_expected_0 ++ (instr_579_missing_sub_expected_1) :=
  ((splitMissingSub instr_579 instr_579_sections instr_579_internalRefs_0 (instr_579_internalRefs_1) rfl rfl).trans
    (appEq instr_579_missing_sub_0 instr_579_missing_sub_1))
def instr_579_omitted_sub_expected_0 : List (String × String × String) :=
  []
theorem instr_579_omitted_sub_0 : internalOmittedSubFaults ⟨"", "", 0, instr_579_sections, [], instr_579_internalRefs_0, [], []⟩ = instr_579_omitted_sub_expected_0 := by decide +kernel
def instr_579_omitted_sub_expected_1 : List (String × String × String) :=
  []
theorem instr_579_omitted_sub_1 : internalOmittedSubFaults ⟨"", "", 0, instr_579_sections, [], instr_579_internalRefs_1, [], []⟩ = instr_579_omitted_sub_expected_1 := by decide +kernel
theorem instr_579_omitted_sub : internalOmittedSubFaults instr_579 = instr_579_omitted_sub_expected_0 ++ (instr_579_omitted_sub_expected_1) :=
  ((splitOmittedSub instr_579 instr_579_sections instr_579_internalRefs_0 (instr_579_internalRefs_1) rfl rfl).trans
    (appEq instr_579_omitted_sub_0 instr_579_omitted_sub_1))
theorem instr_579_external : externalFaults statuteIndex statuteIndexTree instr_579 = [("body:2", "Indian Air Force Act, 1932"), ("body:2", "Secrets Act, 1923"), ("body:4", "the Constitution of the Islamic Republic of Pakistan"), ("body:17", "the Constitution of the Islamic Republic of Pakistan"), ("body:134", "Evidence Act, 1872"), ("body:134", "Evidence Act, 1872"), ("body:162B", "Pakistan Air Force (Amendment) Act, 1992"), ("body:191", "Lunacy Act, 1912"), ("body:199", "Lunacy Act, 1912")] := by decide +kernel
theorem instr_579_defrefs : defRefFaults instr_579 = [] := by decide +kernel
theorem instr_579_dup_secs : duplicateSectionKeys instr_579 = [] := by decide +kernel
def instr_579_dup_subs_expected_0 : List (String × String) := [("body:4", "i"), ("body:4", "ii")]
theorem instr_579_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_579_sections_0, [], [], [], []⟩ = instr_579_dup_subs_expected_0 := by decide +kernel
def instr_579_dup_subs_expected_1 : List (String × String) := [("body:73", "a"), ("body:73", "b")]
theorem instr_579_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_579_sections_1, [], [], [], []⟩ = instr_579_dup_subs_expected_1 := by decide +kernel
def instr_579_dup_subs_expected_2 : List (String × String) := [("body:137", "4")]
theorem instr_579_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_579_sections_2, [], [], [], []⟩ = instr_579_dup_subs_expected_2 := by decide +kernel
def instr_579_dup_subs_expected_3 : List (String × String) := []
theorem instr_579_dup_subs_3 : duplicateSubPaths ⟨"", "", 0, instr_579_sections_3, [], [], [], []⟩ = instr_579_dup_subs_expected_3 := by decide +kernel
theorem instr_579_dup_subs : duplicateSubPaths instr_579 = instr_579_dup_subs_expected_0 ++ (instr_579_dup_subs_expected_1 ++ (instr_579_dup_subs_expected_2 ++ (instr_579_dup_subs_expected_3))) := ((splitDupSub instr_579_sections_0 (instr_579_sections_1 ++ (instr_579_sections_2 ++ (instr_579_sections_3)))).trans (appEq instr_579_dup_subs_0 ((splitDupSub instr_579_sections_1 (instr_579_sections_2 ++ (instr_579_sections_3))).trans (appEq instr_579_dup_subs_1 ((splitDupSub instr_579_sections_2 (instr_579_sections_3)).trans (appEq instr_579_dup_subs_2 instr_579_dup_subs_3))))))
theorem instr_579_body_gaps : bodySectionGaps instr_579 = [] := by decide +kernel

end PkLaw.Gen
