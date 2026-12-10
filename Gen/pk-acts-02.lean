-- shard-weight: 79674 heavy=false
-- Generated shard pk-acts-02 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ORD-LVII-1962, ACT-V-1994, ACT-XIX-1974, ACT-XI-1974, ACT-V-2017, ACT-XVIII-2010, ACT-IX-1856, ACT-II-2026, ACT-VI-1886, ORD-XV-2001, ORD-CXXI-2002, ACT-III-1992, ACT-VIII-1873, ACT-XXIV-2024, ACT-VI-1923, ORD-IV-1948, ACT-II-1924, ACT-XVI-1966, ACT-XI-1963, ACT-XXVII-1975, ORD-XXIII-1960, ORD-VI-1963, ACT-XVI-2015, ACT-IV-2012, ACT-XXVI-1925, ACT-III-1865, ACT-XXI-1850, ACT-I-1871, ACT-XIX-1997, ORD-XXXIV-1979, ACT-I-1944, ORD-VII-1970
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

-- ORD-LVII-1962: Banking Companies Ordinance, 1962
def instr_50_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .omitted, []⟩,
   ⟨"body", "3A", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"def:approved securities", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:banking", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:banking company", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"def:banking company under Resolution", .inForce⟩, ⟨"d", .inForce⟩, ⟨"da", .inForce⟩, ⟨"def:bridge bank", .inForce⟩, ⟨"dd", .inForce⟩, ⟨"def:creditor", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:company", .inForce⟩, ⟨"ee", .inForce⟩, ⟨"def:debtor", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:demand liabilities", .inForce⟩, ⟨"def:time liabilities", .inForce⟩, ⟨"fa", .inForce⟩, ⟨"def:Executive Committee", .inForce⟩, ⟨"ff", .inForce⟩, ⟨"ffa", .inForce⟩, ⟨"def:foreign banking company", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:gold", .inForce⟩, ⟨"gg", .inForce⟩, ⟨"h", .inForce⟩, ⟨"ha", .inForce⟩, ⟨"def:Minister-in-charge", .inForce⟩, ⟨"ha/i", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"ka", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:secured loan or advance", .inForce⟩, ⟨"def:unsecured loan or advance", .inForce⟩, ⟨"mm", .inForce⟩, ⟨"def:securities", .inForce⟩, ⟨"mma", .inForce⟩, ⟨"def:sponsor shares", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:State Bank", .inForce⟩, ⟨"o", .inForce⟩, ⟨"o/i", .inForce⟩, ⟨"o/ii", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"o/iii", .inForce⟩, ⟨"def:undertaking", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/aa", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/bb", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/ee", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/expl", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .omitted⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/c/i", .inForce⟩, ⟨"5/c/ii", .inForce⟩, ⟨"5/c/iii", .inForce⟩, ⟨"5/c/iv", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/d/i", .inForce⟩, ⟨"5/d/ii", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/expl", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15A", .inForce, []⟩,
   ⟨"body", "15B", .omitted, []⟩,
   ⟨"body", "15C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/ii/a", .inForce⟩, ⟨"1/ii/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/aa", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/bb", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/dd", .inForce⟩, ⟨"1/ddd", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩]
def instr_50_sections_1 : List Section :=
  [⟨"body", "25A", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/a/i", .inForce⟩, ⟨"3/a/ii", .inForce⟩, ⟨"3/a/iii", .inForce⟩, ⟨"3/a/iv", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩, ⟨"3/b/iii", .inForce⟩, ⟨"3/b/iv", .inForce⟩]⟩,
   ⟨"body", "25AA", .omitted, []⟩,
   ⟨"body", "25B", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "26A", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩, ⟨"4/iv", .inForce⟩, ⟨"4/v", .inForce⟩, ⟨"4/vi", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "27A", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "27B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .omitted⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"15A", .inForce⟩, ⟨"15B", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"17/a", .inForce⟩, ⟨"17/b", .inForce⟩, ⟨"17/c", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "33B", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"7/e", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "39A", .inForce, []⟩,
   ⟨"body", "39B", .inForce, [⟨"a", .inForce⟩, ⟨"def:Islamic banking institution", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Islamic Deposit Account", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Islamic Deposit Account Holder", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Investment Account", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"def:Unrestricted Investment Account", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"def:Restricted Investment Account", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Investment Account Holder", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Ordinance", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Shariah", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Islamic financial institution", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Principles of Shariah", .inForce⟩, ⟨"i/i", .inForce⟩, ⟨"i/ii", .inForce⟩, ⟨"i/iii", .inForce⟩, ⟨"i/iv", .inForce⟩, ⟨"i/v", .inForce⟩]⟩,
   ⟨"body", "39C", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "39D", .inForce, []⟩,
   ⟨"body", "39E", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"body", "39F", .inForce, []⟩,
   ⟨"body", "39G", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39H", .inForce, []⟩,
   ⟨"body", "39I", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "39J", .inForce, []⟩,
   ⟨"body", "39K", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "39L", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .omitted⟩]⟩,
   ⟨"body", "40A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩, ⟨"4/iii/b", .inForce⟩, ⟨"4/iii/c", .inForce⟩]⟩]
def instr_50_sections_2 : List Section :=
  [⟨"body", "41A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/i/a", .inForce⟩, ⟨"2/i/b", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "41B", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "41C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "41D", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/a/v", .inForce⟩, ⟨"1/a/vi", .inForce⟩, ⟨"1/a/vii", .inForce⟩, ⟨"1/a/viii", .inForce⟩, ⟨"1/a/ix", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "42A", .inForce, []⟩,
   ⟨"body", "42B", .inForce, []⟩,
   ⟨"body", "42C", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "42D", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/ii/a", .inForce⟩, ⟨"1/ii/b", .inForce⟩, ⟨"1/ii/c", .inForce⟩, ⟨"1/ii/d", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "42E", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩, ⟨"2/b/iv", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "42F", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42G", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/g/i", .inForce⟩, ⟨"2/g/ii", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/i/ii", .inForce⟩, ⟨"2/i/i", .inForce⟩, ⟨"2/i/i", .inForce⟩, ⟨"2/i/ii", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/k/i", .inForce⟩, ⟨"2/k/ii", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"3/vi", .inForce⟩, ⟨"3/vii", .inForce⟩, ⟨"3/viii", .inForce⟩, ⟨"3/ix", .inForce⟩, ⟨"3/x", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"12/prov", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩]⟩,
   ⟨"body", "42H", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"9/c", .inForce⟩, ⟨"9/prov", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "42I", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "43AA", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "43B", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_50_sections_3 : List Section :=
  [⟨"body", "43C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "43D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "43E", .inForce, []⟩,
   ⟨"body", "43F", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "47", .omitted, []⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/a/i", .inForce⟩, ⟨"3/a/ii", .inForce⟩, ⟨"3/a/iii", .inForce⟩, ⟨"3/a/iv", .inForce⟩, ⟨"3/aa", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩, ⟨"3/b/iii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/aa", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/a", .inForce⟩, ⟨"10/b", .inForce⟩, ⟨"10/bb", .inForce⟩, ⟨"10/c", .inForce⟩, ⟨"10/d", .inForce⟩, ⟨"10/e", .inForce⟩, ⟨"10/f", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/prov", .inForce⟩, ⟨"12", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/prov", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/a", .inForce⟩, ⟨"10/b", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, []⟩,
   ⟨"body", "69", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/a/i", .inForce⟩, ⟨"6/a/ii", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/b/i", .inForce⟩, ⟨"6/b/ii", .inForce⟩, ⟨"6/b/iii", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, []⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "79", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, []⟩,
   ⟨"body", "81", .inForce, []⟩,
   ⟨"body", "82", .inForce, []⟩,
   ⟨"body", "82A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def instr_50_sections_4 : List Section :=
  [⟨"body", "82B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/a/i", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/a/ii", .inForce⟩, ⟨"5/a/iii", .inForce⟩, ⟨"5/a/iv", .inForce⟩, ⟨"5/a/v", .inForce⟩, ⟨"5/a/vi", .inForce⟩, ⟨"5/a/vii", .inForce⟩, ⟨"5/a/viii", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/b/i", .inForce⟩, ⟨"5/b/ii", .inForce⟩, ⟨"5/b/iii", .inForce⟩, ⟨"5/c", .inForce⟩]⟩,
   ⟨"body", "82C", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "82D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "82E", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "82F", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "82G", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1AA", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"1C", .inForce⟩, ⟨"1D", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5A", .inForce⟩, ⟨"5B", .inForce⟩, ⟨"5B/expl", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "83A", .inForce, []⟩,
   ⟨"body", "84", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "85", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "86", .inForce, []⟩,
   ⟨"body", "87", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "88", .inForce, []⟩,
   ⟨"body", "89", .inForce, []⟩,
   ⟨"body", "90", .inForce, []⟩,
   ⟨"body", "91", .inForce, []⟩,
   ⟨"body", "91A", .inForce, []⟩,
   ⟨"body", "91B", .inForce, []⟩,
   ⟨"body", "92", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "93", .inForce, []⟩,
   ⟨"body", "93A", .inForce, []⟩,
   ⟨"body", "93B", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "93C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "93CA", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩]⟩,
   ⟨"body", "93D", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "94", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "95", .omitted, []⟩,
   ⟨"sch3", "1", .inForce, [⟨"a", .inForce⟩]⟩,
   ⟨"sch3", "2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch3", "3", .inForce, []⟩,
   ⟨"sch3", "4", .inForce, [⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩]⟩,
   ⟨"sch3", "2", .inForce, []⟩,
   ⟨"sch3", "3", .inForce, [⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"sch3", "4", .inForce, [⟨"i", .inForce⟩, ⟨"1", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"i", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch3", "5", .inForce, []⟩,
   ⟨"sch3", "6", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"sch3", "7", .inForce, [⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩]⟩,
   ⟨"sch3", "8", .inForce, [⟨"ii", .inForce⟩]⟩,
   ⟨"sch3", "9", .inForce, [⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"sch3", "10", .inForce, [⟨"c", .inForce⟩, ⟨"v", .inForce⟩, ⟨"v/vi", .inForce⟩, ⟨"v/vii", .inForce⟩, ⟨"e", .inForce⟩, ⟨"e/viii", .inForce⟩, ⟨"e", .inForce⟩, ⟨"e/ix", .inForce⟩]⟩,
   ⟨"sch3", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/ii", .inForce⟩]⟩,
   ⟨"sch3", "7", .inForce, []⟩,
   ⟨"sch3", "8", .inForce, [⟨"f", .inForce⟩]⟩,
   ⟨"sch3", "9", .inForce, [⟨"f", .inForce⟩]⟩,
   ⟨"sch3", "10", .inForce, [⟨"g", .inForce⟩]⟩,
   ⟨"sch3", "11", .inForce, [⟨"h", .inForce⟩]⟩,
   ⟨"sch3", "12", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"c/iv", .inForce⟩, ⟨"c/v", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"sch3", "1", .inForce, []⟩,
   ⟨"sch3", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch3", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch3", "4", .inForce, []⟩,
   ⟨"sch3", "5", .inForce, []⟩]
def instr_50_sections : List Section :=
  instr_50_sections_0 ++ (instr_50_sections_1 ++ (instr_50_sections_2 ++ (instr_50_sections_3 ++ (instr_50_sections_4))))
def instr_50_defs : List String :=
  ["approved securities", "banking", "banking company", "banking company under Resolution", "bridge bank", "creditor", "company", "debtor", "demand liabilities", "time liabilities", "Executive Committee", "foreign banking company", "gold", "Minister-in-charge", "prescribed", "secured loan or advance", "unsecured loan or advance", "securities", "sponsor shares", "State Bank", "person", "undertaking", "Islamic banking institution", "Islamic Deposit Account", "Islamic Deposit Account Holder", "Investment Account", "Unrestricted Investment Account", "Restricted Investment Account", "Investment Account Holder", "Ordinance", "Shariah", "Islamic financial institution", "Principles of Shariah"]
def instr_50_internalRefs_0 : List InternalRef :=
  [⟨"body:3A", "6", "", 6, 2, "body"⟩, ⟨"body:3A", "13", "", 13, 11, "body"⟩, ⟨"body:3A", "41C", "", 68, 3, "body"⟩, ⟨"body:3A", "42", "", 70, 35, "body"⟩, ⟨"body:3A", "42A", "", 71, 0, "body"⟩, ⟨"body:3A", "42B", "", 72, 0, "body"⟩, ⟨"body:3A", "42C", "", 73, 7, "body"⟩, ⟨"body:3A", "42D", "", 74, 19, "body"⟩, ⟨"body:3A", "42E", "", 75, 32, "body"⟩, ⟨"body:3A", "42F", "", 76, 2, "body"⟩, ⟨"body:3A", "42G", "", 77, 53, "body"⟩, ⟨"body:3A", "42H", "", 78, 17, "body"⟩, ⟨"body:3A", "42I", "", 79, 17, "body"⟩, ⟨"body:4", "4", "1", 4, 0, "body"⟩, ⟨"body:5", "13", "2", 13, 3, "body"⟩, ⟨"body:5", "29", "1", 38, 0, "body"⟩, ⟨"body:5", "42D", "", 74, 19, "body"⟩, ⟨"body:5", "40", "", 63, 7, "body"⟩, ⟨"body:5", "7", "1", 7, 0, "body"⟩, ⟨"body:5", "42H", "", 78, 17, "body"⟩, ⟨"body:5", "42E", "", 75, 32, "body"⟩, ⟨"body:7", "7", "1", 7, 0, "body"⟩, ⟨"body:8", "23", "1", 26, 0, "body"⟩, ⟨"body:9", "7", "", 7, 20, "body"⟩, ⟨"body:9", "7", "1/a", 7, 1, "body"⟩, ⟨"body:10", "7", "", 7, 20, "body"⟩, ⟨"body:11", "11", "1/b/ii", 11, 4, "body"⟩, ⟨"body:11", "11", "2", 11, 12, "body"⟩, ⟨"body:11", "11", "2", 11, 12, "body"⟩, ⟨"body:13", "83", "", 134, 20, "body"⟩, ⟨"body:13", "13", "2", 13, 3, "body"⟩, ⟨"body:13", "13", "1", 13, 0, "body"⟩, ⟨"body:13", "13", "1", 13, 0, "body"⟩, ⟨"body:13", "13", "1/b", 13, 2, "body"⟩, ⟨"body:13", "13", "1/b", 13, 2, "body"⟩, ⟨"body:13", "13", "2", 13, 3, "body"⟩, ⟨"body:14", "14", "5/a", 14, 13, "body"⟩, ⟨"body:14", "14", "5/b", 14, 14, "body"⟩, ⟨"body:14", "14", "5/a", 14, 13, "body"⟩, ⟨"body:14", "14", "5/b", 14, 14, "body"⟩, ⟨"body:14", "14", "5/a", 14, 13, "body"⟩, ⟨"body:14", "14", "5/b", 14, 14, "body"⟩, ⟨"body:14", "14", "5/d", 14, 20, "body"⟩, ⟨"body:15", "15", "1", 15, 0, "body"⟩, ⟨"body:18", "7", "", 7, 20, "body"⟩, ⟨"body:18", "18", "1", 21, 0, "body"⟩, ⟨"body:18", "18", "3", 21, 2, "body"⟩, ⟨"body:21", "34", "", 45, 6, "body"⟩, ⟨"body:23", "7", "", 7, 20, "body"⟩, ⟨"body:23", "23", "1", 26, 0, "body"⟩, ⟨"body:23", "23", "1", 26, 0, "body"⟩, ⟨"body:23", "23", "2", 26, 10, "body"⟩, ⟨"body:24", "24", "1/b/i", 27, 3, "body"⟩, ⟨"body:24", "24", "1/b/ii", 27, 4, "body"⟩, ⟨"body:25", "25", "1", 28, 0, "body"⟩, ⟨"body:25", "25", "1", 28, 0, "body"⟩, ⟨"body:25", "25", "2", 28, 1, "body"⟩, ⟨"body:25", "25", "3", 28, 4, "body"⟩, ⟨"body:25", "25", "4", 28, 5, "body"⟩, ⟨"body:25", "25", "3", 28, 4, "body"⟩, ⟨"body:25A", "25A", "1", 29, 0, "body"⟩, ⟨"body:27", "27", "1", 34, 0, "body"⟩, ⟨"body:27", "27", "1", 34, 0, "body"⟩, ⟨"body:27", "27", "3", 34, 3, "body"⟩, ⟨"body:27", "27", "5", 34, 17, "body"⟩, ⟨"body:27B", "27B", "1", 36, 0, "body"⟩, ⟨"body:28", "40", "", 63, 7, "body"⟩, ⟨"body:28", "28", "1", 37, 0, "body"⟩, ⟨"body:29", "13", "2", 13, 3, "body"⟩, ⟨"body:29", "29", "1", 38, 0, "body"⟩, ⟨"body:29", "29", "1", 38, 0, "body"⟩, ⟨"body:31", "31", "1", 40, 0, "body"⟩, ⟨"body:31", "31", "1", 40, 0, "body"⟩, ⟨"body:31", "31", "1", 40, 0, "body"⟩, ⟨"body:31", "31", "1", 40, 0, "body"⟩, ⟨"body:31", "31", "1", 40, 0, "body"⟩, ⟨"body:31", "31", "1", 40, 0, "body"⟩, ⟨"body:31", "31", "1", 40, 0, "body"⟩, ⟨"body:31", "31", "1", 40, 0, "body"⟩, ⟨"body:31", "31", "9", 40, 18, "body"⟩, ⟨"body:31", "31", "14", 40, 23, "body"⟩, ⟨"body:31", "31", "9", 40, 18, "body"⟩, ⟨"body:31", "31", "10", 40, 19, "body"⟩, ⟨"body:31", "31", "10", 40, 19, "body"⟩, ⟨"body:31", "31", "9", 40, 18, "body"⟩, ⟨"body:31", "31", "14", 40, 23, "body"⟩, ⟨"body:31", "31", "1", 40, 0, "body"⟩, ⟨"body:31", "31", "1", 40, 0, "body"⟩, ⟨"body:31", "31", "8", 40, 16, "body"⟩, ⟨"body:31", "31", "11", 40, 20, "body"⟩, ⟨"body:31", "31", "1", 40, 0, "body"⟩, ⟨"body:31", "31", "16", 40, 27, "body"⟩, ⟨"body:31", "31", "11", 40, 20, "body"⟩, ⟨"body:31", "31", "9", 40, 18, "body"⟩, ⟨"body:31", "31", "10", 40, 19, "body"⟩, ⟨"body:31", "31", "16", 40, 27, "body"⟩, ⟨"body:33A", "33A", "4", 43, 3, "body"⟩, ⟨"body:33A", "33A", "1", 43, 0, "body"⟩, ⟨"body:33A", "33A", "2", 43, 1, "body"⟩, ⟨"body:34", "34", "1", 45, 0, "body"⟩, ⟨"body:35", "34", "", 45, 6, "body"⟩, ⟨"body:35", "35", "3", 46, 2, "body"⟩, ⟨"body:36", "34", "", 45, 6, "body"⟩, ⟨"body:37", "36", "", 47, 1, "body"⟩, ⟨"body:38", "34", "", 45, 6, "body"⟩, ⟨"body:39A", "39B", "a", 52, 0, "body"⟩, ⟨"body:39A", "39B", "h", 52, 21, "body"⟩, ⟨"body:39A", "26A", "1", 33, 0, "body"⟩, ⟨"body:39A", "26A", "2", 33, 4, "body"⟩, ⟨"body:39A", "26A", "3", 33, 5, "body"⟩, ⟨"body:39A", "26A", "4", 33, 6, "body"⟩, ⟨"body:39B", "3A", "", 3, 3, "body"⟩, ⟨"body:39C", "7", "", 7, 20, "body"⟩, ⟨"body:39K", "26A", "1", 33, 0, "body"⟩, ⟨"body:39K", "26A", "2", 33, 4, "body"⟩, ⟨"body:39K", "26A", "3", 33, 5, "body"⟩, ⟨"body:39K", "26A", "4", 33, 6, "body"⟩, ⟨"body:40", "27A", "", 35, 1, "body"⟩, ⟨"body:40", "27A", "", 35, 1, "body"⟩, ⟨"body:40A", "40", "", 63, 7, "body"⟩, ⟨"body:41", "3A", "", 3, 3, "body"⟩, ⟨"body:41", "41", "1", 65, 0, "body"⟩, ⟨"body:41A", "41A", "1", 66, 0, "body"⟩, ⟨"body:41A", "41A", "1", 66, 0, "body"⟩, ⟨"body:41A", "41A", "2", 66, 5, "body"⟩, ⟨"body:41A", "41A", "1", 66, 0, "body"⟩, ⟨"body:41B", "41A", "1", 66, 0, "body"⟩, ⟨"body:41B", "41A", "2", 66, 5, "body"⟩, ⟨"body:41B", "41A", "3", 66, 11, "body"⟩, ⟨"body:41B", "41A", "4", 66, 12, "body"⟩, ⟨"body:41B", "41A", "5", 66, 15, "body"⟩, ⟨"body:41B", "41B", "1", 67, 0, "body"⟩, ⟨"body:41B", "41B", "1", 67, 0, "body"⟩, ⟨"body:41B", "41B", "3", 67, 4, "body"⟩, ⟨"body:41C", "41A", "", 66, 16, "body"⟩, ⟨"body:41C", "42C", "1/i", 73, 1, "body"⟩, ⟨"body:41C", "42C", "1/iv", 73, 4, "body"⟩, ⟨"body:41C", "42D", "", 74, 19, "body"⟩, ⟨"body:41C", "42E", "1", 75, 0, "body"⟩, ⟨"body:41C", "41A", "", 66, 16, "body"⟩, ⟨"body:41C", "42", "2/q", 70, 33, "body"⟩, ⟨"body:41C", "42D", "", 74, 19, "body"⟩, ⟨"body:41C", "41A", "", 66, 16, "body"⟩, ⟨"body:41C", "41B", "2", 67, 3, "body"⟩, ⟨"body:41C", "41C", "1", 68, 0, "body"⟩, ⟨"body:41D", "41A", "", 66, 16, "body"⟩, ⟨"body:41D", "42E", "1/a", 75, 1, "body"⟩, ⟨"body:42", "41", "", 65, 12, "body"⟩, ⟨"body:42", "42", "2", 70, 16, "body"⟩, ⟨"body:42", "42", "1", 70, 0, "body"⟩, ⟨"body:42A", "3A", "", 3, 3, "body"⟩, ⟨"body:42C", "42B", "", 72, 0, "body"⟩, ⟨"body:42D", "42", "", 70, 35, "body"⟩, ⟨"body:42D", "42", "", 70, 35, "body"⟩, ⟨"body:42D", "40A", "2", 64, 1, "body"⟩, ⟨"body:42D", "42D", "1", 74, 0, "body"⟩, ⟨"body:42D", "42D", "1", 74, 0, "body"⟩, ⟨"body:42D", "42D", "1", 74, 0, "body"⟩, ⟨"body:42E", "42D", "", 74, 19, "body"⟩, ⟨"body:42E", "42F", "", 76, 2, "body"⟩, ⟨"body:42E", "42G", "", 77, 53, "body"⟩, ⟨"body:42E", "42H", "", 78, 17, "body"⟩, ⟨"body:42E", "27", "", 34, 19, "body"⟩, ⟨"body:42E", "49", "", 93, 19, "body"⟩, ⟨"body:42E", "42D", "", 74, 19, "body"⟩, ⟨"body:42E", "42E", "", 75, 32, "body"⟩, ⟨"body:42E", "42D", "", 74, 19, "body"⟩, ⟨"body:42E", "58", "", 102, 34, "body"⟩, ⟨"body:42E", "42D", "", 74, 19, "body"⟩, ⟨"body:42E", "42H", "", 78, 17, "body"⟩, ⟨"body:42E", "42E", "1", 75, 0, "body"⟩, ⟨"body:42E", "42E", "2/a", 75, 12, "body"⟩, ⟨"body:42E", "42E", "1", 75, 0, "body"⟩, ⟨"body:42E", "42E", "7", 75, 28, "body"⟩, ⟨"body:42E", "42E", "7", 75, 28, "body"⟩, ⟨"body:42E", "42E", "2", 75, 11, "body"⟩, ⟨"body:42F", "42D", "1", 74, 0, "body"⟩, ⟨"body:42F", "42F", "1", 76, 0, "body"⟩, ⟨"body:42G", "42D", "1", 74, 0, "body"⟩, ⟨"body:42G", "42D", "", 74, 19, "body"⟩, ⟨"body:42G", "42D", "1", 74, 0, "body"⟩, ⟨"body:42G", "42E", "7", 75, 28, "body"⟩, ⟨"body:42G", "42B", "", 72, 0, "body"⟩, ⟨"body:42G", "42I", "", 79, 17, "body"⟩, ⟨"body:42G", "3A", "", 3, 3, "body"⟩, ⟨"body:42G", "42G", "2/f", 77, 9, "body"⟩, ⟨"body:42G", "42G", "2/f", 77, 9, "body"⟩, ⟨"body:42G", "42G", "2/f", 77, 9, "body"⟩, ⟨"body:42G", "42G", "2/f", 77, 9, "body"⟩, ⟨"body:42G", "42G", "2/k", 77, 21, "body"⟩, ⟨"body:42G", "42G", "2/f", 77, 9, "body"⟩, ⟨"body:42G", "42G", "2/g", 77, 11, "body"⟩, ⟨"body:42G", "42G", "5", 77, 39, "body"⟩, ⟨"body:42G", "42G", "2/f", 77, 9, "body"⟩, ⟨"body:42G", "42G", "6", 77, 40, "body"⟩, ⟨"body:42G", "42G", "10", 77, 46, "body"⟩, ⟨"body:42H", "5", "1/da", 5, 56, "body"⟩, ⟨"body:42H", "42E", "1/g", 75, 8, "body"⟩, ⟨"body:42H", "42I", "", 79, 17, "body"⟩, ⟨"body:42H", "42G", "", 77, 53, "body"⟩]
def instr_50_internalRefs_1 : List InternalRef :=
  [⟨"body:42H", "59", "", 103, 0, "body"⟩, ⟨"body:42H", "49", "", 93, 19, "body"⟩, ⟨"body:42H", "42H", "1", 78, 0, "body"⟩, ⟨"body:42H", "42H", "9", 78, 11, "body"⟩, ⟨"body:42I", "42D", "", 74, 19, "body"⟩, ⟨"body:42I", "42E", "7", 75, 28, "body"⟩, ⟨"body:42I", "42G", "", 77, 53, "body"⟩, ⟨"body:42I", "42D", "", 74, 19, "body"⟩, ⟨"body:42I", "42I", "1/d", 79, 4, "body"⟩, ⟨"body:42I", "42I", "1", 79, 0, "body"⟩, ⟨"body:42I", "42I", "1", 79, 0, "body"⟩, ⟨"body:42I", "42I", "1", 79, 0, "body"⟩, ⟨"body:43", "14", "1", 14, 0, "body"⟩, ⟨"body:43", "21", "", 24, 5, "body"⟩, ⟨"body:43", "22", "", 25, 0, "body"⟩, ⟨"body:43", "29", "", 38, 6, "body"⟩, ⟨"body:43", "30", "", 39, 5, "body"⟩, ⟨"body:43", "27", "", 34, 19, "body"⟩, ⟨"body:43", "27", "", 34, 19, "body"⟩, ⟨"body:43", "43", "1", 80, 0, "body"⟩, ⟨"body:43A", "27", "1", 34, 0, "body"⟩, ⟨"body:43A", "27A", "", 35, 1, "body"⟩, ⟨"body:43A", "40", "1", 63, 0, "body"⟩, ⟨"body:43A", "40", "2", 63, 1, "body"⟩, ⟨"body:43A", "40", "4", 63, 3, "body"⟩, ⟨"body:43A", "40", "5", 63, 4, "body"⟩, ⟨"body:43A", "43A", "b", 81, 1, "body"⟩, ⟨"body:43AA", "43A", "", 81, 4, "body"⟩, ⟨"body:43AA", "43B", "1", 83, 0, "body"⟩, ⟨"body:43AA", "43F", "", 87, 5, "body"⟩, ⟨"body:43AA", "43AA", "1/a", 82, 1, "body"⟩, ⟨"body:43AA", "43AA", "1/a", 82, 1, "body"⟩, ⟨"body:43AA", "43AA", "1", 82, 0, "body"⟩, ⟨"body:43AA", "43AA", "1", 82, 0, "body"⟩, ⟨"body:43AA", "43AA", "1", 82, 0, "body"⟩, ⟨"body:43AA", "43AA", "1", 82, 0, "body"⟩, ⟨"body:43B", "43A", "", 81, 4, "body"⟩, ⟨"body:43B", "27", "1", 34, 0, "body"⟩, ⟨"body:43B", "27A", "", 35, 1, "body"⟩, ⟨"body:43B", "43AA", "1", 82, 0, "body"⟩, ⟨"body:43B", "43D", "1", 85, 0, "body"⟩, ⟨"body:43B", "43D", "3", 85, 2, "body"⟩, ⟨"body:43B", "43D", "4", 85, 3, "body"⟩, ⟨"body:43B", "43E", "", 86, 0, "body"⟩, ⟨"body:43B", "43B", "1", 83, 0, "body"⟩, ⟨"body:43B", "43B", "1", 83, 0, "body"⟩, ⟨"body:43C", "43B", "1", 83, 0, "body"⟩, ⟨"body:43C", "43D", "", 85, 5, "body"⟩, ⟨"body:43C", "43E", "", 86, 0, "body"⟩, ⟨"body:43C", "43F", "", 87, 5, "body"⟩, ⟨"body:43C", "43B", "1", 83, 0, "body"⟩, ⟨"body:43C", "43C", "1", 84, 0, "body"⟩, ⟨"body:43D", "43C", "", 84, 3, "body"⟩, ⟨"body:43D", "43B", "1", 83, 0, "body"⟩, ⟨"body:43D", "43B", "1", 83, 0, "body"⟩, ⟨"body:43D", "43F", "", 87, 5, "body"⟩, ⟨"body:43D", "43B", "1", 83, 0, "body"⟩, ⟨"body:43D", "43B", "1", 83, 0, "body"⟩, ⟨"body:43D", "43D", "1", 85, 0, "body"⟩, ⟨"body:43D", "43D", "1", 85, 0, "body"⟩, ⟨"body:43E", "43B", "1", 83, 0, "body"⟩, ⟨"body:43F", "43B", "1", 83, 0, "body"⟩, ⟨"body:43F", "45", "", 89, 7, "body"⟩, ⟨"body:43F", "49", "", 93, 19, "body"⟩, ⟨"body:43F", "59", "", 103, 0, "body"⟩, ⟨"body:43F", "43B", "2", 83, 2, "body"⟩, ⟨"body:43F", "43F", "2", 87, 1, "body"⟩, ⟨"body:45", "42D", "", 74, 19, "body"⟩, ⟨"body:45", "42E", "", 75, 32, "body"⟩, ⟨"body:45", "45", "1", 89, 0, "body"⟩, ⟨"body:45", "45", "1", 89, 0, "body"⟩, ⟨"body:45", "45", "1", 89, 0, "body"⟩, ⟨"body:45", "45", "3", 89, 3, "body"⟩, ⟨"body:48", "3A", "", 3, 3, "body"⟩, ⟨"body:48", "48", "1", 92, 0, "body"⟩, ⟨"body:49", "45", "", 89, 7, "body"⟩, ⟨"body:49", "59", "", 103, 0, "body"⟩, ⟨"body:49", "13", "", 13, 11, "body"⟩, ⟨"body:49", "27", "", 34, 19, "body"⟩, ⟨"body:49", "26A", "5", 33, 7, "body"⟩, ⟨"body:49", "13", "", 13, 11, "body"⟩, ⟨"body:49", "42D", "", 74, 19, "body"⟩, ⟨"body:49", "42G", "", 77, 53, "body"⟩, ⟨"body:49", "42H", "", 78, 17, "body"⟩, ⟨"body:49", "42B", "", 72, 0, "body"⟩, ⟨"body:49", "49", "1", 93, 0, "body"⟩, ⟨"body:51", "51", "1", 95, 0, "body"⟩, ⟨"body:51", "51", "1", 95, 0, "body"⟩, ⟨"body:51", "51", "2", 95, 1, "body"⟩, ⟨"body:51", "51", "1", 95, 0, "body"⟩, ⟨"body:51", "51", "2", 95, 1, "body"⟩, ⟨"body:52", "50", "", 94, 4, "body"⟩, ⟨"body:52", "51", "", 95, 4, "body"⟩, ⟨"body:54", "58", "", 102, 34, "body"⟩, ⟨"body:54", "58", "", 102, 34, "body"⟩, ⟨"body:55", "55", "1", 99, 0, "body"⟩, ⟨"body:55", "55", "1", 99, 0, "body"⟩, ⟨"body:55", "55", "1", 99, 0, "body"⟩, ⟨"body:58", "42I", "1", 79, 0, "body"⟩, ⟨"body:58", "3A", "", 3, 3, "body"⟩, ⟨"body:58", "58", "2", 102, 1, "body"⟩, ⟨"body:58", "58", "3", 102, 2, "body"⟩, ⟨"body:58", "58", "1", 102, 0, "body"⟩, ⟨"body:58", "58", "1", 102, 0, "body"⟩, ⟨"body:58", "58", "2", 102, 1, "body"⟩, ⟨"body:58", "58", "5/a", 102, 7, "body"⟩, ⟨"body:58", "58", "5/a", 102, 7, "body"⟩, ⟨"body:58", "58", "5/aa", 102, 8, "body"⟩, ⟨"body:58", "58", "5/a", 102, 7, "body"⟩, ⟨"body:58", "58", "5/aa", 102, 8, "body"⟩, ⟨"body:58", "58", "5/b", 102, 9, "body"⟩, ⟨"body:58", "58", "5/a", 102, 7, "body"⟩, ⟨"body:58", "58", "5/aa", 102, 8, "body"⟩, ⟨"body:58", "58", "5/b", 102, 9, "body"⟩, ⟨"body:58", "58", "5/c", 102, 10, "body"⟩, ⟨"body:58", "58", "5/a", 102, 7, "body"⟩, ⟨"body:58", "58", "5/aa", 102, 8, "body"⟩, ⟨"body:58", "58", "5/b", 102, 9, "body"⟩, ⟨"body:58", "58", "5/c", 102, 10, "body"⟩, ⟨"body:58", "58", "5/d", 102, 12, "body"⟩, ⟨"body:58", "58", "2", 102, 1, "body"⟩, ⟨"body:58", "58", "4", 102, 5, "body"⟩, ⟨"body:58", "58", "5/a", 102, 7, "body"⟩, ⟨"body:58", "58", "5/aa", 102, 8, "body"⟩, ⟨"body:58", "58", "5/b", 102, 9, "body"⟩, ⟨"body:58", "58", "5/c", 102, 10, "body"⟩, ⟨"body:58", "58", "5/d", 102, 12, "body"⟩, ⟨"body:58", "58", "5/e", 102, 14, "body"⟩, ⟨"body:58", "58", "10", 102, 22, "body"⟩, ⟨"body:58", "58", "10/e", 102, 28, "body"⟩, ⟨"body:58", "58", "2", 102, 1, "body"⟩, ⟨"body:58", "58", "3", 102, 2, "body"⟩, ⟨"body:58", "58", "4", 102, 5, "body"⟩, ⟨"body:61", "62", "", 106, 5, "body"⟩, ⟨"body:62", "79", "", 123, 4, "body"⟩, ⟨"body:62", "62", "2", 106, 1, "body"⟩, ⟨"body:62", "62", "3", 106, 2, "body"⟩, ⟨"body:63", "92", "", 146, 5, "body"⟩, ⟨"body:63", "79", "", 123, 4, "body"⟩, ⟨"body:63", "63", "2", 107, 1, "body"⟩, ⟨"body:66", "66", "1", 110, 0, "body"⟩, ⟨"body:67", "70", "", 114, 15, "body"⟩, ⟨"body:67", "67", "1", 111, 0, "body"⟩, ⟨"body:69", "69", "1", 113, 0, "body"⟩, ⟨"body:70", "66", "", 110, 13, "body"⟩, ⟨"body:70", "47", "", 91, 0, "body"⟩, ⟨"body:70", "47", "", 91, 0, "body"⟩, ⟨"body:70", "48", "", 92, 8, "body"⟩, ⟨"body:70", "70", "3", 114, 2, "body"⟩, ⟨"body:70", "70", "4", 114, 3, "body"⟩, ⟨"body:70", "70", "3", 114, 2, "body"⟩, ⟨"body:70", "70", "4", 114, 3, "body"⟩, ⟨"body:70", "70", "3", 114, 2, "body"⟩, ⟨"body:70", "70", "4", 114, 3, "body"⟩, ⟨"body:71", "63", "", 107, 15, "body"⟩, ⟨"body:72", "69", "", 113, 8, "body"⟩, ⟨"body:72", "72", "1", 116, 0, "body"⟩, ⟨"body:72", "72", "2", 116, 1, "body"⟩, ⟨"body:75", "75", "2", 119, 1, "body"⟩, ⟨"body:75", "75", "3", 119, 2, "body"⟩, ⟨"body:76", "75", "", 119, 4, "body"⟩, ⟨"body:77", "45", "4", 89, 5, "body"⟩, ⟨"body:77", "77", "1", 121, 0, "body"⟩, ⟨"body:78", "78", "1", 122, 0, "body"⟩, ⟨"body:78", "78", "2", 122, 1, "body"⟩, ⟨"body:79", "92", "", 146, 5, "body"⟩, ⟨"body:82", "61", "", 105, 0, "body"⟩, ⟨"body:82D", "82C", "", 129, 1, "body"⟩, ⟨"body:83", "27", "", 34, 19, "body"⟩, ⟨"body:83", "43A", "", 81, 4, "body"⟩, ⟨"body:83", "43AA", "", 82, 12, "body"⟩, ⟨"body:83", "43C", "", 84, 3, "body"⟩, ⟨"body:83", "43D", "1", 85, 0, "body"⟩, ⟨"body:83", "43D", "3", 85, 2, "body"⟩, ⟨"body:83", "43D", "4", 85, 3, "body"⟩, ⟨"body:83", "43E", "", 86, 0, "body"⟩, ⟨"body:83", "27A", "", 35, 1, "body"⟩, ⟨"body:83", "24", "1", 27, 0, "body"⟩, ⟨"body:83", "24", "2", 27, 7, "body"⟩, ⟨"body:83", "40", "4", 63, 3, "body"⟩, ⟨"body:83", "26A", "5", 33, 7, "body"⟩, ⟨"body:83", "41D", "", 69, 1, "body"⟩, ⟨"body:83", "29", "1", 38, 0, "body"⟩, ⟨"body:83", "25", "4", 28, 5, "body"⟩, ⟨"body:83", "83", "3", 134, 7, "body"⟩, ⟨"body:83", "83", "4", 134, 8, "body"⟩, ⟨"body:83", "83", "5", 134, 9, "body"⟩, ⟨"body:83", "83", "5A", 134, 10, "body"⟩, ⟨"body:83", "83", "5", 134, 9, "body"⟩, ⟨"body:83", "83", "6/a", 134, 14, "body"⟩, ⟨"body:83", "83", "6/b", 134, 15, "body"⟩, ⟨"body:83", "83", "5", 134, 9, "body"⟩, ⟨"body:83", "83", "6", 134, 13, "body"⟩, ⟨"body:83", "83", "5", 134, 9, "body"⟩, ⟨"body:84", "83", "1", 134, 0, "body"⟩, ⟨"body:84", "83", "1A", 134, 1, "body"⟩, ⟨"body:84", "83", "1AA", 134, 2, "body"⟩, ⟨"body:84", "83", "1B", 134, 3, "body"⟩, ⟨"body:84", "83", "1C", 134, 4, "body"⟩, ⟨"body:84", "83", "1D", 134, 5, "body"⟩]
def instr_50_internalRefs_2 : List InternalRef :=
  [⟨"body:84", "83", "2", 134, 6, "body"⟩, ⟨"body:84", "84", "1", 136, 0, "body"⟩, ⟨"body:90", "11", "", 11, 17, "body"⟩, ⟨"body:90", "15", "", 15, 3, "body"⟩, ⟨"body:91", "11", "", 11, 17, "body"⟩, ⟨"body:91", "91", "3", 143, 0, "body"⟩, ⟨"body:91A", "5", "dd", 5, 15, "body"⟩, ⟨"body:91A", "5", "ee", 5, 19, "body"⟩, ⟨"body:91A", "5", "gg", 5, 31, "body"⟩, ⟨"body:91A", "13", "", 13, 11, "body"⟩, ⟨"body:91A", "15A", "", 16, 0, "body"⟩, ⟨"body:91A", "15B", "", 17, 0, "body"⟩, ⟨"body:91A", "15C", "", 18, 4, "body"⟩, ⟨"body:91A", "21", "", 24, 5, "body"⟩, ⟨"body:91A", "24", "", 27, 8, "body"⟩, ⟨"body:91A", "25", "", 28, 8, "body"⟩, ⟨"body:91A", "25A", "", 29, 15, "body"⟩, ⟨"body:91A", "25B", "", 31, 1, "body"⟩, ⟨"body:91A", "26A", "", 33, 12, "body"⟩, ⟨"body:91A", "91", "", 143, 0, "body"⟩, ⟨"body:93A", "5", "", 5, 56, "body"⟩, ⟨"body:93A", "93A", "ee", 148, 0, "body"⟩, ⟨"body:93A", "93A", "gg", 148, 0, "body"⟩, ⟨"body:93CA", "93CA", "1", 151, 0, "body"⟩, ⟨"body:93D", "93A", "", 148, 0, "body"⟩, ⟨"body:93D", "93B", "", 149, 1, "body"⟩, ⟨"body:93D", "93C", "", 150, 2, "body"⟩, ⟨"body:93D", "93D", "", 152, 1, "body"⟩, ⟨"body:94", "94", "1", 153, 0, "body"⟩]
def instr_50_internalRefs : List InternalRef :=
  instr_50_internalRefs_0 ++ (instr_50_internalRefs_1 ++ (instr_50_internalRefs_2))
def instr_50_externalRefs_0 : List (String × String × Nat) :=
  [("body:2", "Companies Ordinance, 1984", 962), ("body:3A", "ORD-LV-2001", 723), ("body:3A", "ORD-LV-2001", 723), ("body:5", "Companies Ordinance, 1984", 962), ("body:5", "Banking Tribunals Ordinance 1984", 962), ("body:5", "ACT-XXXIII-1956", 617), ("body:5", "Banking Tribunals Ordinance, 1984", 962), ("body:5", "Companies Ordinance, 1984", 962), ("body:5", "Companies Ordinance, 1984", 962), ("body:5", "ACT-XXXIII-1956", 617), ("body:7", "Banking Tribunals Ordinance, 1984", 962), ("body:7", "ORD-XXXI-1980", 911), ("body:8", "Companies Ordinance 1984", 962), ("body:11", "Companies Ordinance, 1984", 962), ("body:13", "ACT-XXXIII-1956", 617), ("body:14", "ACT-XIX-2017", 374), ("body:15A", "Companies Ordinance, 1984", 962), ("body:16", "Companies Ordinance, 1984", 962), ("body:16", "Companies Ordinance, 1984", 962), ("body:19", "Companies Ordinance, 1984", 962), ("body:19", "Companies Ordinance, 1984", 962), ("body:22", "ACT-XXVI-1881", 561), ("body:23", "ORD-XXXI-1980", 911), ("body:23", "ORD-LV-2001", 723), ("body:25B", "ACT-I-1890", 4), ("body:29", "ACT-XXXIII-1956", 617), ("body:29", "ACT-XXVI-1881", 561), ("body:29", "ACT-XXXIII-1956", 617), ("body:30", "ACT-XXVI-1881", 561), ("body:31", "ACT-IX-1908", 106), ("body:31", "ACT-V-1908", 165), ("body:31", "ACT-XLV-1860", 399), ("body:31", "ACT-V-1898", 164), ("body:34", "ACT-XIX-2017", 374), ("body:35", "ORD-X-1961", 775), ("body:35", "Companies Act, 1913", 962), ("body:37", "Companies Ordinance, 1984", 962), ("body:40", "Companies Ordinance, 1984", 962), ("body:42", "ACT-XIX-2017", 374), ("body:42", "ACT-XIX-2017", 374), ("body:42", "ACT-III-2015", 69), ("body:42", "ACT-III-2015", 69), ("body:42D", "ACT-XIX-2017", 374), ("body:42D", "ACT-III-2015", 69), ("body:42D", "Securities & Exchange Commission of Pakistan Act, 1997", 962), ("body:42E", "ACT-XXXIII-1956", 617), ("body:42E", "ACT-XXXIII-1956", 617), ("body:42E", "ACT-XXXVII-2016", 648), ("body:42G", "Industrial Relations Ordinance, 1969", 962), ("body:42G", "Industrial Relations Ordinance, 1969", 962), ("body:42G", "Industrial Disputes Ordinance, 1959", 962), ("body:42G", "ACT-XXXVII-2016", 648), ("body:42G", "ACT-XXXVII-2016", 648), ("body:42H", "ACT-XXXVII-2016", 648), ("body:42H", "ACT-XIX-2017", 374), ("body:42I", "ACT-XXXVII-2016", 648), ("body:43C", "Restrictive Trade Practices (Control and Prevention) Ordinance, 1970", 962), ("body:43D", "ACT-XIX-1974", 369), ("body:43D", "ACT-IX-1908", 106), ("body:43D", "Banking Companies (Amendment) Ordinance, 1979", 962)]
def instr_50_externalRefs_1 : List (String × String × Nat) :=
  [("body:43F", "Part IX of the Companies Ordinance, 1984", 962), ("body:43F", "ACT-V-1920", 169), ("body:43F", "ACT-V-1920", 169), ("body:46", "ACT-XIX-2017", 374), ("body:49", "ACT-XIX-2017", 374), ("body:49", "ACT-XIX-2017", 374), ("body:49", "ACT-XIX-2017", 374), ("body:49", "ACT-XIX-2017", 374), ("body:49", "ACT-XIX-2017", 374), ("body:50", "Companies Ordinance, 1984", 962), ("body:50", "Companies Ordinance, 1984", 962), ("body:51", "ACT-XIX-2017", 374), ("body:52", "ACT-XIX-2017", 374), ("body:53", "Companies Ordinance, 1984", 962), ("body:54", "Companies Ordinance, 1984", 962), ("body:55", "Companies Ordinance, 1984", 962), ("body:55", "Companies Ordinance, 1984", 962), ("body:55", "Companies Ordinance, 1984", 962), ("body:56", "Companies Ordinance, 1984", 962), ("body:56", "Companies Ordinance, 1984", 962), ("body:57", "Companies Ordinance, 1984", 962), ("body:58", "ACT-XXXVII-2016", 648), ("body:58", "ACT-XXXVII-2016", 648), ("body:58", "ACT-XXXVII-2016", 648), ("body:58", "ACT-XXXVII-2016", 648), ("body:58", "ACT-XIX-2017", 374), ("body:58", "ACT-XIX-2017", 374), ("body:59", "ACT-XIX-2017", 374), ("body:60", "Companies Ordinance, 1984", 962), ("body:60", "ACT-V-1908", 165), ("body:60", "ACT-V-1898", 164), ("body:61", "Companies Ordinance, 1984", 962), ("body:64", "Companies Ordinance, 1984", 962), ("body:64", "Companies Ordinance, 1984", 962), ("body:65", "Evidence Act, 1872", 962), ("body:67", "Companies Ordinance, 1984", 962), ("body:67", "Companies Ordinance, 1984", 962), ("body:67", "ACT-V-1908", 165), ("body:67", "Companies Ordinance, 1984", 962), ("body:67", "Companies Ordinance, 1984", 962), ("body:69", "Companies Ordinance, 1984", 962), ("body:69", "ACT-V-1898", 164), ("body:69", "ACT-V-1898", 164), ("body:69", "ACT-V-1898", 164), ("body:69", "Companies Ordinance, 1984", 962), ("body:69", "ACT-V-1898", 164), ("body:69", "ACT-V-1898", 164), ("body:70", "Companies Ordinance, 1984", 962), ("body:70", "Companies Ordinance, 1984", 962), ("body:70", "Companies Ordinance, 1984", 962), ("body:71", "Companies Ordinance, 1984", 962), ("body:73", "ACT-IX-1908", 106), ("body:73", "ACT-IX-1908", 106), ("body:73", "Companies Ordinance, 1984", 962), ("body:78", "ACT-V-1908", 165), ("body:84", "ACT-V-1898", 164), ("body:86", "Companies Ordinance, 1984", 962), ("body:86", "Companies Ordinance, 1984", 962), ("body:86", "Companies Ordinance, 1984", 962), ("body:86", "Companies Ordinance, 1984", 962), ("body:86", "Companies Ordinance, 1984", 962)]
def instr_50_externalRefs_2 : List (String × String × Nat) :=
  [("body:86", "Companies Ordinance, 1984", 962), ("body:86", "Companies Ordinance, 1984", 962), ("body:88", "Companies Ordinance, 1984", 962), ("body:89", "Companies Ordinance, 1984", 962), ("body:92", "ACT-X-1897", 260), ("body:93D", "Banking Tribunals Ordinance, 1984", 962)]
def instr_50_externalRefs : List (String × String × Nat) :=
  instr_50_externalRefs_0 ++ (instr_50_externalRefs_1 ++ (instr_50_externalRefs_2))
def instr_50_defRefs : List (String × String × Nat) :=
  [("body:70", "State Bank", 19), ("body:70", "State Bank", 19), ("body:70", "State Bank", 19)]
def instr_50 : Instr :=
  { code := "ORD-LVII-1962",
    title := "Banking Companies Ordinance, 1962",
    year := 1962,
    sections := instr_50_sections,
    defs := instr_50_defs,
    internalRefs := instr_50_internalRefs,
    externalRefs := instr_50_externalRefs,
    defRefs := instr_50_defRefs }
def instr_50_missing_sec_expected_0 : List (String × String) :=
  []
theorem instr_50_missing_sec_0 : internalMissingSectionFaults ⟨"", "", 0, instr_50_sections, [], instr_50_internalRefs_0, [], []⟩ = instr_50_missing_sec_expected_0 := by decide +kernel
def instr_50_missing_sec_expected_1 : List (String × String) :=
  []
theorem instr_50_missing_sec_1 : internalMissingSectionFaults ⟨"", "", 0, instr_50_sections, [], instr_50_internalRefs_1, [], []⟩ = instr_50_missing_sec_expected_1 := by decide +kernel
def instr_50_missing_sec_expected_2 : List (String × String) :=
  []
theorem instr_50_missing_sec_2 : internalMissingSectionFaults ⟨"", "", 0, instr_50_sections, [], instr_50_internalRefs_2, [], []⟩ = instr_50_missing_sec_expected_2 := by decide +kernel
theorem instr_50_missing_sec : internalMissingSectionFaults instr_50 = instr_50_missing_sec_expected_0 ++ (instr_50_missing_sec_expected_1 ++ (instr_50_missing_sec_expected_2)) :=
  ((splitMissingSection instr_50 instr_50_sections instr_50_internalRefs_0 (instr_50_internalRefs_1 ++ (instr_50_internalRefs_2)) rfl rfl).trans
    (appEq instr_50_missing_sec_0 ((splitMissingSection (⟨"", "", 0, instr_50_sections, [], instr_50_internalRefs_1 ++ (instr_50_internalRefs_2), [], []⟩) instr_50_sections instr_50_internalRefs_1 (instr_50_internalRefs_2) rfl rfl).trans
    (appEq instr_50_missing_sec_1 instr_50_missing_sec_2))))
def instr_50_omitted_sec_expected_0 : List (String × String) :=
  []
theorem instr_50_omitted_sec_0 : internalOmittedSectionFaults ⟨"", "", 0, instr_50_sections, [], instr_50_internalRefs_0, [], []⟩ = instr_50_omitted_sec_expected_0 := by decide +kernel
def instr_50_omitted_sec_expected_1 : List (String × String) :=
  [("body:70", "47"), ("body:70", "47")]
theorem instr_50_omitted_sec_1 : internalOmittedSectionFaults ⟨"", "", 0, instr_50_sections, [], instr_50_internalRefs_1, [], []⟩ = instr_50_omitted_sec_expected_1 := by decide +kernel
def instr_50_omitted_sec_expected_2 : List (String × String) :=
  [("body:91A", "15B")]
theorem instr_50_omitted_sec_2 : internalOmittedSectionFaults ⟨"", "", 0, instr_50_sections, [], instr_50_internalRefs_2, [], []⟩ = instr_50_omitted_sec_expected_2 := by decide +kernel
theorem instr_50_omitted_sec : internalOmittedSectionFaults instr_50 = instr_50_omitted_sec_expected_0 ++ (instr_50_omitted_sec_expected_1 ++ (instr_50_omitted_sec_expected_2)) :=
  ((splitOmittedSection instr_50 instr_50_sections instr_50_internalRefs_0 (instr_50_internalRefs_1 ++ (instr_50_internalRefs_2)) rfl rfl).trans
    (appEq instr_50_omitted_sec_0 ((splitOmittedSection (⟨"", "", 0, instr_50_sections, [], instr_50_internalRefs_1 ++ (instr_50_internalRefs_2), [], []⟩) instr_50_sections instr_50_internalRefs_1 (instr_50_internalRefs_2) rfl rfl).trans
    (appEq instr_50_omitted_sec_1 instr_50_omitted_sec_2))))
def instr_50_missing_sub_expected_0 : List (String × String × String) :=
  [("body:42H", "5", "1/da")]
theorem instr_50_missing_sub_0 : internalMissingSubFaults ⟨"", "", 0, instr_50_sections, [], instr_50_internalRefs_0, [], []⟩ = instr_50_missing_sub_expected_0 := by decide +kernel
def instr_50_missing_sub_expected_1 : List (String × String × String) :=
  []
theorem instr_50_missing_sub_1 : internalMissingSubFaults ⟨"", "", 0, instr_50_sections, [], instr_50_internalRefs_1, [], []⟩ = instr_50_missing_sub_expected_1 := by decide +kernel
def instr_50_missing_sub_expected_2 : List (String × String × String) :=
  [("body:91", "91", "3"), ("body:93A", "93A", "ee"), ("body:93A", "93A", "gg")]
theorem instr_50_missing_sub_2 : internalMissingSubFaults ⟨"", "", 0, instr_50_sections, [], instr_50_internalRefs_2, [], []⟩ = instr_50_missing_sub_expected_2 := by decide +kernel
theorem instr_50_missing_sub : internalMissingSubFaults instr_50 = instr_50_missing_sub_expected_0 ++ (instr_50_missing_sub_expected_1 ++ (instr_50_missing_sub_expected_2)) :=
  ((splitMissingSub instr_50 instr_50_sections instr_50_internalRefs_0 (instr_50_internalRefs_1 ++ (instr_50_internalRefs_2)) rfl rfl).trans
    (appEq instr_50_missing_sub_0 ((splitMissingSub (⟨"", "", 0, instr_50_sections, [], instr_50_internalRefs_1 ++ (instr_50_internalRefs_2), [], []⟩) instr_50_sections instr_50_internalRefs_1 (instr_50_internalRefs_2) rfl rfl).trans
    (appEq instr_50_missing_sub_1 instr_50_missing_sub_2))))
def instr_50_omitted_sub_expected_0 : List (String × String × String) :=
  []
theorem instr_50_omitted_sub_0 : internalOmittedSubFaults ⟨"", "", 0, instr_50_sections, [], instr_50_internalRefs_0, [], []⟩ = instr_50_omitted_sub_expected_0 := by decide +kernel
def instr_50_omitted_sub_expected_1 : List (String × String × String) :=
  []
theorem instr_50_omitted_sub_1 : internalOmittedSubFaults ⟨"", "", 0, instr_50_sections, [], instr_50_internalRefs_1, [], []⟩ = instr_50_omitted_sub_expected_1 := by decide +kernel
def instr_50_omitted_sub_expected_2 : List (String × String × String) :=
  []
theorem instr_50_omitted_sub_2 : internalOmittedSubFaults ⟨"", "", 0, instr_50_sections, [], instr_50_internalRefs_2, [], []⟩ = instr_50_omitted_sub_expected_2 := by decide +kernel
theorem instr_50_omitted_sub : internalOmittedSubFaults instr_50 = instr_50_omitted_sub_expected_0 ++ (instr_50_omitted_sub_expected_1 ++ (instr_50_omitted_sub_expected_2)) :=
  ((splitOmittedSub instr_50 instr_50_sections instr_50_internalRefs_0 (instr_50_internalRefs_1 ++ (instr_50_internalRefs_2)) rfl rfl).trans
    (appEq instr_50_omitted_sub_0 ((splitOmittedSub (⟨"", "", 0, instr_50_sections, [], instr_50_internalRefs_1 ++ (instr_50_internalRefs_2), [], []⟩) instr_50_sections instr_50_internalRefs_1 (instr_50_internalRefs_2) rfl rfl).trans
    (appEq instr_50_omitted_sub_1 instr_50_omitted_sub_2))))
def instr_50_external_expected_0 : List (String × String) :=
  [("body:2", "Companies Ordinance, 1984"), ("body:5", "Companies Ordinance, 1984"), ("body:5", "Banking Tribunals Ordinance 1984"), ("body:5", "Banking Tribunals Ordinance, 1984"), ("body:5", "Companies Ordinance, 1984"), ("body:5", "Companies Ordinance, 1984"), ("body:7", "Banking Tribunals Ordinance, 1984"), ("body:8", "Companies Ordinance 1984"), ("body:11", "Companies Ordinance, 1984"), ("body:15A", "Companies Ordinance, 1984"), ("body:16", "Companies Ordinance, 1984"), ("body:16", "Companies Ordinance, 1984"), ("body:19", "Companies Ordinance, 1984"), ("body:19", "Companies Ordinance, 1984"), ("body:35", "Companies Act, 1913"), ("body:37", "Companies Ordinance, 1984"), ("body:40", "Companies Ordinance, 1984"), ("body:42D", "Securities & Exchange Commission of Pakistan Act, 1997"), ("body:42G", "Industrial Relations Ordinance, 1969"), ("body:42G", "Industrial Relations Ordinance, 1969"), ("body:42G", "Industrial Disputes Ordinance, 1959"), ("body:43C", "Restrictive Trade Practices (Control and Prevention) Ordinance, 1970"), ("body:43D", "Banking Companies (Amendment) Ordinance, 1979")]
theorem instr_50_external_0 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_50_externalRefs_0, []⟩ = instr_50_external_expected_0 := by decide +kernel
def instr_50_external_expected_1 : List (String × String) :=
  [("body:43F", "Part IX of the Companies Ordinance, 1984"), ("body:50", "Companies Ordinance, 1984"), ("body:50", "Companies Ordinance, 1984"), ("body:53", "Companies Ordinance, 1984"), ("body:54", "Companies Ordinance, 1984"), ("body:55", "Companies Ordinance, 1984"), ("body:55", "Companies Ordinance, 1984"), ("body:55", "Companies Ordinance, 1984"), ("body:56", "Companies Ordinance, 1984"), ("body:56", "Companies Ordinance, 1984"), ("body:57", "Companies Ordinance, 1984"), ("body:60", "Companies Ordinance, 1984"), ("body:61", "Companies Ordinance, 1984"), ("body:64", "Companies Ordinance, 1984"), ("body:64", "Companies Ordinance, 1984"), ("body:65", "Evidence Act, 1872"), ("body:67", "Companies Ordinance, 1984"), ("body:67", "Companies Ordinance, 1984"), ("body:67", "Companies Ordinance, 1984"), ("body:67", "Companies Ordinance, 1984"), ("body:69", "Companies Ordinance, 1984"), ("body:69", "Companies Ordinance, 1984"), ("body:70", "Companies Ordinance, 1984"), ("body:70", "Companies Ordinance, 1984"), ("body:70", "Companies Ordinance, 1984"), ("body:71", "Companies Ordinance, 1984"), ("body:73", "Companies Ordinance, 1984"), ("body:86", "Companies Ordinance, 1984"), ("body:86", "Companies Ordinance, 1984"), ("body:86", "Companies Ordinance, 1984"), ("body:86", "Companies Ordinance, 1984"), ("body:86", "Companies Ordinance, 1984")]
theorem instr_50_external_1 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_50_externalRefs_1, []⟩ = instr_50_external_expected_1 := by decide +kernel
def instr_50_external_expected_2 : List (String × String) :=
  [("body:86", "Companies Ordinance, 1984"), ("body:86", "Companies Ordinance, 1984"), ("body:88", "Companies Ordinance, 1984"), ("body:89", "Companies Ordinance, 1984"), ("body:93D", "Banking Tribunals Ordinance, 1984")]
theorem instr_50_external_2 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_50_externalRefs_2, []⟩ = instr_50_external_expected_2 := by decide +kernel
theorem instr_50_external : externalFaults statuteIndex statuteIndexTree instr_50 = instr_50_external_expected_0 ++ (instr_50_external_expected_1 ++ (instr_50_external_expected_2)) :=
  ((splitExternal statuteIndex statuteIndexTree instr_50 instr_50_externalRefs_0 (instr_50_externalRefs_1 ++ (instr_50_externalRefs_2)) rfl).trans
    (appEq instr_50_external_0 ((splitExternal statuteIndex statuteIndexTree (⟨"", "", 0, [], [], [], instr_50_externalRefs_1 ++ (instr_50_externalRefs_2), []⟩) instr_50_externalRefs_1 (instr_50_externalRefs_2) rfl).trans
    (appEq instr_50_external_1 instr_50_external_2))))
theorem instr_50_defrefs : defRefFaults instr_50 = [] := by decide +kernel
theorem instr_50_dup_secs : duplicateSectionKeys instr_50 = ["sch3:2", "sch3:3", "sch3:4", "sch3:6", "sch3:7", "sch3:8", "sch3:9", "sch3:10", "sch3:1", "sch3:2", "sch3:3", "sch3:4", "sch3:5"] := by decide +kernel
def instr_50_dup_subs_expected_0 : List (String × String) := [("body:5", "a"), ("body:5", "b"), ("body:11", "1/a"), ("body:11", "1/b"), ("body:14", "5/b")]
theorem instr_50_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_50_sections_0, [], [], [], []⟩ = instr_50_dup_subs_expected_0 := by decide +kernel
def instr_50_dup_subs_expected_1 : List (String × String) := [("body:27", "4/i"), ("body:27", "4/ii")]
theorem instr_50_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_50_sections_1, [], [], [], []⟩ = instr_50_dup_subs_expected_1 := by decide +kernel
def instr_50_dup_subs_expected_2 : List (String × String) := [("body:42G", "2/i/i"), ("body:42G", "2/i/ii"), ("body:42I", "1/e")]
theorem instr_50_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_50_sections_2, [], [], [], []⟩ = instr_50_dup_subs_expected_2 := by decide +kernel
def instr_50_dup_subs_expected_3 : List (String × String) := [("body:58", "5/b"), ("body:58", "5/b"), ("body:58", "5/c"), ("body:58", "4")]
theorem instr_50_dup_subs_3 : duplicateSubPaths ⟨"", "", 0, instr_50_sections_3, [], [], [], []⟩ = instr_50_dup_subs_expected_3 := by decide +kernel
def instr_50_dup_subs_expected_4 : List (String × String) := [("sch3:4", "i"), ("sch3:4", "i"), ("sch3:4", "ii"), ("sch3:4", "ii"), ("sch3:6", "i"), ("sch3:6", "ii"), ("sch3:10", "e")]
theorem instr_50_dup_subs_4 : duplicateSubPaths ⟨"", "", 0, instr_50_sections_4, [], [], [], []⟩ = instr_50_dup_subs_expected_4 := by decide +kernel
theorem instr_50_dup_subs : duplicateSubPaths instr_50 = instr_50_dup_subs_expected_0 ++ (instr_50_dup_subs_expected_1 ++ (instr_50_dup_subs_expected_2 ++ (instr_50_dup_subs_expected_3 ++ (instr_50_dup_subs_expected_4)))) := ((splitDupSub instr_50_sections_0 (instr_50_sections_1 ++ (instr_50_sections_2 ++ (instr_50_sections_3 ++ (instr_50_sections_4))))).trans (appEq instr_50_dup_subs_0 ((splitDupSub instr_50_sections_1 (instr_50_sections_2 ++ (instr_50_sections_3 ++ (instr_50_sections_4)))).trans (appEq instr_50_dup_subs_1 ((splitDupSub instr_50_sections_2 (instr_50_sections_3 ++ (instr_50_sections_4))).trans (appEq instr_50_dup_subs_2 ((splitDupSub instr_50_sections_3 (instr_50_sections_4)).trans (appEq instr_50_dup_subs_3 instr_50_dup_subs_4))))))))
theorem instr_50_body_gaps : bodySectionGaps instr_50 = [] := by decide +kernel

-- ACT-V-1994: Banking Tribunals (Validation of Orders) Act, 1994
def instr_51_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩]
def instr_51_defs : List String :=
  []
def instr_51_internalRefs : List InternalRef :=
  []
def instr_51_externalRefs : List (String × String × Nat) :=
  [("body:2", "Banking Tribunals (Amendment) Act, 1992", 962)]
def instr_51_defRefs : List (String × String × Nat) :=
  []
def instr_51 : Instr :=
  { code := "ACT-V-1994",
    title := "Banking Tribunals (Validation of Orders) Act, 1994",
    year := 1994,
    sections := instr_51_sections,
    defs := instr_51_defs,
    internalRefs := instr_51_internalRefs,
    externalRefs := instr_51_externalRefs,
    defRefs := instr_51_defRefs }
theorem instr_51_missing_sec : internalMissingSectionFaults instr_51 = [] := by decide +kernel
theorem instr_51_omitted_sec : internalOmittedSectionFaults instr_51 = [] := by decide +kernel
theorem instr_51_missing_sub : internalMissingSubFaults instr_51 = [] := by decide +kernel
theorem instr_51_omitted_sub : internalOmittedSubFaults instr_51 = [] := by decide +kernel
theorem instr_51_external : externalFaults statuteIndex statuteIndexTree instr_51 = [("body:2", "Banking Tribunals (Amendment) Act, 1992")] := by decide +kernel
theorem instr_51_defrefs : defRefFaults instr_51 = [] := by decide +kernel
theorem instr_51_dup_secs : duplicateSectionKeys instr_51 = [] := by decide +kernel
theorem instr_51_dup_subs : duplicateSubPaths instr_51 = [] := by decide +kernel
theorem instr_51_body_gaps : bodySectionGaps instr_51 = [] := by decide +kernel

-- ACT-XIX-1974: Banks (Nationalization) Act, 1974
def instr_52_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"def:bank", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:commencing day", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .omitted⟩, ⟨"4A", .inForce⟩, ⟨"def:loans and advances", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:State Bank", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "4", .omitted, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "5A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5B", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .omitted⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/ii", .inForce⟩, ⟨"5/iii", .inForce⟩, ⟨"5/iv", .inForce⟩, ⟨"5/v", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"12/a", .inForce⟩, ⟨"12/b", .inForce⟩, ⟨"12/c", .inForce⟩, ⟨"12/d", .inForce⟩, ⟨"12/e", .inForce⟩, ⟨"12/f", .inForce⟩, ⟨"12/g", .inForce⟩, ⟨"12/h", .inForce⟩]⟩,
   ⟨"body", "11A", .inForce, [⟨"i", .omitted⟩, ⟨"ii", .omitted⟩, ⟨"iii", .omitted⟩, ⟨"iv", .omitted⟩, ⟨"v", .omitted⟩, ⟨"vi", .omitted⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .omitted, []⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .omitted, []⟩]
def instr_52_defs : List String :=
  ["bank", "Board", "commencing day", "loans and advances", "prescribed", "State Bank"]
def instr_52_internalRefs : List InternalRef :=
  [⟨"body:5", "6", "", 7, 3, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩, ⟨"body:5A", "5A", "1", 5, 0, "body"⟩, ⟨"body:5A", "5A", "1", 5, 0, "body"⟩, ⟨"body:5A", "5A", "2", 5, 3, "body"⟩, ⟨"body:5B", "5A", "", 5, 5, "body"⟩, ⟨"body:6", "5", "", 4, 9, "body"⟩, ⟨"body:6", "7", "", 9, 1, "body"⟩, ⟨"body:6A", "5", "", 4, 9, "body"⟩, ⟨"body:6A", "6", "1", 7, 0, "body"⟩, ⟨"body:6A", "6A", "1", 8, 0, "body"⟩, ⟨"body:8", "8", "1", 10, 0, "body"⟩, ⟨"body:9", "9", "3/a", 11, 3, "body"⟩, ⟨"body:11", "11", "2", 13, 3, "body"⟩, ⟨"body:11", "11", "12", 13, 23, "body"⟩, ⟨"body:11A", "11", "", 13, 32, "body"⟩, ⟨"body:12", "12", "1", 15, 0, "body"⟩, ⟨"body:12", "12", "2", 15, 2, "body"⟩, ⟨"body:12", "12", "1", 15, 0, "body"⟩, ⟨"body:12", "12", "2", 15, 2, "body"⟩]
def instr_52_externalRefs : List (String × String × Nat) :=
  [("body:3", "Companies Act, 1913", 962), ("body:3", "ORD-LVII-1962", 726), ("body:3", "Cooperative Societies Act, 1925", 962), ("body:3", "ACT-V-1873", 162), ("body:3", "ORD-LVII-1962", 726), ("body:3", "ACT-XXXIII-1956", 617), ("body:3", "ORD-LVII-1962", 726), ("body:5", "Companies Act, 1913", 962), ("body:7", "ACT-XXXIII-1956", 617), ("body:11", "Companies Ordinance, 1984", 962), ("body:11", "Companies Ordinance, 1984", 962), ("body:11", "ORD-LVII-1962", 726), ("body:17", "State Bank Act, 1956", 962), ("body:17", "ORD-LVII-1962", 726), ("body:17", "ORD-LVII-1962", 726), ("body:21", "Companies Ordinance, 1984", 962)]
def instr_52_defRefs : List (String × String × Nat) :=
  []
def instr_52 : Instr :=
  { code := "ACT-XIX-1974",
    title := "Banks (Nationalization) Act, 1974",
    year := 1974,
    sections := instr_52_sections,
    defs := instr_52_defs,
    internalRefs := instr_52_internalRefs,
    externalRefs := instr_52_externalRefs,
    defRefs := instr_52_defRefs }
theorem instr_52_missing_sec : internalMissingSectionFaults instr_52 = [] := by decide +kernel
theorem instr_52_omitted_sec : internalOmittedSectionFaults instr_52 = [] := by decide +kernel
theorem instr_52_missing_sub : internalMissingSubFaults instr_52 = [] := by decide +kernel
theorem instr_52_omitted_sub : internalOmittedSubFaults instr_52 = [] := by decide +kernel
theorem instr_52_external : externalFaults statuteIndex statuteIndexTree instr_52 = [("body:3", "Companies Act, 1913"), ("body:3", "Cooperative Societies Act, 1925"), ("body:5", "Companies Act, 1913"), ("body:11", "Companies Ordinance, 1984"), ("body:11", "Companies Ordinance, 1984"), ("body:17", "State Bank Act, 1956"), ("body:21", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_52_defrefs : defRefFaults instr_52 = [] := by decide +kernel
theorem instr_52_dup_secs : duplicateSectionKeys instr_52 = [] := by decide +kernel
theorem instr_52_dup_subs : duplicateSubPaths instr_52 = [] := by decide +kernel
theorem instr_52_body_gaps : bodySectionGaps instr_52 = [] := by decide +kernel

-- ACT-XI-1974: Banks (Transfer of Assets and Liabilities) Act, 1974
def instr_53_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:National Bank of Pakistan", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:specified offices and branches", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:undertaking of a specified office or branch", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .omitted, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩]
def instr_53_defs : List String :=
  ["National Bank of Pakistan", "specified offices and branches", "undertaking of a specified office or branch"]
def instr_53_internalRefs : List InternalRef :=
  [⟨"body:2", "6", "", 5, 0, "body"⟩, ⟨"body:5", "4", "", 3, 0, "body"⟩, ⟨"body:6", "4", "", 3, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:9", "4", "", 3, 0, "body"⟩, ⟨"body:10", "4", "", 3, 0, "body"⟩, ⟨"body:11", "4", "", 3, 0, "body"⟩, ⟨"body:12", "4", "", 3, 0, "body"⟩]
def instr_53_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XIX-1949", 805), ("body:9", "ORD-X-1961", 775)]
def instr_53_defRefs : List (String × String × Nat) :=
  []
def instr_53 : Instr :=
  { code := "ACT-XI-1974",
    title := "Banks (Transfer of Assets and Liabilities) Act, 1974",
    year := 1974,
    sections := instr_53_sections,
    defs := instr_53_defs,
    internalRefs := instr_53_internalRefs,
    externalRefs := instr_53_externalRefs,
    defRefs := instr_53_defRefs }
theorem instr_53_missing_sec : internalMissingSectionFaults instr_53 = [] := by decide +kernel
theorem instr_53_omitted_sec : internalOmittedSectionFaults instr_53 = [] := by decide +kernel
theorem instr_53_missing_sub : internalMissingSubFaults instr_53 = [] := by decide +kernel
theorem instr_53_omitted_sub : internalOmittedSubFaults instr_53 = [] := by decide +kernel
theorem instr_53_external : externalFaults statuteIndex statuteIndexTree instr_53 = [] := by decide +kernel
theorem instr_53_defrefs : defRefFaults instr_53 = [] := by decide +kernel
theorem instr_53_dup_secs : duplicateSectionKeys instr_53 = [] := by decide +kernel
theorem instr_53_dup_subs : duplicateSubPaths instr_53 = [] := by decide +kernel
theorem instr_53_body_gaps : bodySectionGaps instr_53 = [] := by decide +kernel

-- ACT-V-2017: Benami Transactions (Prohibition) Act, 2017
def instr_54_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/1", .inForce⟩, ⟨"def:Adjudicating Authority", .inForce⟩, ⟨"1/2", .inForce⟩, ⟨"def:Administrator", .inForce⟩, ⟨"1/3", .inForce⟩, ⟨"def:Approving Authority", .inForce⟩, ⟨"1/4", .inForce⟩, ⟨"def:attachment", .inForce⟩, ⟨"1/5", .inForce⟩, ⟨"def:authority", .inForce⟩, ⟨"1/6", .inForce⟩, ⟨"def:banking company", .inForce⟩, ⟨"1/7", .inForce⟩, ⟨"def:Benami property", .inForce⟩, ⟨"1/8", .inForce⟩, ⟨"def:Benami transaction", .inForce⟩, ⟨"1/8/a", .inForce⟩, ⟨"1/8/b", .inForce⟩, ⟨"1/8/b/i", .inForce⟩, ⟨"1/8/b/ii", .inForce⟩, ⟨"1/9", .inForce⟩, ⟨"def:Benamidar", .inForce⟩, ⟨"1/10", .inForce⟩, ⟨"def:bench", .inForce⟩, ⟨"1/11", .inForce⟩, ⟨"def:beneficial owner", .inForce⟩, ⟨"1/12", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"1/13", .inForce⟩, ⟨"1/14", .inForce⟩, ⟨"1/15", .inForce⟩, ⟨"1/15/a", .inForce⟩, ⟨"1/15/b", .inForce⟩, ⟨"1/16", .inForce⟩, ⟨"1/17", .inForce⟩, ⟨"1/18", .inForce⟩, ⟨"def:High Court", .inForce⟩, ⟨"1/18/a", .inForce⟩, ⟨"1/18/b", .inForce⟩, ⟨"1/19", .inForce⟩, ⟨"def:Initiating Officer", .inForce⟩, ⟨"1/20", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"1/21", .inForce⟩, ⟨"def:notification", .inForce⟩, ⟨"1/22", .inForce⟩, ⟨"1/22/a", .inForce⟩, ⟨"1/22/b", .inForce⟩, ⟨"1/23", .inForce⟩, ⟨"1/24", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"1/24/a", .inForce⟩, ⟨"1/24/b", .inForce⟩, ⟨"1/24/c", .inForce⟩, ⟨"1/24/d", .inForce⟩, ⟨"1/24/e", .inForce⟩, ⟨"1/25", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/26", .inForce⟩, ⟨"def:property", .inForce⟩, ⟨"1/27", .inForce⟩, ⟨"def:Special Court", .inForce⟩, ⟨"1/28", .inForce⟩, ⟨"1/29", .inForce⟩, ⟨"def:Tribunal", .inForce⟩, ⟨"1/30", .inForce⟩, ⟨"def:trustee", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/a/i", .inForce⟩, ⟨"4/a/ii", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/c/i", .inForce⟩, ⟨"3/c/ii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_54_sections_1 : List Section :=
  [⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/a/i", .inForce⟩, ⟨"3/a/ii", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_54_sections : List Section :=
  instr_54_sections_0 ++ (instr_54_sections_1)
def instr_54_defs : List String :=
  ["Adjudicating Authority", "Administrator", "Approving Authority", "attachment", "authority", "banking company", "Benami property", "Benami transaction", "Benamidar", "bench", "beneficial owner", "Board", "High Court", "Initiating Officer", "Member", "notification", "person", "prescribed", "property", "Special Court", "Tribunal", "trustee"]
def instr_54_internalRefs : List InternalRef :=
  [⟨"body:2", "6", "", 5, 7, "body"⟩, ⟨"body:2", "50", "", 49, 0, "body"⟩, ⟨"body:2", "30", "", 29, 7, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:11", "11", "1/c", 10, 3, "body"⟩, ⟨"body:11", "11", "1/d", 10, 4, "body"⟩, ⟨"body:11", "11", "1/e", 10, 5, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:22", "24", "3", 23, 8, "body"⟩, ⟨"body:22", "24", "3", 23, 8, "body"⟩, ⟨"body:22", "22", "1", 21, 0, "body"⟩, ⟨"body:22", "22", "4/a/i", 21, 5, "body"⟩, ⟨"body:24", "22", "5", 21, 10, "body"⟩, ⟨"body:24", "22", "5", 21, 10, "body"⟩, ⟨"body:24", "22", "5", 21, 10, "body"⟩, ⟨"body:24", "24", "3", 23, 8, "body"⟩, ⟨"body:25", "24", "3", 23, 8, "body"⟩, ⟨"body:25", "44", "", 43, 10, "body"⟩, ⟨"body:26", "25", "3", 24, 3, "body"⟩, ⟨"body:27", "27", "2/a", 26, 2, "body"⟩, ⟨"body:29", "29", "2", 28, 1, "body"⟩, ⟨"body:33", "33", "2", 32, 6, "body"⟩, ⟨"body:33", "33", "2", 32, 6, "body"⟩, ⟨"body:38", "38", "3", 37, 6, "body"⟩, ⟨"body:44", "24", "3", 23, 8, "body"⟩, ⟨"body:44", "44", "1", 43, 0, "body"⟩, ⟨"body:47", "47", "1", 46, 0, "body"⟩, ⟨"body:51", "51", "1", 50, 0, "body"⟩, ⟨"body:53", "52", "", 51, 0, "body"⟩, ⟨"body:54", "25", "", 24, 6, "body"⟩, ⟨"body:55", "55", "1", 54, 0, "body"⟩]
def instr_54_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XLIX-2001", 824), ("body:2", "ORD-LVII-1962", 726), ("body:2", "ACT-IV-2007", 90), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "ACT-XXXIX-1925", 630), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "ACT-IX-1932", 109), ("body:2", "ORD-XLIX-2001", 824), ("body:2", "ACT-IX-1932", 109), ("body:2", "ACT-II-1882", 23), ("body:2", "ACT-II-1882", 23), ("body:2", "ACT-XXXIX-1925", 630), ("body:2", "ACT-IX-1932", 109), ("body:2", "ORD-XLIX-2001", 824), ("body:2", "Companies Ordinance, 1984", 962), ("body:8", "ACT-V-1908", 165), ("body:16", "ACT-V-1908", 165), ("body:16", "ACT-XLV-1860", 399), ("body:16", "ACT-XLV-1860", 399), ("body:38", "ACT-V-1908", 165), ("body:38", "ACT-V-1908", 165), ("body:38", "PO-X-1984", 961), ("body:38", "ACT-XLV-1860", 399), ("body:38", "ACT-XLV-1860", 399), ("body:38", "ACT-V-1898", 164), ("body:38", "ACT-V-1898", 164), ("body:42", "ACT-XLV-1860", 399), ("body:46", "ORD-X-1961", 775), ("body:46", "ACT-XIV-1966", 342), ("body:47", "ACT-V-1908", 165), ("body:48", "ACT-V-1898", 164), ("body:49", "ACT-V-1898", 164), ("body:49", "ACT-V-1898", 164), ("body:54", "ACT-IV-1882", 76), ("body:57", "ACT-V-1898", 164)]
def instr_54_defRefs : List (String × String × Nat) :=
  []
def instr_54 : Instr :=
  { code := "ACT-V-2017",
    title := "Benami Transactions (Prohibition) Act, 2017",
    year := 2017,
    sections := instr_54_sections,
    defs := instr_54_defs,
    internalRefs := instr_54_internalRefs,
    externalRefs := instr_54_externalRefs,
    defRefs := instr_54_defRefs }
theorem instr_54_missing_sec : internalMissingSectionFaults instr_54 = [] := by decide +kernel
theorem instr_54_omitted_sec : internalOmittedSectionFaults instr_54 = [] := by decide +kernel
theorem instr_54_missing_sub : internalMissingSubFaults instr_54 = [] := by decide +kernel
theorem instr_54_omitted_sub : internalOmittedSubFaults instr_54 = [] := by decide +kernel
theorem instr_54_external : externalFaults statuteIndex statuteIndexTree instr_54 = [("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_54_defrefs : defRefFaults instr_54 = [] := by decide +kernel
theorem instr_54_dup_secs : duplicateSectionKeys instr_54 = [] := by decide +kernel
def instr_54_dup_subs_expected_0 : List (String × String) := []
theorem instr_54_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_54_sections_0, [], [], [], []⟩ = instr_54_dup_subs_expected_0 := by decide +kernel
def instr_54_dup_subs_expected_1 : List (String × String) := []
theorem instr_54_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_54_sections_1, [], [], [], []⟩ = instr_54_dup_subs_expected_1 := by decide +kernel
theorem instr_54_dup_subs : duplicateSubPaths instr_54 = instr_54_dup_subs_expected_0 ++ (instr_54_dup_subs_expected_1) := ((splitDupSub instr_54_sections_0 (instr_54_sections_1)).trans (appEq instr_54_dup_subs_0 instr_54_dup_subs_1))
theorem instr_54_body_gaps : bodySectionGaps instr_54 = [] := by decide +kernel

-- ACT-XVIII-2010: Benazir Income Support Programme Act, 2010
def instr_55_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:applicant", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chief Patron", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:eligible person", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:employee", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Executive Patron", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Management", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Programme", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:Secretary", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩]
def instr_55_defs : List String :=
  ["applicant", "Board", "Chief Patron", "Council", "eligible person", "employee", "Executive Patron", "Management", "Member", "Programme", "regulations", "Secretary"]
def instr_55_internalRefs : List InternalRef :=
  [⟨"body:2", "5", "", 4, 11, "body"⟩, ⟨"body:2", "8", "", 7, 0, "body"⟩, ⟨"body:2", "11", "", 10, 0, "body"⟩, ⟨"body:2", "3", "", 2, 4, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:23", "23", "1", 22, 0, "body"⟩]
def instr_55_externalRefs : List (String × String × Nat) :=
  [("body:19", "ACT-XLV-1860", 399), ("body:24", "Benazir Income Support Programme Ordinance, 2009", 962), ("body:24", "Benazir Income Support Programme Ordinance, 2009", 962)]
def instr_55_defRefs : List (String × String × Nat) :=
  []
def instr_55 : Instr :=
  { code := "ACT-XVIII-2010",
    title := "Benazir Income Support Programme Act, 2010",
    year := 2010,
    sections := instr_55_sections,
    defs := instr_55_defs,
    internalRefs := instr_55_internalRefs,
    externalRefs := instr_55_externalRefs,
    defRefs := instr_55_defRefs }
theorem instr_55_missing_sec : internalMissingSectionFaults instr_55 = [] := by decide +kernel
theorem instr_55_omitted_sec : internalOmittedSectionFaults instr_55 = [] := by decide +kernel
theorem instr_55_missing_sub : internalMissingSubFaults instr_55 = [] := by decide +kernel
theorem instr_55_omitted_sub : internalOmittedSubFaults instr_55 = [] := by decide +kernel
theorem instr_55_external : externalFaults statuteIndex statuteIndexTree instr_55 = [("body:24", "Benazir Income Support Programme Ordinance, 2009"), ("body:24", "Benazir Income Support Programme Ordinance, 2009")] := by decide +kernel
theorem instr_55_defrefs : defRefFaults instr_55 = [] := by decide +kernel
theorem instr_55_dup_secs : duplicateSectionKeys instr_55 = [] := by decide +kernel
theorem instr_55_dup_subs : duplicateSubPaths instr_55 = [] := by decide +kernel
theorem instr_55_body_gaps : bodySectionGaps instr_55 = [] := by decide +kernel

-- ACT-IX-1856: Bills of Lading Act, 1856
def instr_56_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_56_defs : List String :=
  []
def instr_56_internalRefs : List InternalRef :=
  []
def instr_56_externalRefs : List (String × String × Nat) :=
  []
def instr_56_defRefs : List (String × String × Nat) :=
  []
def instr_56 : Instr :=
  { code := "ACT-IX-1856",
    title := "Bills of Lading Act, 1856",
    year := 1856,
    sections := instr_56_sections,
    defs := instr_56_defs,
    internalRefs := instr_56_internalRefs,
    externalRefs := instr_56_externalRefs,
    defRefs := instr_56_defRefs }
theorem instr_56_missing_sec : internalMissingSectionFaults instr_56 = [] := by decide +kernel
theorem instr_56_omitted_sec : internalOmittedSectionFaults instr_56 = [] := by decide +kernel
theorem instr_56_missing_sub : internalMissingSubFaults instr_56 = [] := by decide +kernel
theorem instr_56_omitted_sub : internalOmittedSubFaults instr_56 = [] := by decide +kernel
theorem instr_56_external : externalFaults statuteIndex statuteIndexTree instr_56 = [] := by decide +kernel
theorem instr_56_defrefs : defRefFaults instr_56 = [] := by decide +kernel
theorem instr_56_dup_secs : duplicateSectionKeys instr_56 = [] := by decide +kernel
theorem instr_56_dup_subs : duplicateSubPaths instr_56 = [] := by decide +kernel
theorem instr_56_body_gaps : bodySectionGaps instr_56 = [] := by decide +kernel

-- ACT-II-2026: Biological and Toxin Weapons Convention (Implementation) Act, 2026
def instr_57_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:aid and abetment", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:biological agents", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:biological weapons", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Convention", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:conveyance", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:development", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:central authority", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:enforcement agency", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:equipment", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:export", .inForce⟩, ⟨"j/i", .inForce⟩, ⟨"j/ii", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:oversight committee", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:import", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:material", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:means of delivery", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:permitted purpose", .inForce⟩, ⟨"o/i", .inForce⟩, ⟨"o/ii", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:technology", .inForce⟩, ⟨"q/i", .inForce⟩, ⟨"q/ii", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:toxin", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩]
def instr_57_defs : List String :=
  ["aid and abetment", "biological agents", "biological weapons", "Convention", "conveyance", "development", "central authority", "enforcement agency", "equipment", "export", "oversight committee", "import", "material", "means of delivery", "permitted purpose", "person", "technology", "toxin"]
def instr_57_internalRefs : List InternalRef :=
  [⟨"body:2", "11", "", 10, 3, "body"⟩, ⟨"body:2", "10", "", 9, 3, "body"⟩, ⟨"body:3", "3", "1/a", 2, 1, "body"⟩, ⟨"body:3", "3", "1/b", 2, 2, "body"⟩, ⟨"body:3", "3", "1/c", 2, 3, "body"⟩, ⟨"body:3", "3", "1/d", 2, 4, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "3", "", 2, 7, "body"⟩, ⟨"body:5", "4", "", 3, 2, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩]
def instr_57_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 399), ("body:5", "Delivery System Act, 2004", 962), ("body:8", "ACT-V-1898", 164)]
def instr_57_defRefs : List (String × String × Nat) :=
  []
def instr_57 : Instr :=
  { code := "ACT-II-2026",
    title := "Biological and Toxin Weapons Convention (Implementation) Act, 2026",
    year := 2026,
    sections := instr_57_sections,
    defs := instr_57_defs,
    internalRefs := instr_57_internalRefs,
    externalRefs := instr_57_externalRefs,
    defRefs := instr_57_defRefs }
theorem instr_57_missing_sec : internalMissingSectionFaults instr_57 = [] := by decide +kernel
theorem instr_57_omitted_sec : internalOmittedSectionFaults instr_57 = [] := by decide +kernel
theorem instr_57_missing_sub : internalMissingSubFaults instr_57 = [] := by decide +kernel
theorem instr_57_omitted_sub : internalOmittedSubFaults instr_57 = [] := by decide +kernel
theorem instr_57_external : externalFaults statuteIndex statuteIndexTree instr_57 = [("body:5", "Delivery System Act, 2004")] := by decide +kernel
theorem instr_57_defrefs : defRefFaults instr_57 = [] := by decide +kernel
theorem instr_57_dup_secs : duplicateSectionKeys instr_57 = [] := by decide +kernel
theorem instr_57_dup_subs : duplicateSubPaths instr_57 = [] := by decide +kernel
theorem instr_57_body_gaps : bodySectionGaps instr_57 = [] := by decide +kernel

-- ACT-VI-1886: Births, Deaths and Marriages Registration Act, 1886
def instr_58_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"def:sign", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"def:Registrar of Births and Deaths", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .repealed, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "37", .repealed, []⟩]
def instr_58_defs : List String :=
  ["sign", "prescribed", "Registrar of Births and Deaths"]
def instr_58_internalRefs : List InternalRef :=
  [⟨"body:22", "22", "1", 21, 0, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:26", "19", "", 18, 3, "body"⟩, ⟨"body:32", "11", "1", 10, 0, "body"⟩, ⟨"body:33", "32", "", 28, 0, "body"⟩, ⟨"body:34", "32", "", 28, 0, "body"⟩, ⟨"body:35A", "33", "", 29, 2, "body"⟩, ⟨"body:35A", "32", "", 28, 0, "body"⟩, ⟨"body:35A", "35A", "1", 32, 0, "body"⟩]
def instr_58_externalRefs : List (String × String × Nat) :=
  [("body:6", "ACT-XV-1872", 411), ("body:6", "Parsi Marriage and Divorce Act, 1865", 962), ("body:7", "ACT-XV-1872", 411), ("body:7", "Parsi Marriage and Divorce Act, 1865", 962), ("body:11", "Indian Succession Act, 1865", 962), ("body:14", "ACT-XLV-1860", 399), ("body:28", "Repealing Act, 1938", 962), ("body:32", "ACT-XV-1872", 411), ("body:32", "Parsi Marriage and Divorce Act, 1865", 962)]
def instr_58_defRefs : List (String × String × Nat) :=
  []
def instr_58 : Instr :=
  { code := "ACT-VI-1886",
    title := "Births, Deaths and Marriages Registration Act, 1886",
    year := 1886,
    sections := instr_58_sections,
    defs := instr_58_defs,
    internalRefs := instr_58_internalRefs,
    externalRefs := instr_58_externalRefs,
    defRefs := instr_58_defRefs }
theorem instr_58_missing_sec : internalMissingSectionFaults instr_58 = [] := by decide +kernel
theorem instr_58_omitted_sec : internalOmittedSectionFaults instr_58 = [] := by decide +kernel
theorem instr_58_missing_sub : internalMissingSubFaults instr_58 = [] := by decide +kernel
theorem instr_58_omitted_sub : internalOmittedSubFaults instr_58 = [] := by decide +kernel
theorem instr_58_external : externalFaults statuteIndex statuteIndexTree instr_58 = [("body:6", "Parsi Marriage and Divorce Act, 1865"), ("body:7", "Parsi Marriage and Divorce Act, 1865"), ("body:11", "Indian Succession Act, 1865"), ("body:28", "Repealing Act, 1938"), ("body:32", "Parsi Marriage and Divorce Act, 1865")] := by decide +kernel
theorem instr_58_defrefs : defRefFaults instr_58 = [] := by decide +kernel
theorem instr_58_dup_secs : duplicateSectionKeys instr_58 = [] := by decide +kernel
theorem instr_58_dup_subs : duplicateSubPaths instr_58 = [] := by decide +kernel
theorem instr_58_body_gaps : bodySectionGaps instr_58 = [29, 30, 31] := by decide +kernel

-- ORD-XV-2001: Board of Investment Ordinance, 2001
def instr_59_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:BOI", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:CCOI", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Investment Policy", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:National Industrial Zone", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:President", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Provincial Investment Committee", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Secretary", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Vice-President", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"1/v", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "10A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10C", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10E", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10F", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10G", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10H", .inForce, []⟩,
   ⟨"body", "10I", .inForce, []⟩,
   ⟨"body", "10J", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/b/i", .inForce⟩, ⟨"5/b/ii", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩]
def instr_59_defs : List String :=
  ["BOI", "Chairman", "CCOI", "Investment Policy", "member", "National Industrial Zone", "President", "Provincial Investment Committee", "regulations", "rules", "Secretary", "Vice-President"]
def instr_59_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 9, "body"⟩, ⟨"body:2", "16", "", 25, 0, "body"⟩, ⟨"body:10C", "10B", "", 11, 3, "body"⟩, ⟨"body:10E", "10E", "1", 14, 0, "body"⟩, ⟨"body:10E", "10E", "2", 14, 1, "body"⟩, ⟨"body:19", "19", "4", 28, 3, "body"⟩, ⟨"body:19", "19", "2", 28, 1, "body"⟩, ⟨"body:19", "19", "2", 28, 1, "body"⟩, ⟨"body:19", "19", "3", 28, 2, "body"⟩, ⟨"body:21", "23", "", 32, 2, "body"⟩, ⟨"body:21", "21", "1", 30, 0, "body"⟩, ⟨"body:23", "23", "1", 32, 0, "body"⟩]
def instr_59_externalRefs : List (String × String × Nat) :=
  [("body:10H", "Board of Investment (Amendment) Act, 2023", 962), ("body:18", "ACT-XLV-1860", 399)]
def instr_59_defRefs : List (String × String × Nat) :=
  []
def instr_59 : Instr :=
  { code := "ORD-XV-2001",
    title := "Board of Investment Ordinance, 2001",
    year := 2001,
    sections := instr_59_sections,
    defs := instr_59_defs,
    internalRefs := instr_59_internalRefs,
    externalRefs := instr_59_externalRefs,
    defRefs := instr_59_defRefs }
theorem instr_59_missing_sec : internalMissingSectionFaults instr_59 = [] := by decide +kernel
theorem instr_59_omitted_sec : internalOmittedSectionFaults instr_59 = [] := by decide +kernel
theorem instr_59_missing_sub : internalMissingSubFaults instr_59 = [] := by decide +kernel
theorem instr_59_omitted_sub : internalOmittedSubFaults instr_59 = [] := by decide +kernel
theorem instr_59_external : externalFaults statuteIndex statuteIndexTree instr_59 = [("body:10H", "Board of Investment (Amendment) Act, 2023")] := by decide +kernel
theorem instr_59_defrefs : defRefFaults instr_59 = [] := by decide +kernel
theorem instr_59_dup_secs : duplicateSectionKeys instr_59 = [] := by decide +kernel
theorem instr_59_dup_subs : duplicateSubPaths instr_59 = [] := by decide +kernel
theorem instr_59_body_gaps : bodySectionGaps instr_59 = [] := by decide +kernel

-- ORD-CXXI-2002: Boilers and Pressure Vessels Ordinance, 2002
def instr_60_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:accident", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Ad hoc Technical Committee", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:boiler", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:Chief Inspector and Deputy Chief Inspector", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:department", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:design specification", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:economizer", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:Inspector", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:Inspection Authority", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:manufacturer", .inForce⟩, ⟨"1/k/i", .inForce⟩, ⟨"1/k/ii", .inForce⟩, ⟨"1/k/iii", .inForce⟩, ⟨"1/k/iv", .inForce⟩, ⟨"1/k/v", .inForce⟩, ⟨"1/k/vi", .inForce⟩, ⟨"1/k/vii", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:owner", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:pressure vessel", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:Registration Certificate", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_60_defs : List String :=
  ["accident", "Ad hoc Technical Committee", "Board", "boiler", "Chief Inspector and Deputy Chief Inspector", "department", "design specification", "economizer", "Inspector", "Inspection Authority", "manufacturer", "owner", "prescribed", "pressure vessel", "Registration Certificate"]
def instr_60_internalRefs : List InternalRef :=
  [⟨"body:2", "26", "", 25, 7, "body"⟩, ⟨"body:2", "25", "", 24, 9, "body"⟩, ⟨"body:2", "7", "", 6, 11, "body"⟩, ⟨"body:2", "2", "1/k", 1, 21, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "2", 6, 1, "body"⟩, ⟨"body:8", "8", "2", 7, 6, "body"⟩, ⟨"body:8", "8", "3", 7, 7, "body"⟩, ⟨"body:8", "8", "5", 7, 10, "body"⟩, ⟨"body:9", "8", "3", 7, 7, "body"⟩, ⟨"body:9", "8", "4", 7, 9, "body"⟩, ⟨"body:9", "8", "1", 7, 0, "body"⟩, ⟨"body:9", "8", "1/b", 7, 2, "body"⟩, ⟨"body:9", "8", "1/c", 7, 3, "body"⟩, ⟨"body:9", "8", "1/d", 7, 4, "body"⟩, ⟨"body:9", "8", "1/e", 7, 5, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:10", "8", "1/b", 7, 2, "body"⟩, ⟨"body:10", "8", "1/c", 7, 3, "body"⟩, ⟨"body:10", "8", "1/d", 7, 4, "body"⟩, ⟨"body:10", "8", "1/e", 7, 5, "body"⟩, ⟨"body:11", "11", "1/d", 10, 4, "body"⟩, ⟨"body:13", "7", "", 6, 11, "body"⟩, ⟨"body:13", "8", "", 7, 17, "body"⟩, ⟨"body:13", "10", "", 9, 3, "body"⟩, ⟨"body:18", "17", "", 16, 8, "body"⟩, ⟨"body:19", "9", "", 8, 5, "body"⟩, ⟨"body:19", "14", "", 13, 2, "body"⟩, ⟨"body:19", "14", "", 13, 2, "body"⟩, ⟨"body:21", "6", "", 5, 5, "body"⟩, ⟨"body:21", "7", "8", 6, 9, "body"⟩, ⟨"body:21", "12", "", 11, 0, "body"⟩, ⟨"body:21", "16", "", 15, 2, "body"⟩, ⟨"body:31", "29", "", 28, 11, "body"⟩, ⟨"body:31", "30", "", 29, 6, "body"⟩, ⟨"body:32", "29", "", 28, 11, "body"⟩, ⟨"body:32", "30", "", 29, 6, "body"⟩]
def instr_60_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-XLV-1860", 399), ("body:24", "ACT-V-1898", 164), ("body:38", "Boilers Act, 1923", 962), ("body:38", "Boilers Act, 1923", 962), ("body:38", "Boilers Act, 1923", 962)]
def instr_60_defRefs : List (String × String × Nat) :=
  []
def instr_60 : Instr :=
  { code := "ORD-CXXI-2002",
    title := "Boilers and Pressure Vessels Ordinance, 2002",
    year := 2002,
    sections := instr_60_sections,
    defs := instr_60_defs,
    internalRefs := instr_60_internalRefs,
    externalRefs := instr_60_externalRefs,
    defRefs := instr_60_defRefs }
theorem instr_60_missing_sec : internalMissingSectionFaults instr_60 = [] := by decide +kernel
theorem instr_60_omitted_sec : internalOmittedSectionFaults instr_60 = [] := by decide +kernel
theorem instr_60_missing_sub : internalMissingSubFaults instr_60 = [] := by decide +kernel
theorem instr_60_omitted_sub : internalOmittedSubFaults instr_60 = [] := by decide +kernel
theorem instr_60_external : externalFaults statuteIndex statuteIndexTree instr_60 = [("body:38", "Boilers Act, 1923"), ("body:38", "Boilers Act, 1923"), ("body:38", "Boilers Act, 1923")] := by decide +kernel
theorem instr_60_defrefs : defRefFaults instr_60 = [] := by decide +kernel
theorem instr_60_dup_secs : duplicateSectionKeys instr_60 = [] := by decide +kernel
theorem instr_60_dup_subs : duplicateSubPaths instr_60 = [] := by decide +kernel
theorem instr_60_body_gaps : bodySectionGaps instr_60 = [] := by decide +kernel

-- ACT-III-1992: Bonded Labour System (Abolition) Act, 1992
def instr_61_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:bonded debt", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:bonded labour", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:bonded labourer", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:bonded labour system", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"e/iii", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"def:family", .inForce⟩, ⟨"4/f/i", .inForce⟩, ⟨"4/f/ii", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩]
def instr_61_defs : List String :=
  ["bonded debt", "bonded labour", "bonded labourer", "bonded labour system", "family", "prescribed"]
def instr_61_internalRefs : List InternalRef :=
  [⟨"body:6", "6", "5", 5, 4, "body"⟩, ⟨"body:6", "6", "4", 5, 3, "body"⟩, ⟨"body:6", "6", "5", 5, 4, "body"⟩, ⟨"body:6", "6", "6", 5, 6, "body"⟩, ⟨"body:6", "6", "7", 5, 7, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "2", 7, 1, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:10", "9", "", 8, 0, "body"⟩, ⟨"body:10", "9", "", 8, 0, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩]
def instr_61_externalRefs : List (String × String × Nat) :=
  [("body:14", "ACT-XLV-1860", 399)]
def instr_61_defRefs : List (String × String × Nat) :=
  []
def instr_61 : Instr :=
  { code := "ACT-III-1992",
    title := "Bonded Labour System (Abolition) Act, 1992",
    year := 1992,
    sections := instr_61_sections,
    defs := instr_61_defs,
    internalRefs := instr_61_internalRefs,
    externalRefs := instr_61_externalRefs,
    defRefs := instr_61_defRefs }
theorem instr_61_missing_sec : internalMissingSectionFaults instr_61 = [] := by decide +kernel
theorem instr_61_omitted_sec : internalOmittedSectionFaults instr_61 = [] := by decide +kernel
theorem instr_61_missing_sub : internalMissingSubFaults instr_61 = [] := by decide +kernel
theorem instr_61_omitted_sub : internalOmittedSubFaults instr_61 = [] := by decide +kernel
theorem instr_61_external : externalFaults statuteIndex statuteIndexTree instr_61 = [] := by decide +kernel
theorem instr_61_defrefs : defRefFaults instr_61 = [] := by decide +kernel
theorem instr_61_dup_secs : duplicateSectionKeys instr_61 = [] := by decide +kernel
theorem instr_61_dup_subs : duplicateSubPaths instr_61 = [] := by decide +kernel
theorem instr_61_body_gaps : bodySectionGaps instr_61 = [] := by decide +kernel

-- ACT-VIII-1873: Canal and Drainage Act,1873
def instr_62_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"def:Canal", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:water-course", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:drainage-work", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:vessel", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:Commissioner", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:Collector", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:Canal-officer", .inForce⟩, ⟨"def:Superintending Canal-officer", .inForce⟩, ⟨"def:Divisional Canal-officer", .inForce⟩, ⟨"def:Sub-Divisional Canal-officer", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:district", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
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
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"a", .inForce⟩, ⟨"a", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/f", .inForce⟩]⟩,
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
   ⟨"body", "47", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, []⟩,
   ⟨"body", "63", .inForce, [⟨"def:labourer", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, []⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, []⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, []⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, []⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def instr_62_defs : List String :=
  ["Canal", "water-course", "drainage-work", "vessel", "Commissioner", "Collector", "Canal-officer", "Superintending Canal-officer", "Divisional Canal-officer", "Sub-Divisional Canal-officer", "district", "labourer"]
def instr_62_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "7", 2, 16, "body"⟩, ⟨"body:7", "8", "", 7, 10, "body"⟩, ⟨"body:8", "8", "a", 7, 0, "body"⟩, ⟨"body:8", "8", "b", 7, 1, "body"⟩, ⟨"body:8", "8", "c", 7, 2, "body"⟩, ⟨"body:8", "8", "d", 7, 3, "body"⟩, ⟨"body:8", "8", "e", 7, 4, "body"⟩, ⟨"body:8", "8", "f", 7, 5, "body"⟩, ⟨"body:8", "8", "g", 7, 6, "body"⟩, ⟨"body:8", "8", "a", 7, 0, "body"⟩, ⟨"body:8", "8", "b", 7, 1, "body"⟩, ⟨"body:8", "8", "c", 7, 2, "body"⟩, ⟨"body:11", "8", "", 7, 10, "body"⟩, ⟨"body:22", "28", "", 27, 0, "body"⟩, ⟨"body:23", "28", "", 27, 0, "body"⟩, ⟨"body:24", "22", "", 21, 2, "body"⟩, ⟨"body:24", "23", "", 22, 5, "body"⟩, ⟨"body:26", "21", "", 20, 3, "body"⟩, ⟨"body:26", "22", "", 21, 2, "body"⟩, ⟨"body:27", "28", "", 27, 0, "body"⟩, ⟨"body:29", "22", "", 21, 2, "body"⟩, ⟨"body:35", "33", "", 32, 0, "body"⟩, ⟨"body:35", "34", "", 33, 0, "body"⟩, ⟨"body:35", "33", "", 32, 0, "body"⟩, ⟨"body:35", "34", "", 33, 0, "body"⟩, ⟨"body:35", "75", "", 74, 5, "body"⟩, ⟨"body:46", "45", "", 44, 0, "body"⟩, ⟨"body:48", "45", "", 44, 0, "body"⟩, ⟨"body:48", "46", "", 45, 0, "body"⟩, ⟨"body:48", "47", "", 46, 3, "body"⟩, ⟨"body:53", "51", "", 50, 0, "body"⟩, ⟨"body:53", "52", "", 51, 0, "body"⟩, ⟨"body:55", "3", "", 2, 23, "body"⟩, ⟨"body:58", "14", "", 13, 0, "body"⟩, ⟨"body:60", "45", "", 44, 0, "body"⟩, ⟨"body:60", "46", "", 45, 0, "body"⟩, ⟨"body:60", "47", "", 46, 3, "body"⟩, ⟨"body:61", "55", "", 54, 0, "body"⟩, ⟨"body:61", "57", "", 56, 0, "body"⟩, ⟨"body:61", "10", "", 9, 1, "body"⟩]
def instr_62_externalRefs : List (String × String × Nat) :=
  [("body:8", "ACT-IX-1908", 106), ("body:8", "ACT-IX-1908", 106), ("body:10", "ACT-I-1894", 5), ("body:15", "ACT-I-1894", 5), ("body:28", "ACT-I-1894", 5), ("body:32", "Indian Limitation Act, 1877", 962), ("body:50", "ACT-V-1898", 164), ("body:69", "ACT-V-1908", 165)]
def instr_62_defRefs : List (String × String × Nat) :=
  [("body:74", "Canal", 0)]
def instr_62 : Instr :=
  { code := "ACT-VIII-1873",
    title := "Canal and Drainage Act,1873",
    year := 1873,
    sections := instr_62_sections,
    defs := instr_62_defs,
    internalRefs := instr_62_internalRefs,
    externalRefs := instr_62_externalRefs,
    defRefs := instr_62_defRefs }
theorem instr_62_missing_sec : internalMissingSectionFaults instr_62 = [] := by decide +kernel
theorem instr_62_omitted_sec : internalOmittedSectionFaults instr_62 = [] := by decide +kernel
theorem instr_62_missing_sub : internalMissingSubFaults instr_62 = [] := by decide +kernel
theorem instr_62_omitted_sub : internalOmittedSubFaults instr_62 = [] := by decide +kernel
theorem instr_62_external : externalFaults statuteIndex statuteIndexTree instr_62 = [("body:32", "Indian Limitation Act, 1877")] := by decide +kernel
theorem instr_62_defrefs : defRefFaults instr_62 = [] := by decide +kernel
theorem instr_62_dup_secs : duplicateSectionKeys instr_62 = [] := by decide +kernel
theorem instr_62_dup_subs : duplicateSubPaths instr_62 = [("body:8", "b"), ("body:32", "a")] := by decide +kernel
theorem instr_62_body_gaps : bodySectionGaps instr_62 = [] := by decide +kernel

-- ACT-XXIV-2024: Cannabis Control and Regulatory Authority Act, 2024
def instr_63_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:cannabis", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:cannabis plant", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:cannabis resin", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:cultivation", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:derivative", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:Director General", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:Division concerned", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:DRAP", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:Force", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:hemp", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:licence", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:licensee", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:manufacture", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:policy", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:PCSIR", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:production", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"def:regulated activity", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"def:Regulation", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:THC content", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/f/i", .inForce⟩, ⟨"1/f/ii", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/a/i", .inForce⟩, ⟨"4/a/ii", .inForce⟩, ⟨"4/a/iii", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"4/b/iii", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/c/i", .inForce⟩, ⟨"4/c/ii", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_63_sections_1 : List Section :=
  [⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩]
def instr_63_sections : List Section :=
  instr_63_sections_0 ++ (instr_63_sections_1)
def instr_63_defs : List String :=
  ["Authority", "cannabis", "cannabis plant", "cannabis resin", "cultivation", "derivative", "Director General", "Division concerned", "DRAP", "Force", "hemp", "licence", "licensee", "manufacture", "Member", "policy", "PCSIR", "prescribed", "production", "regulated activity", "Regulation", "THC content"]
def instr_63_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 4, "body"⟩, ⟨"body:4", "4", "1/f", 3, 6, "body"⟩, ⟨"body:4", "4", "1/f", 3, 6, "body"⟩, ⟨"body:4", "4", "1/f", 3, 6, "body"⟩, ⟨"body:4", "4", "1/f", 3, 6, "body"⟩, ⟨"body:5", "5", "3", 4, 22, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:12", "12", "3", 11, 4, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:23", "23", "1", 22, 0, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:24", "24", "2", 23, 1, "body"⟩, ⟨"body:28", "28", "1", 27, 0, "body"⟩, ⟨"body:29", "29", "2", 28, 2, "body"⟩]
def instr_63_externalRefs : List (String × String × Nat) :=
  [("body:2", "Drug Regulatory Authority of Pakistan Act, 2012", 962), ("body:2", "Anti-Narcotics Force Act, 1997", 962), ("body:2", "ACT-XXX-1973", 589), ("body:2", "ACT-XXXI-1976", 603), ("body:2", "Anti-Narcotics Force Act, 1997", 962), ("body:2", "ACT-XXV-1997", 554), ("body:2", "Drug Regulatory Authority of Pakistan Act, 2012", 962), ("body:8", "ACT-XLV-1860", 399), ("body:8", "ACT-LXXI-1973", 151), ("body:16", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:16", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:18", "ACT-V-2019-2", 186), ("body:19", "ACT-V-2019-2", 186), ("body:20", "ACT-XIX-2017", 374), ("body:21", "ACT-XXXI-1976", 603), ("body:21", "Drug Regulatory Authority of Pakistan Act, 2012", 962), ("body:21", "Drug Regulatory Authority of Pakistan Act, 2012", 962), ("body:25", "ACT-XXV-1997", 554), ("body:30", "ACT-XXV-1997", 554), ("body:30", "Anti- Narcotics Act, 1997", 962), ("body:30", "ACT-XXV-1997", 554), ("body:34", "Anti-Narcotics Act, 1997", 962), ("body:34", "ACT-XXV-1997", 554)]
def instr_63_defRefs : List (String × String × Nat) :=
  []
def instr_63 : Instr :=
  { code := "ACT-XXIV-2024",
    title := "Cannabis Control and Regulatory Authority Act, 2024",
    year := 2024,
    sections := instr_63_sections,
    defs := instr_63_defs,
    internalRefs := instr_63_internalRefs,
    externalRefs := instr_63_externalRefs,
    defRefs := instr_63_defRefs }
theorem instr_63_missing_sec : internalMissingSectionFaults instr_63 = [] := by decide +kernel
theorem instr_63_omitted_sec : internalOmittedSectionFaults instr_63 = [] := by decide +kernel
theorem instr_63_missing_sub : internalMissingSubFaults instr_63 = [] := by decide +kernel
theorem instr_63_omitted_sub : internalOmittedSubFaults instr_63 = [] := by decide +kernel
theorem instr_63_external : externalFaults statuteIndex statuteIndexTree instr_63 = [("body:2", "Drug Regulatory Authority of Pakistan Act, 2012"), ("body:2", "Anti-Narcotics Force Act, 1997"), ("body:2", "Anti-Narcotics Force Act, 1997"), ("body:2", "Drug Regulatory Authority of Pakistan Act, 2012"), ("body:16", "the Constitution of the Islamic Republic of Pakistan"), ("body:16", "the Constitution of the Islamic Republic of Pakistan"), ("body:21", "Drug Regulatory Authority of Pakistan Act, 2012"), ("body:21", "Drug Regulatory Authority of Pakistan Act, 2012"), ("body:30", "Anti- Narcotics Act, 1997"), ("body:34", "Anti-Narcotics Act, 1997")] := by decide +kernel
theorem instr_63_defrefs : defRefFaults instr_63 = [] := by decide +kernel
theorem instr_63_dup_secs : duplicateSectionKeys instr_63 = [] := by decide +kernel
def instr_63_dup_subs_expected_0 : List (String × String) := []
theorem instr_63_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_63_sections_0, [], [], [], []⟩ = instr_63_dup_subs_expected_0 := by decide +kernel
def instr_63_dup_subs_expected_1 : List (String × String) := []
theorem instr_63_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_63_sections_1, [], [], [], []⟩ = instr_63_dup_subs_expected_1 := by decide +kernel
theorem instr_63_dup_subs : duplicateSubPaths instr_63 = instr_63_dup_subs_expected_0 ++ (instr_63_dup_subs_expected_1) := ((splitDupSub instr_63_sections_0 (instr_63_sections_1)).trans (appEq instr_63_dup_subs_0 instr_63_dup_subs_1))
theorem instr_63_body_gaps : bodySectionGaps instr_63 = [] := by decide +kernel

-- ACT-VI-1923: Cantonments (House-Accommodation) Act, 1923
def instr_64_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Brigade area", .inForce⟩, ⟨"1/b", .omitted⟩, ⟨"1/b", .inForce⟩, ⟨"def:Cantonment Board", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Command", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:District", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:house", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:military officer", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:owner", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/i/i", .inForce⟩, ⟨"1/i/ii", .inForce⟩, ⟨"1/i/iii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "8", .omitted, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .omitted, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "34A", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .omitted⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .omitted, []⟩]
def instr_64_defs : List String :=
  ["Brigade area", "Cantonment Board", "Command", "District", "house", "military officer", "owner"]
def instr_64_internalRefs : List InternalRef :=
  [⟨"body:1", "3", "", 2, 2, "body"⟩, ⟨"body:1", "3", "", 2, 2, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:5", "3", "1", 2, 0, "body"⟩, ⟨"body:6", "5", "", 4, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:10", "7", "", 6, 9, "body"⟩, ⟨"body:10", "9", "", 8, 0, "body"⟩, ⟨"body:10", "10", "a", 9, 0, "body"⟩, ⟨"body:11", "7", "", 6, 9, "body"⟩, ⟨"body:11", "7", "", 6, 9, "body"⟩, ⟨"body:11", "7", "", 6, 9, "body"⟩, ⟨"body:12", "7", "", 6, 9, "body"⟩, ⟨"body:14", "7", "", 6, 9, "body"⟩, ⟨"body:14", "7", "", 6, 9, "body"⟩, ⟨"body:15", "7", "", 6, 9, "body"⟩, ⟨"body:15", "30", "", 22, 0, "body"⟩, ⟨"body:15", "32", "2", 24, 2, "body"⟩, ⟨"body:16", "7", "", 6, 9, "body"⟩, ⟨"body:16", "30", "", 22, 0, "body"⟩, ⟨"body:16", "32", "2", 24, 2, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:16", "16", "2", 15, 1, "body"⟩, ⟨"body:17", "16", "1", 15, 0, "body"⟩, ⟨"body:18", "3", "1", 2, 0, "body"⟩, ⟨"body:30", "7", "", 6, 9, "body"⟩, ⟨"body:31", "30", "", 22, 0, "body"⟩, ⟨"body:31", "30", "", 22, 0, "body"⟩, ⟨"body:33", "30", "", 22, 0, "body"⟩, ⟨"body:36", "35", "", 28, 4, "body"⟩, ⟨"body:36", "35", "", 28, 4, "body"⟩, ⟨"body:36", "35", "", 28, 4, "body"⟩, ⟨"body:36", "35", "2/b", 28, 3, "body"⟩]
def instr_64_externalRefs : List (String × String × Nat) :=
  [("body:1", "Cantonments (House- Accommodation) Act, 1902", 962), ("body:2", "ACT-II-1924", 30), ("body:7", "ACT-IV-1882", 76), ("body:9", "Cantonments (House-Accommodation) Act, 1902", 962), ("body:10", "Cantonments (House-Accommodation) Act 1902", 962), ("body:20", "ACT-V-1908", 165), ("body:29", "ACT-V-1908", 165), ("body:34", "ACT-II-1924", 30), ("body:34A", "ACT-IX-1908", 106), ("body:36", "ACT-XLV-1860", 399), ("body:37", "ACT-V-1898", 164)]
def instr_64_defRefs : List (String × String × Nat) :=
  []
def instr_64 : Instr :=
  { code := "ACT-VI-1923",
    title := "Cantonments (House-Accommodation) Act, 1923",
    year := 1923,
    sections := instr_64_sections,
    defs := instr_64_defs,
    internalRefs := instr_64_internalRefs,
    externalRefs := instr_64_externalRefs,
    defRefs := instr_64_defRefs }
theorem instr_64_missing_sec : internalMissingSectionFaults instr_64 = [] := by decide +kernel
theorem instr_64_omitted_sec : internalOmittedSectionFaults instr_64 = [] := by decide +kernel
theorem instr_64_missing_sub : internalMissingSubFaults instr_64 = [] := by decide +kernel
theorem instr_64_omitted_sub : internalOmittedSubFaults instr_64 = [] := by decide +kernel
theorem instr_64_external : externalFaults statuteIndex statuteIndexTree instr_64 = [("body:1", "Cantonments (House- Accommodation) Act, 1902"), ("body:9", "Cantonments (House-Accommodation) Act, 1902"), ("body:10", "Cantonments (House-Accommodation) Act 1902")] := by decide +kernel
theorem instr_64_defrefs : defRefFaults instr_64 = [] := by decide +kernel
theorem instr_64_dup_secs : duplicateSectionKeys instr_64 = [] := by decide +kernel
theorem instr_64_dup_subs : duplicateSubPaths instr_64 = [("body:2", "1/b")] := by decide +kernel
theorem instr_64_body_gaps : bodySectionGaps instr_64 = [22, 23, 24, 25, 26, 27, 28] := by decide +kernel

-- ORD-IV-1948: Cantonments (Requisitioning of Immoveable Property) Ordinance, 1948
def instr_65_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2A", .omitted, []⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5A", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_65_defs : List String :=
  []
def instr_65_internalRefs : List InternalRef :=
  [⟨"body:3", "2", "", 1, 2, "body"⟩, ⟨"body:3", "3", "1", 3, 0, "body"⟩, ⟨"body:3", "3", "3", 3, 2, "body"⟩, ⟨"body:4", "4", "b", 4, 1, "body"⟩, ⟨"body:5", "5", "1", 5, 0, "body"⟩]
def instr_65_externalRefs : List (String × String × Nat) :=
  []
def instr_65_defRefs : List (String × String × Nat) :=
  []
def instr_65 : Instr :=
  { code := "ORD-IV-1948",
    title := "Cantonments (Requisitioning of Immoveable Property) Ordinance, 1948",
    year := 1948,
    sections := instr_65_sections,
    defs := instr_65_defs,
    internalRefs := instr_65_internalRefs,
    externalRefs := instr_65_externalRefs,
    defRefs := instr_65_defRefs }
theorem instr_65_missing_sec : internalMissingSectionFaults instr_65 = [] := by decide +kernel
theorem instr_65_omitted_sec : internalOmittedSectionFaults instr_65 = [] := by decide +kernel
theorem instr_65_missing_sub : internalMissingSubFaults instr_65 = [] := by decide +kernel
theorem instr_65_omitted_sub : internalOmittedSubFaults instr_65 = [] := by decide +kernel
theorem instr_65_external : externalFaults statuteIndex statuteIndexTree instr_65 = [] := by decide +kernel
theorem instr_65_defrefs : defRefFaults instr_65 = [] := by decide +kernel
theorem instr_65_dup_secs : duplicateSectionKeys instr_65 = [] := by decide +kernel
theorem instr_65_dup_subs : duplicateSubPaths instr_65 = [] := by decide +kernel
theorem instr_65_body_gaps : bodySectionGaps instr_65 = [] := by decide +kernel

-- ACT-II-1924: Cantonments Act, 1924
def instr_66_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:administrative division", .inForce⟩, ⟨"ia", .inForce⟩, ⟨"def:advertisement", .inForce⟩, ⟨"ib", .inForce⟩, ⟨"def:armed forces", .inForce⟩, ⟨"ib/ic", .inForce⟩, ⟨"def:Assistant Health Officer", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:brigade area", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:building", .inForce⟩, ⟨"v", .omitted⟩, ⟨"vi", .omitted⟩, ⟨"vii", .inForce⟩, ⟨"def:casual vacancy", .inForce⟩, ⟨"viia", .inForce⟩, ⟨"def:sub-classification", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:Competent Authority", .inForce⟩, ⟨"ix", .omitted⟩, ⟨"x", .inForce⟩, ⟨"def:dairy", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:dairyman", .inForce⟩, ⟨"xia", .inForce⟩, ⟨"def:elected member", .inForce⟩, ⟨"xib", .inForce⟩, ⟨"def:entitled consumer", .inForce⟩, ⟨"xii", .omitted⟩, ⟨"xiii", .inForce⟩, ⟨"def:deputy executive officer", .inForce⟩, ⟨"xiiia", .inForce⟩, ⟨"def:fee", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:Health Officer", .inForce⟩, ⟨"xiva", .inForce⟩, ⟨"def:garrison area", .inForce⟩, ⟨"xv", .omitted⟩, ⟨"xvi", .inForce⟩, ⟨"def:hut", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:infectious or contagious disease", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:intoxicating drug", .inForce⟩, ⟨"xixa", .inForce⟩, ⟨"def:land use", .inForce⟩, ⟨"xixb", .inForce⟩, ⟨"def:land use plan", .inForce⟩, ⟨"xixb/xixc", .inForce⟩, ⟨"def:lay out plan", .inForce⟩, ⟨"xixb/xixd", .inForce⟩, ⟨"def:Maintenance Engineer", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:market", .inForce⟩, ⟨"def:Military Estates Officer", .inForce⟩, ⟨"xxa", .inForce⟩, ⟨"def:military lands", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:Military officer", .inForce⟩, ⟨"xxi/a", .inForce⟩, ⟨"xxi/b", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:nuisance", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:occupier", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:Officer Commanding the District", .inForce⟩, ⟨"xxiva", .inForce⟩, ⟨"def:Officer Commanding the station", .inForce⟩, ⟨"xxv", .omitted⟩, ⟨"xxvi", .inForce⟩, ⟨"def:owner", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:party wall", .inForce⟩, ⟨"xxviia", .inForce⟩, ⟨"def:peasant", .inForce⟩, ⟨"xxviib", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:private market", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"def:private slaughter-house", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"def:public market", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"def:public place", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"def:public slaughter-house", .inForce⟩, ⟨"xxxiia", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"xxxiib", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"xxxiib/xxxiic", .inForce⟩, ⟨"def:right of way", .inForce⟩, ⟨"xxxiib/xxxiid", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"xxxiib/xxxiie", .inForce⟩, ⟨"def:scheme", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"def:shed", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"def:slaughter-house", .inForce⟩, ⟨"xxxv", .inForce⟩, ⟨"def:soldier", .inForce⟩, ⟨"xxxvi", .inForce⟩, ⟨"def:spirituous liquor", .inForce⟩, ⟨"xxxvii", .inForce⟩, ⟨"def:street", .inForce⟩, ⟨"xxxviii", .inForce⟩, ⟨"def:vehicle", .inForce⟩, ⟨"xxxix", .inForce⟩, ⟨"def:water-works", .inForce⟩, ⟨"xxxixa", .inForce⟩, ⟨"xl", .inForce⟩, ⟨"def:year", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "8A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "9A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "15", .omitted, []⟩,
   ⟨"body", "15A", .omitted, []⟩,
   ⟨"body", "15B", .omitted, []⟩,
   ⟨"body", "15C", .omitted, []⟩,
   ⟨"body", "15D", .omitted, []⟩,
   ⟨"body", "15E", .omitted, []⟩,
   ⟨"body", "15F", .omitted, []⟩,
   ⟨"body", "15G", .omitted, []⟩,
   ⟨"body", "15H", .omitted, []⟩,
   ⟨"body", "15I", .omitted, []⟩,
   ⟨"body", "16", .omitted, []⟩,
   ⟨"body", "17", .omitted, []⟩,
   ⟨"body", "18", .omitted, []⟩,
   ⟨"body", "19", .omitted, []⟩,
   ⟨"body", "19A", .inForce, []⟩,
   ⟨"body", "19B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19C", .inForce, []⟩,
   ⟨"body", "19D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19E", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_66_sections_1 : List Section :=
  [⟨"body", "19F", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "19G", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19H", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "19I", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19J", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "19K", .inForce, []⟩,
   ⟨"body", "19L", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "19M", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19N", .inForce, []⟩,
   ⟨"body", "19O", .inForce, []⟩,
   ⟨"body", "19P", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩, ⟨"2/b/iv", .inForce⟩, ⟨"2/b/v", .inForce⟩, ⟨"2/b/vi", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/a/i", .inForce⟩, ⟨"4/a/ii", .inForce⟩, ⟨"4/a/iii", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/c/i", .inForce⟩, ⟨"4/c/ii", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"5/g", .inForce⟩, ⟨"5/g/i", .inForce⟩, ⟨"5/g/ii", .inForce⟩, ⟨"5/g/iii", .inForce⟩, ⟨"5/h", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/b/i", .inForce⟩, ⟨"6/b/ii", .inForce⟩, ⟨"6/b/ii", .inForce⟩, ⟨"6/b/iv", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/c/i", .inForce⟩, ⟨"7/c/ii", .inForce⟩, ⟨"7/c/iii", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"8/c/i", .inForce⟩, ⟨"8/c/ii", .inForce⟩, ⟨"8/c/iii", .inForce⟩, ⟨"8/d", .inForce⟩, ⟨"8/e", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"9/c", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/a", .inForce⟩, ⟨"10/b", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/a", .inForce⟩, ⟨"11/b", .inForce⟩, ⟨"11/c", .inForce⟩, ⟨"11/d", .inForce⟩, ⟨"11/e", .inForce⟩, ⟨"11/f", .inForce⟩, ⟨"11/g", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩]⟩,
   ⟨"body", "19Q", .inForce, []⟩,
   ⟨"body", "19R", .inForce, []⟩,
   ⟨"body", "19S", .inForce, []⟩,
   ⟨"body", "19T", .inForce, []⟩,
   ⟨"body", "19U", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "26", .omitted, []⟩,
   ⟨"body", "27", .omitted, []⟩,
   ⟨"body", "28", .omitted, []⟩,
   ⟨"body", "29", .omitted, []⟩,
   ⟨"body", "30", .omitted, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .omitted, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "36A", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "43A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43B", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "45A", .inForce, []⟩,
   ⟨"body", "46", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩]
def instr_66_sections_2 : List Section :=
  [⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "64", .inForce, [⟨"def:annual value", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, []⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, []⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, []⟩,
   ⟨"body", "76", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, []⟩,
   ⟨"body", "77A", .inForce, []⟩,
   ⟨"body", "78", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "79", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, []⟩,
   ⟨"body", "81", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "82", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "85", .inForce, []⟩,
   ⟨"body", "86", .inForce, []⟩,
   ⟨"body", "87", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "88", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "89", .inForce, []⟩,
   ⟨"body", "89A", .inForce, []⟩,
   ⟨"body", "90", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "92", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "92A", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "93", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "94", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "95", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "96", .inForce, []⟩,
   ⟨"body", "97", .inForce, []⟩,
   ⟨"body", "98", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "99", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "99A", .inForce, []⟩,
   ⟨"body", "100", .inForce, []⟩,
   ⟨"body", "101", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "102", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "103", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "104", .inForce, []⟩,
   ⟨"body", "105", .inForce, []⟩,
   ⟨"body", "106", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "107", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "108", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "109", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "110", .inForce, []⟩,
   ⟨"body", "111", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "112", .inForce, []⟩,
   ⟨"body", "113", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "114", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "115", .inForce, []⟩]
def instr_66_sections_3 : List Section :=
  [⟨"body", "116", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩, ⟨"u", .inForce⟩, ⟨"v", .inForce⟩, ⟨"w", .inForce⟩, ⟨"x", .inForce⟩, ⟨"y", .inForce⟩]⟩,
   ⟨"body", "116A", .inForce, []⟩,
   ⟨"body", "117", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "117A", .inForce, []⟩,
   ⟨"body", "118", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/a/v", .inForce⟩, ⟨"1/a/vi", .inForce⟩, ⟨"1/a/vii", .inForce⟩, ⟨"1/a/viii", .inForce⟩, ⟨"1/a/ix", .inForce⟩, ⟨"1/a/x", .inForce⟩, ⟨"1/a/xi", .inForce⟩, ⟨"1/a/xii", .inForce⟩, ⟨"1/a/xiii", .inForce⟩, ⟨"1/a/xiv", .inForce⟩, ⟨"1/a/xv", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/j/i", .inForce⟩, ⟨"1/j/ii", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "119", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩]⟩,
   ⟨"body", "120", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "121", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "122", .inForce, []⟩,
   ⟨"body", "123", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "124", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "125", .inForce, []⟩,
   ⟨"body", "126", .inForce, []⟩,
   ⟨"body", "127", .inForce, []⟩,
   ⟨"body", "128", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "129", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "130", .inForce, []⟩,
   ⟨"body", "131", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "132", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "133", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "134", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "135", .inForce, []⟩,
   ⟨"body", "136", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "137", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "138", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "139", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "140", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "141", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "142", .inForce, []⟩,
   ⟨"body", "143", .inForce, []⟩,
   ⟨"body", "144", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "145", .inForce, []⟩,
   ⟨"body", "146", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "147", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "148", .inForce, []⟩,
   ⟨"body", "149", .inForce, []⟩,
   ⟨"body", "150", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "151", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "152", .inForce, []⟩,
   ⟨"body", "153", .inForce, []⟩,
   ⟨"body", "154", .inForce, []⟩,
   ⟨"body", "155", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "156", .inForce, []⟩,
   ⟨"body", "157", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "158", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "159", .inForce, []⟩,
   ⟨"body", "160", .inForce, []⟩,
   ⟨"body", "161", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "162", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "163", .inForce, []⟩,
   ⟨"body", "164", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "165", .inForce, []⟩,
   ⟨"body", "166", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "167", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "168", .inForce, []⟩,
   ⟨"body", "169", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "170", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "171", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "172", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_66_sections_4 : List Section :=
  [⟨"body", "173", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "174", .inForce, []⟩,
   ⟨"body", "175", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "176", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "177", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "178", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "178A", .inForce, []⟩,
   ⟨"body", "178AA", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "179", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "179A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "180", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "181", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "182", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "183", .inForce, []⟩,
   ⟨"body", "183A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "184", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "185", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "186", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"f/i", .inForce⟩, ⟨"f/ii", .inForce⟩, ⟨"f/iii", .inForce⟩, ⟨"f/iv", .inForce⟩, ⟨"f/v", .inForce⟩, ⟨"f/vi", .inForce⟩, ⟨"f/vii", .inForce⟩, ⟨"f/viii", .inForce⟩, ⟨"f/ix", .inForce⟩, ⟨"f/x", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "187", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "188", .inForce, []⟩,
   ⟨"body", "189", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "190", .inForce, []⟩,
   ⟨"body", "191", .inForce, []⟩,
   ⟨"body", "192", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "193", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "194", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "195", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "196", .inForce, []⟩,
   ⟨"body", "197", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "198", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "199", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "200", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "201", .inForce, []⟩,
   ⟨"body", "202", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "203", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "204", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "205", .inForce, []⟩,
   ⟨"body", "206", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "207", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "208", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "209", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "210", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "211", .inForce, []⟩,
   ⟨"body", "212", .inForce, []⟩,
   ⟨"body", "213", .inForce, []⟩,
   ⟨"body", "214", .inForce, []⟩,
   ⟨"body", "215", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩]⟩,
   ⟨"body", "216", .inForce, []⟩,
   ⟨"body", "216", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "217", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_66_sections_5 : List Section :=
  [⟨"body", "218", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "219", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "220", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩]⟩,
   ⟨"body", "221", .inForce, []⟩,
   ⟨"body", "222", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "223", .inForce, []⟩,
   ⟨"body", "224", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"c/iv", .inForce⟩, ⟨"c/v", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "225", .inForce, []⟩,
   ⟨"body", "226", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "227", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "228", .inForce, []⟩,
   ⟨"body", "229", .inForce, []⟩,
   ⟨"body", "230", .inForce, []⟩,
   ⟨"body", "231", .inForce, []⟩,
   ⟨"body", "232", .inForce, []⟩,
   ⟨"body", "233", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "234", .inForce, []⟩,
   ⟨"body", "234A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "234B", .inForce, []⟩,
   ⟨"body", "235", .inForce, []⟩,
   ⟨"body", "236", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "237", .inForce, []⟩,
   ⟨"body", "238", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .omitted⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "239", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "240", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "241", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "242", .inForce, []⟩,
   ⟨"body", "243", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "244", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "245", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "246", .inForce, []⟩,
   ⟨"body", "247", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "248", .inForce, []⟩,
   ⟨"body", "249", .inForce, []⟩,
   ⟨"body", "250", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩]⟩,
   ⟨"body", "251", .inForce, []⟩,
   ⟨"body", "252", .inForce, []⟩,
   ⟨"body", "253", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "254", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "255", .inForce, []⟩,
   ⟨"body", "256", .inForce, []⟩,
   ⟨"body", "257", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "258", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "259", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "260", .inForce, []⟩,
   ⟨"body", "261", .inForce, []⟩,
   ⟨"body", "262", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "263", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "264", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "265", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "266", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "267", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "268", .inForce, []⟩,
   ⟨"body", "268A", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "269", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "270", .inForce, []⟩,
   ⟨"body", "271", .inForce, []⟩,
   ⟨"body", "272", .inForce, []⟩,
   ⟨"body", "273", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "274", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "275", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "276", .inForce, []⟩,
   ⟨"body", "277", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "278", .inForce, []⟩,
   ⟨"body", "279", .inForce, []⟩,
   ⟨"body", "280", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/ba", .inForce⟩, ⟨"2/bb", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/cc", .omitted⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/hh", .omitted⟩, ⟨"2/hh/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩]⟩,
   ⟨"body", "281", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "281A", .inForce, []⟩]
def instr_66_sections_6 : List Section :=
  [⟨"body", "282", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩, ⟨"21", .inForce⟩, ⟨"22", .inForce⟩, ⟨"23", .inForce⟩, ⟨"24", .inForce⟩, ⟨"25", .inForce⟩, ⟨"25/a", .inForce⟩, ⟨"25/b", .inForce⟩, ⟨"25/c", .inForce⟩, ⟨"25/d", .inForce⟩, ⟨"25/e", .inForce⟩, ⟨"26", .inForce⟩, ⟨"27", .inForce⟩, ⟨"28", .inForce⟩, ⟨"29", .inForce⟩, ⟨"30", .inForce⟩, ⟨"31", .inForce⟩, ⟨"32", .inForce⟩, ⟨"33", .inForce⟩, ⟨"34", .inForce⟩, ⟨"35", .inForce⟩, ⟨"36", .inForce⟩, ⟨"37", .inForce⟩, ⟨"38", .inForce⟩, ⟨"39", .inForce⟩, ⟨"40", .inForce⟩, ⟨"41", .inForce⟩]⟩,
   ⟨"body", "283", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "284", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "285", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "286", .inForce, []⟩,
   ⟨"body", "286A", .inForce, []⟩,
   ⟨"body", "286B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "287", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "288", .inForce, []⟩,
   ⟨"body", "289", .inForce, []⟩,
   ⟨"body", "290", .inForce, []⟩,
   ⟨"body", "291", .inForce, []⟩,
   ⟨"body", "292", .repealed, []⟩,
   ⟨"body", "292A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch4", "sectionSUBJECT", .inForce, []⟩,
   ⟨"sch4", "partA", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"167", .inForce⟩]⟩,
   ⟨"sch4", "partA/167", .inForce, []⟩,
   ⟨"sch4", "partB", .inForce, [⟨"a", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"a", .inForce⟩, ⟨"v", .inForce⟩, ⟨"a", .inForce⟩, ⟨"a/vii", .inForce⟩, ⟨"a", .inForce⟩, ⟨"a/xii", .inForce⟩, ⟨"a", .inForce⟩, ⟨"a/xiii", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"125", .inForce⟩, ⟨"214", .inForce⟩, ⟨"236", .inForce⟩]⟩,
   ⟨"sch4", "partB/125", .inForce, []⟩,
   ⟨"sch4", "partB/214", .inForce, []⟩,
   ⟨"sch4", "partB/236", .inForce, []⟩]
def instr_66_sections : List Section :=
  instr_66_sections_0 ++ (instr_66_sections_1 ++ (instr_66_sections_2 ++ (instr_66_sections_3 ++ (instr_66_sections_4 ++ (instr_66_sections_5 ++ (instr_66_sections_6))))))
def instr_66_defs : List String :=
  ["administrative division", "advertisement", "armed forces", "Assistant Health Officer", "Board", "brigade area", "building", "casual vacancy", "sub-classification", "Competent Authority", "dairy", "dairyman", "elected member", "entitled consumer", "deputy executive officer", "fee", "Health Officer", "garrison area", "hut", "infectious or contagious disease", "intoxicating drug", "land use", "land use plan", "lay out plan", "Maintenance Engineer", "market", "Military Estates Officer", "military lands", "Military officer", "nuisance", "occupier", "Officer Commanding the District", "Officer Commanding the station", "owner", "party wall", "peasant", "prescribed", "private market", "private slaughter-house", "public market", "public place", "public slaughter-house", "regulations", "right of way", "rules", "scheme", "shed", "slaughter-house", "soldier", "spirituous liquor", "street", "vehicle", "water-works", "year", "annual value"]
def instr_66_internalRefs_0 : List InternalRef :=
  [⟨"body:2", "280", "2/a", 330, 2, "body"⟩, ⟨"body:2", "280", "2/b", 330, 3, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "2", 3, 1, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "4", "", 3, 3, "body"⟩, ⟨"body:6", "3", "", 2, 4, "body"⟩, ⟨"body:7", "4", "", 3, 3, "body"⟩, ⟨"body:8", "6", "", 5, 2, "body"⟩, ⟨"body:8", "7", "", 6, 2, "body"⟩, ⟨"body:9", "54", "", 90, 6, "body"⟩, ⟨"body:13", "13", "1", 14, 4, "body"⟩, ⟨"body:13A", "13A", "3/b", 15, 16, "body"⟩, ⟨"body:13A", "13A", "3/d", 15, 19, "body"⟩, ⟨"body:14", "13A", "", 15, 24, "body"⟩, ⟨"body:14", "13A", "", 15, 24, "body"⟩, ⟨"body:14", "14", "1", 16, 0, "body"⟩, ⟨"body:14", "14", "2/a", 16, 4, "body"⟩, ⟨"body:14", "14", "2/b", 16, 5, "body"⟩, ⟨"body:14", "14", "1", 16, 0, "body"⟩, ⟨"body:14", "14", "1", 16, 0, "body"⟩, ⟨"body:19E", "19C", "", 33, 0, "body"⟩, ⟨"body:19F", "19F", "1", 36, 0, "body"⟩, ⟨"body:19F", "19F", "1", 36, 0, "body"⟩, ⟨"body:19L", "19F", "2", 36, 17, "body"⟩, ⟨"body:19L", "19L", "1", 42, 0, "body"⟩, ⟨"body:19L", "19L", "2", 42, 1, "body"⟩, ⟨"body:19M", "19L", "", 42, 4, "body"⟩, ⟨"body:19M", "19M", "1", 43, 0, "body"⟩, ⟨"body:19M", "19M", "1", 43, 0, "body"⟩, ⟨"body:19P", "19P", "4/a", 46, 13, "body"⟩, ⟨"body:20", "13A", "", 15, 24, "body"⟩, ⟨"body:21", "21", "2", 53, 1, "body"⟩, ⟨"body:21", "21", "3", 53, 2, "body"⟩, ⟨"body:22", "22", "1/c", 54, 3, "body"⟩, ⟨"body:22", "22", "2", 54, 5, "body"⟩, ⟨"body:23", "22", "1", 54, 0, "body"⟩, ⟨"body:23", "22", "2", 54, 5, "body"⟩, ⟨"body:39", "13A", "3", 15, 14, "body"⟩, ⟨"body:39", "14", "1", 16, 0, "body"⟩, ⟨"body:40", "13A", "3", 15, 14, "body"⟩, ⟨"body:40", "14", "1", 16, 0, "body"⟩, ⟨"body:43A", "13A", "", 15, 24, "body"⟩, ⟨"body:43A", "44", "1/e", 79, 5, "body"⟩, ⟨"body:43A", "43A", "1", 77, 0, "body"⟩, ⟨"body:44", "44", "1/e", 79, 5, "body"⟩, ⟨"body:45", "45", "1/b", 80, 5, "body"⟩, ⟨"body:49", "46", "", 82, 3, "body"⟩, ⟨"body:49", "47", "", 83, 0, "body"⟩, ⟨"body:49", "48", "", 84, 2, "body"⟩, ⟨"body:50", "49", "", 85, 3, "body"⟩, ⟨"body:52", "51", "2", 87, 1, "body"⟩, ⟨"body:52", "51", "1", 87, 0, "body"⟩, ⟨"body:53", "51", "2", 87, 1, "body"⟩, ⟨"body:54", "54", "1", 90, 0, "body"⟩, ⟨"body:54", "54", "2/c", 90, 5, "body"⟩, ⟨"body:57", "56", "", 92, 0, "body"⟩, ⟨"body:58", "56", "", 92, 0, "body"⟩, ⟨"body:58", "57", "", 93, 2, "body"⟩, ⟨"body:58", "56", "", 92, 0, "body"⟩, ⟨"body:58", "56", "", 92, 0, "body"⟩, ⟨"body:58", "57", "", 93, 2, "body"⟩, ⟨"body:58", "58", "1", 94, 0, "body"⟩, ⟨"body:58", "58", "2", 94, 1, "body"⟩, ⟨"body:61", "60", "", 96, 2, "body"⟩, ⟨"body:61", "255", "", 304, 0, "body"⟩, ⟨"body:62", "61", "", 97, 5, "body"⟩, ⟨"body:62", "61", "", 97, 5, "body"⟩, ⟨"body:62", "61", "", 97, 5, "body"⟩, ⟨"body:62", "62", "2", 98, 1, "body"⟩, ⟨"body:63", "62", "2", 98, 1, "body"⟩, ⟨"body:64", "64", "a", 100, 1, "body"⟩, ⟨"body:69", "68", "", 104, 4, "body"⟩, ⟨"body:70", "69", "", 105, 2, "body"⟩, ⟨"body:72", "66", "", 102, 0, "body"⟩, ⟨"body:72", "71", "", 107, 8, "body"⟩, ⟨"body:73", "73", "1", 109, 0, "body"⟩, ⟨"body:73", "73", "2", 109, 1, "body"⟩, ⟨"body:74", "179", "", 223, 9, "body"⟩, ⟨"body:74", "74", "1", 110, 0, "body"⟩, ⟨"body:77A", "76", "", 112, 1, "body"⟩, ⟨"body:77A", "77", "", 113, 0, "body"⟩, ⟨"body:78", "76", "", 112, 1, "body"⟩, ⟨"body:78", "77", "", 113, 0, "body"⟩, ⟨"body:78", "75", "", 111, 0, "body"⟩, ⟨"body:78", "76", "", 112, 1, "body"⟩, ⟨"body:78", "77", "", 113, 0, "body"⟩, ⟨"body:79", "76", "", 112, 1, "body"⟩, ⟨"body:79", "77", "", 113, 0, "body"⟩, ⟨"body:79", "79", "1", 116, 0, "body"⟩, ⟨"body:84", "84", "2", 121, 1, "body"⟩, ⟨"body:87", "69", "", 105, 2, "body"⟩, ⟨"body:87", "71", "", 107, 8, "body"⟩, ⟨"body:89A", "89", "", 126, 0, "body"⟩, ⟨"body:92A", "91", "", 129, 2, "body"⟩, ⟨"body:92A", "259", "", 308, 3, "body"⟩, ⟨"body:92A", "84", "", 121, 3, "body"⟩, ⟨"body:93", "92", "", 130, 7, "body"⟩, ⟨"body:94", "93", "2", 132, 7, "body"⟩, ⟨"body:99", "98", "", 137, 1, "body"⟩, ⟨"body:101", "101", "1", 141, 0, "body"⟩, ⟨"body:103", "103", "1", 143, 0, "body"⟩, ⟨"body:107", "107", "3", 147, 2, "body"⟩, ⟨"body:113", "113", "1", 153, 0, "body"⟩, ⟨"body:114", "114", "1", 154, 0, "body"⟩, ⟨"body:116A", "280", "", 330, 17, "body"⟩, ⟨"body:117", "116", "", 156, 25, "body"⟩, ⟨"body:121", "121", "1", 163, 0, "body"⟩, ⟨"body:132", "132", "1", 174, 0, "body"⟩, ⟨"body:134", "134", "1", 176, 0, "body"⟩, ⟨"body:139", "139", "1", 181, 0, "body"⟩, ⟨"body:140", "140", "1", 182, 0, "body"⟩, ⟨"body:140", "140", "1", 182, 0, "body"⟩, ⟨"body:141", "141", "1", 183, 0, "body"⟩, ⟨"body:147", "147", "1", 189, 0, "body"⟩, ⟨"body:148", "145", "", 187, 0, "body"⟩, ⟨"body:148", "146", "", 188, 2, "body"⟩, ⟨"body:148", "147", "", 189, 4, "body"⟩, ⟨"body:151", "151", "1", 193, 0, "body"⟩, ⟨"body:155", "154", "", 196, 0, "body"⟩, ⟨"body:156", "152", "", 194, 0, "body"⟩, ⟨"body:156", "153", "", 195, 0, "body"⟩, ⟨"body:159", "157", "", 199, 3, "body"⟩, ⟨"body:159", "158", "", 200, 2, "body"⟩, ⟨"body:163", "161", "", 203, 1, "body"⟩, ⟨"body:163", "162", "", 204, 3, "body"⟩, ⟨"body:171", "171", "1", 213, 0, "body"⟩, ⟨"body:172", "171", "", 213, 5, "body"⟩, ⟨"body:173", "171", "", 213, 5, "body"⟩, ⟨"body:174", "173", "", 215, 1, "body"⟩, ⟨"body:175", "171", "", 213, 5, "body"⟩, ⟨"body:175", "175", "1", 217, 0, "body"⟩, ⟨"body:176", "171", "", 213, 5, "body"⟩, ⟨"body:176", "175", "", 217, 4, "body"⟩, ⟨"body:176", "175", "", 217, 4, "body"⟩, ⟨"body:176", "176", "1", 218, 0, "body"⟩, ⟨"body:177", "177", "1", 219, 0, "body"⟩, ⟨"body:178AA", "178AA", "1", 222, 0, "body"⟩, ⟨"body:179A", "183", "", 228, 0, "body"⟩, ⟨"body:179A", "183A", "", 229, 1, "body"⟩, ⟨"body:179A", "184", "", 230, 3, "body"⟩, ⟨"body:179A", "185", "", 231, 10, "body"⟩, ⟨"body:180", "179", "", 223, 9, "body"⟩, ⟨"body:180", "180", "1", 225, 0, "body"⟩, ⟨"body:181", "181", "3", 226, 12, "body"⟩, ⟨"body:182", "181", "1", 226, 0, "body"⟩, ⟨"body:184", "179", "", 223, 9, "body"⟩, ⟨"body:184", "180", "", 225, 2, "body"⟩, ⟨"body:184", "181", "1", 226, 0, "body"⟩, ⟨"body:184", "52", "1/b", 88, 2, "body"⟩, ⟨"body:185", "184", "", 230, 3, "body"⟩, ⟨"body:185", "184", "", 230, 3, "body"⟩, ⟨"body:185", "181", "", 226, 19, "body"⟩, ⟨"body:185", "52", "1/b", 88, 2, "body"⟩, ⟨"body:193", "193", "1", 239, 0, "body"⟩, ⟨"body:197", "197", "1", 243, 0, "body"⟩, ⟨"body:202", "202", "1", 248, 0, "body"⟩, ⟨"body:202", "202", "2/a", 248, 3, "body"⟩, ⟨"body:206", "206", "1", 252, 0, "body"⟩, ⟨"body:209", "209", "2", 255, 1, "body"⟩, ⟨"body:210", "210", "1", 256, 0, "body"⟩, ⟨"body:211", "210", "", 256, 25, "body"⟩, ⟨"body:213", "212", "", 258, 0, "body"⟩, ⟨"body:215", "215", "1", 261, 0, "body"⟩, ⟨"body:215", "215", "1", 261, 0, "body"⟩, ⟨"body:215", "215", "2", 261, 3, "body"⟩, ⟨"body:215", "215", "1/b", 261, 2, "body"⟩, ⟨"body:215", "215", "1", 261, 0, "body"⟩, ⟨"body:216", "216", "1", 263, 0, "body"⟩, ⟨"body:216", "216", "1", 263, 0, "body"⟩, ⟨"body:220", "220", "2", 267, 1, "body"⟩, ⟨"body:223", "222", "", 269, 2, "body"⟩, ⟨"body:224", "222", "", 269, 2, "body"⟩, ⟨"body:224", "224", "b", 271, 1, "body"⟩, ⟨"body:224", "224", "c", 271, 2, "body"⟩, ⟨"body:224", "224", "c", 271, 2, "body"⟩, ⟨"body:233", "219", "", 266, 4, "body"⟩, ⟨"body:233", "220", "", 267, 10, "body"⟩, ⟨"body:233", "222", "", 269, 2, "body"⟩, ⟨"body:233", "223", "", 270, 0, "body"⟩, ⟨"body:233", "224", "", 271, 10, "body"⟩, ⟨"body:233", "226", "", 273, 2, "body"⟩, ⟨"body:233", "227", "", 274, 3, "body"⟩, ⟨"body:233", "228", "", 275, 0, "body"⟩, ⟨"body:233", "229", "", 276, 0, "body"⟩, ⟨"body:233", "230", "", 277, 0, "body"⟩, ⟨"body:233", "231", "", 278, 0, "body"⟩, ⟨"body:233", "232", "", 279, 0, "body"⟩, ⟨"body:233", "222", "", 269, 2, "body"⟩, ⟨"body:233", "233", "1", 280, 0, "body"⟩, ⟨"body:234", "233", "", 280, 3, "body"⟩, ⟨"body:234", "234A", "", 282, 4, "body"⟩, ⟨"body:234", "233", "", 280, 3, "body"⟩, ⟨"body:234A", "233", "1", 280, 0, "body"⟩, ⟨"body:234A", "234A", "1", 282, 0, "body"⟩, ⟨"body:234B", "234A", "1", 282, 0, "body"⟩, ⟨"body:238", "238", "1", 287, 0, "body"⟩, ⟨"body:238", "238", "1", 287, 0, "body"⟩, ⟨"body:239", "239", "1", 288, 0, "body"⟩]
def instr_66_internalRefs_1 : List InternalRef :=
  [⟨"body:239", "239", "1", 288, 0, "body"⟩, ⟨"body:239", "239", "3", 288, 3, "body"⟩, ⟨"body:239", "239", "4", 288, 4, "body"⟩, ⟨"body:241", "207", "", 253, 2, "body"⟩, ⟨"body:241", "215", "", 261, 12, "body"⟩, ⟨"body:244", "244", "1", 293, 0, "body"⟩, ⟨"body:250", "236", "", 285, 2, "body"⟩, ⟨"body:257", "256", "", 305, 0, "body"⟩, ⟨"body:257", "256", "", 305, 0, "body"⟩, ⟨"body:257", "256", "", 305, 0, "body"⟩, ⟨"body:257", "257", "1", 306, 0, "body"⟩, ⟨"body:258", "258", "1", 307, 0, "body"⟩, ⟨"body:259", "259", "1", 308, 0, "body"⟩, ⟨"body:261", "262", "", 311, 5, "body"⟩, ⟨"body:262", "261", "", 310, 0, "body"⟩, ⟨"body:263", "262", "", 311, 5, "body"⟩, ⟨"body:268A", "268A", "2", 318, 2, "body"⟩, ⟨"body:273", "273", "1", 323, 0, "body"⟩, ⟨"body:273", "273", "1", 323, 0, "body"⟩, ⟨"body:275", "274", "", 324, 3, "body"⟩, ⟨"body:276", "137", "a", 179, 0, "body"⟩, ⟨"body:276", "140", "", 182, 3, "body"⟩, ⟨"body:276", "176", "", 218, 2, "body"⟩, ⟨"body:276", "238", "", 287, 7, "body"⟩, ⟨"body:278", "277", "", 327, 2, "body"⟩, ⟨"body:280", "116A", "", 157, 0, "body"⟩, ⟨"body:281", "280", "", 330, 17, "body"⟩, ⟨"body:282", "210", "", 256, 25, "body"⟩, ⟨"body:282", "282", "25", 333, 24, "body"⟩, ⟨"body:282", "282", "25", 333, 24, "body"⟩, ⟨"body:290", "289", "", 342, 0, "body"⟩]
def instr_66_internalRefs : List InternalRef :=
  instr_66_internalRefs_0 ++ (instr_66_internalRefs_1)
def instr_66_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan, 1973", 962), ("body:2", "ACT-XXXIX-1952", 632), ("body:2", "ORD-XXXV-1961", 933), ("body:2", "ACT-VI-1953", 199), ("body:2", "ACT-XXXIX-1952", 632), ("body:2", "ORD-XXXV-1961", 933), ("body:2", "ACT-VI-1953", 199), ("body:2", "ACT-XXXIX-1952", 632), ("body:2", "ACT-VI-1953", 199), ("body:2", "Industrial Relations Ordinance, 1969", 962), ("body:9A", "ACT-LXXI-1973", 151), ("body:9A", "ACT-LXXI-1973", 151), ("body:9A", "ORD-XLV-1977", 826), ("body:19B", "ACT-XXXIII-2017", 620), ("body:19G", "ACT-XXXIII-2017", 620), ("body:19Q", "ACT-V-1898", 164), ("body:36", "ACT-XLV-1860", 399), ("body:36A", "ACT-XLV-1860", 399), ("body:58", "ACT-V-1898", 164), ("body:84", "ACT-V-1908", 165), ("body:97", "ACT-XI-1881", 281), ("body:106", "Cantonments Act, 1910", 962), ("body:109", "ACT-IX-1914", 108), ("body:110", "ACT-I-1894", 5), ("body:124", "ORD-XLIII-1979", 819), ("body:136", "ACT-XXV-1934", 550), ("body:151", "ACT-XLV-1860", 399), ("body:173", "ACT-V-1908", 165), ("body:210", "ACT-XXX-1934", 586), ("body:210", "ACT-XII-1919", 303), ("body:238", "ACT-XLV-1860", 399), ("body:238", "ACT-V-1898", 164), ("body:249", "ACT-XLV-1860", 399), ("body:274", "ACT-IX-1908", 106), ("body:287", "ACT-IV-1882", 76), ("body:287", "ACT-IV-1882", 76), ("body:287", "ACT-IV-1882", 76), ("body:287", "ACT-IV-1882", 76), ("body:287", "ACT-XVI-1908", 433), ("body:291", "ACT-IV-1899", 81), ("body:292A", "Cantonments Ordinance, 2002", 962), ("body:292A", "Cantonments Local Government (Elections) Ordinance, 2002", 962), ("body:292A", "Cantonments (Amendment) Act, 2023", 962)]
def instr_66_defRefs : List (String × String × Nat) :=
  [("body:14", "Military officer", 28)]
def instr_66 : Instr :=
  { code := "ACT-II-1924",
    title := "Cantonments Act, 1924",
    year := 1924,
    sections := instr_66_sections,
    defs := instr_66_defs,
    internalRefs := instr_66_internalRefs,
    externalRefs := instr_66_externalRefs,
    defRefs := instr_66_defRefs }
def instr_66_missing_sec_expected_0 : List (String × String) :=
  []
theorem instr_66_missing_sec_0 : internalMissingSectionFaults ⟨"", "", 0, instr_66_sections, [], instr_66_internalRefs_0, [], []⟩ = instr_66_missing_sec_expected_0 := by decide +kernel
def instr_66_missing_sec_expected_1 : List (String × String) :=
  []
theorem instr_66_missing_sec_1 : internalMissingSectionFaults ⟨"", "", 0, instr_66_sections, [], instr_66_internalRefs_1, [], []⟩ = instr_66_missing_sec_expected_1 := by decide +kernel
theorem instr_66_missing_sec : internalMissingSectionFaults instr_66 = instr_66_missing_sec_expected_0 ++ (instr_66_missing_sec_expected_1) :=
  ((splitMissingSection instr_66 instr_66_sections instr_66_internalRefs_0 (instr_66_internalRefs_1) rfl rfl).trans
    (appEq instr_66_missing_sec_0 instr_66_missing_sec_1))
def instr_66_omitted_sec_expected_0 : List (String × String) :=
  []
theorem instr_66_omitted_sec_0 : internalOmittedSectionFaults ⟨"", "", 0, instr_66_sections, [], instr_66_internalRefs_0, [], []⟩ = instr_66_omitted_sec_expected_0 := by decide +kernel
def instr_66_omitted_sec_expected_1 : List (String × String) :=
  []
theorem instr_66_omitted_sec_1 : internalOmittedSectionFaults ⟨"", "", 0, instr_66_sections, [], instr_66_internalRefs_1, [], []⟩ = instr_66_omitted_sec_expected_1 := by decide +kernel
theorem instr_66_omitted_sec : internalOmittedSectionFaults instr_66 = instr_66_omitted_sec_expected_0 ++ (instr_66_omitted_sec_expected_1) :=
  ((splitOmittedSection instr_66 instr_66_sections instr_66_internalRefs_0 (instr_66_internalRefs_1) rfl rfl).trans
    (appEq instr_66_omitted_sec_0 instr_66_omitted_sec_1))
def instr_66_missing_sub_expected_0 : List (String × String × String) :=
  [("body:13", "13", "1")]
theorem instr_66_missing_sub_0 : internalMissingSubFaults ⟨"", "", 0, instr_66_sections, [], instr_66_internalRefs_0, [], []⟩ = instr_66_missing_sub_expected_0 := by decide +kernel
def instr_66_missing_sub_expected_1 : List (String × String × String) :=
  []
theorem instr_66_missing_sub_1 : internalMissingSubFaults ⟨"", "", 0, instr_66_sections, [], instr_66_internalRefs_1, [], []⟩ = instr_66_missing_sub_expected_1 := by decide +kernel
theorem instr_66_missing_sub : internalMissingSubFaults instr_66 = instr_66_missing_sub_expected_0 ++ (instr_66_missing_sub_expected_1) :=
  ((splitMissingSub instr_66 instr_66_sections instr_66_internalRefs_0 (instr_66_internalRefs_1) rfl rfl).trans
    (appEq instr_66_missing_sub_0 instr_66_missing_sub_1))
def instr_66_omitted_sub_expected_0 : List (String × String × String) :=
  []
theorem instr_66_omitted_sub_0 : internalOmittedSubFaults ⟨"", "", 0, instr_66_sections, [], instr_66_internalRefs_0, [], []⟩ = instr_66_omitted_sub_expected_0 := by decide +kernel
def instr_66_omitted_sub_expected_1 : List (String × String × String) :=
  []
theorem instr_66_omitted_sub_1 : internalOmittedSubFaults ⟨"", "", 0, instr_66_sections, [], instr_66_internalRefs_1, [], []⟩ = instr_66_omitted_sub_expected_1 := by decide +kernel
theorem instr_66_omitted_sub : internalOmittedSubFaults instr_66 = instr_66_omitted_sub_expected_0 ++ (instr_66_omitted_sub_expected_1) :=
  ((splitOmittedSub instr_66 instr_66_sections instr_66_internalRefs_0 (instr_66_internalRefs_1) rfl rfl).trans
    (appEq instr_66_omitted_sub_0 instr_66_omitted_sub_1))
theorem instr_66_external : externalFaults statuteIndex statuteIndexTree instr_66 = [("body:2", "the Constitution of the Islamic Republic of Pakistan, 1973"), ("body:2", "Industrial Relations Ordinance, 1969"), ("body:106", "Cantonments Act, 1910"), ("body:292A", "Cantonments Ordinance, 2002"), ("body:292A", "Cantonments Local Government (Elections) Ordinance, 2002"), ("body:292A", "Cantonments (Amendment) Act, 2023")] := by decide +kernel
theorem instr_66_defrefs : defRefFaults instr_66 = [] := by decide +kernel
theorem instr_66_dup_secs : duplicateSectionKeys instr_66 = ["body:216"] := by decide +kernel
def instr_66_dup_subs_expected_0 : List (String × String) := []
theorem instr_66_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_66_sections_0, [], [], [], []⟩ = instr_66_dup_subs_expected_0 := by decide +kernel
def instr_66_dup_subs_expected_1 : List (String × String) := [("body:19P", "6/b/ii")]
theorem instr_66_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_66_sections_1, [], [], [], []⟩ = instr_66_dup_subs_expected_1 := by decide +kernel
def instr_66_dup_subs_expected_2 : List (String × String) := [("body:109", "a"), ("body:109", "b")]
theorem instr_66_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_66_sections_2, [], [], [], []⟩ = instr_66_dup_subs_expected_2 := by decide +kernel
def instr_66_dup_subs_expected_3 : List (String × String) := []
theorem instr_66_dup_subs_3 : duplicateSubPaths ⟨"", "", 0, instr_66_sections_3, [], [], [], []⟩ = instr_66_dup_subs_expected_3 := by decide +kernel
def instr_66_dup_subs_expected_4 : List (String × String) := [("body:185", "1"), ("body:185", "2")]
theorem instr_66_dup_subs_4 : duplicateSubPaths ⟨"", "", 0, instr_66_sections_4, [], [], [], []⟩ = instr_66_dup_subs_expected_4 := by decide +kernel
def instr_66_dup_subs_expected_5 : List (String × String) := []
theorem instr_66_dup_subs_5 : duplicateSubPaths ⟨"", "", 0, instr_66_sections_5, [], [], [], []⟩ = instr_66_dup_subs_expected_5 := by decide +kernel
def instr_66_dup_subs_expected_6 : List (String × String) := [("sch4:partB", "a"), ("sch4:partB", "a"), ("sch4:partB", "a"), ("sch4:partB", "a"), ("sch4:partB", "a"), ("sch4:partB", "a")]
theorem instr_66_dup_subs_6 : duplicateSubPaths ⟨"", "", 0, instr_66_sections_6, [], [], [], []⟩ = instr_66_dup_subs_expected_6 := by decide +kernel
theorem instr_66_dup_subs : duplicateSubPaths instr_66 = instr_66_dup_subs_expected_0 ++ (instr_66_dup_subs_expected_1 ++ (instr_66_dup_subs_expected_2 ++ (instr_66_dup_subs_expected_3 ++ (instr_66_dup_subs_expected_4 ++ (instr_66_dup_subs_expected_5 ++ (instr_66_dup_subs_expected_6)))))) := ((splitDupSub instr_66_sections_0 (instr_66_sections_1 ++ (instr_66_sections_2 ++ (instr_66_sections_3 ++ (instr_66_sections_4 ++ (instr_66_sections_5 ++ (instr_66_sections_6))))))).trans (appEq instr_66_dup_subs_0 ((splitDupSub instr_66_sections_1 (instr_66_sections_2 ++ (instr_66_sections_3 ++ (instr_66_sections_4 ++ (instr_66_sections_5 ++ (instr_66_sections_6)))))).trans (appEq instr_66_dup_subs_1 ((splitDupSub instr_66_sections_2 (instr_66_sections_3 ++ (instr_66_sections_4 ++ (instr_66_sections_5 ++ (instr_66_sections_6))))).trans (appEq instr_66_dup_subs_2 ((splitDupSub instr_66_sections_3 (instr_66_sections_4 ++ (instr_66_sections_5 ++ (instr_66_sections_6)))).trans (appEq instr_66_dup_subs_3 ((splitDupSub instr_66_sections_4 (instr_66_sections_5 ++ (instr_66_sections_6))).trans (appEq instr_66_dup_subs_4 ((splitDupSub instr_66_sections_5 (instr_66_sections_6)).trans (appEq instr_66_dup_subs_5 instr_66_dup_subs_6))))))))))))
theorem instr_66_body_gaps : bodySectionGaps instr_66 = [] := by decide +kernel

-- ACT-XVI-1966: Cantonments Pure Food Act, 1966
def instr_67_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:adulterated food", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:banaspati", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:butter", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:charbi", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:Chemical Examiner", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:cream", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:dahi", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:food", .inForce⟩, ⟨"9/i", .inForce⟩, ⟨"9/ii", .inForce⟩, ⟨"9/iii", .inForce⟩, ⟨"9/iv", .inForce⟩, ⟨"9/expl", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:ghee", .inForce⟩, ⟨"11", .inForce⟩, ⟨"def:godown", .inForce⟩, ⟨"12", .inForce⟩, ⟨"def:Health Officer", .inForce⟩, ⟨"13", .inForce⟩, ⟨"def:Inspector", .inForce⟩, ⟨"14", .inForce⟩, ⟨"def:local authority", .inForce⟩, ⟨"15", .inForce⟩, ⟨"def:margarine", .inForce⟩, ⟨"16", .inForce⟩, ⟨"def:milk", .inForce⟩, ⟨"17", .inForce⟩, ⟨"def:misbranded food", .inForce⟩, ⟨"17/i", .inForce⟩, ⟨"17/ii", .inForce⟩, ⟨"17/iii", .inForce⟩, ⟨"17/iv", .inForce⟩, ⟨"18", .inForce⟩, ⟨"def:occupier", .inForce⟩, ⟨"19", .inForce⟩, ⟨"def:package", .inForce⟩, ⟨"20", .inForce⟩, ⟨"def:prepacked", .inForce⟩, ⟨"21", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"22", .inForce⟩, ⟨"def:Public Analyst", .inForce⟩, ⟨"23", .inForce⟩, ⟨"def:retail sale", .inForce⟩, ⟨"24", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"25", .inForce⟩, ⟨"26", .inForce⟩, ⟨"def:standardized milk", .inForce⟩, ⟨"27", .inForce⟩, ⟨"def:toned milk", .inForce⟩, ⟨"28", .inForce⟩, ⟨"def:transit", .inForce⟩, ⟨"29", .inForce⟩, ⟨"def:wholesale", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/i", .inForce⟩, ⟨"9/ii", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩]⟩]
def instr_67_defs : List String :=
  ["adulterated food", "banaspati", "butter", "charbi", "Chemical Examiner", "cream", "dahi", "Director", "food", "ghee", "godown", "Health Officer", "Inspector", "local authority", "margarine", "milk", "misbranded food", "occupier", "package", "prepacked", "prescribed", "Public Analyst", "retail sale", "rules", "standardized milk", "toned milk", "transit", "wholesale"]
def instr_67_internalRefs : List InternalRef :=
  [⟨"body:2", "15", "", 14, 4, "body"⟩, ⟨"body:2", "17", "", 16, 0, "body"⟩, ⟨"body:11", "12", "", 11, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:16", "18", "", 17, 9, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:16", "16", "2/i", 15, 3, "body"⟩, ⟨"body:16", "16", "2/ii", 15, 4, "body"⟩, ⟨"body:16", "16", "3", 15, 6, "body"⟩, ⟨"body:16", "16", "3", 15, 6, "body"⟩, ⟨"body:16", "16", "3", 15, 6, "body"⟩, ⟨"body:16", "16", "3", 15, 6, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:18", "18", "2", 17, 4, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:20", "20", "2/a", 19, 2, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:23", "3", "", 2, 0, "body"⟩, ⟨"body:23", "4", "", 3, 4, "body"⟩, ⟨"body:23", "5", "", 4, 6, "body"⟩, ⟨"body:23", "6", "", 5, 2, "body"⟩, ⟨"body:23", "7", "", 6, 2, "body"⟩, ⟨"body:23", "8", "", 7, 0, "body"⟩, ⟨"body:23", "9", "", 8, 0, "body"⟩, ⟨"body:23", "10", "", 9, 1, "body"⟩, ⟨"body:23", "11", "", 10, 11, "body"⟩, ⟨"body:23", "13", "", 12, 8, "body"⟩, ⟨"body:23", "12", "", 11, 0, "body"⟩, ⟨"body:23", "18", "", 17, 9, "body"⟩, ⟨"body:23", "21", "", 20, 3, "body"⟩, ⟨"body:23", "28", "", 27, 3, "body"⟩, ⟨"body:23", "23", "1", 22, 0, "body"⟩, ⟨"body:23", "23", "2", 22, 4, "body"⟩, ⟨"body:23", "23", "1/b", 22, 2, "body"⟩, ⟨"body:23", "23", "1/c", 22, 3, "body"⟩, ⟨"body:24", "23", "1", 22, 0, "body"⟩, ⟨"body:24", "23", "2", 22, 4, "body"⟩, ⟨"body:26", "18", "4", 17, 7, "body"⟩, ⟨"body:29", "29", "2/a", 28, 4, "body"⟩, ⟨"body:35", "11", "", 10, 11, "body"⟩, ⟨"body:35", "12", "", 11, 0, "body"⟩, ⟨"body:35", "11", "", 10, 11, "body"⟩, ⟨"body:35", "13", "", 12, 8, "body"⟩]
def instr_67_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-II-1924", 30), ("body:24", "ACT-V-1898", 164), ("body:34", "ACT-XLV-1860", 399)]
def instr_67_defRefs : List (String × String × Nat) :=
  []
def instr_67 : Instr :=
  { code := "ACT-XVI-1966",
    title := "Cantonments Pure Food Act, 1966",
    year := 1966,
    sections := instr_67_sections,
    defs := instr_67_defs,
    internalRefs := instr_67_internalRefs,
    externalRefs := instr_67_externalRefs,
    defRefs := instr_67_defRefs }
theorem instr_67_missing_sec : internalMissingSectionFaults instr_67 = [] := by decide +kernel
theorem instr_67_omitted_sec : internalOmittedSectionFaults instr_67 = [] := by decide +kernel
theorem instr_67_missing_sub : internalMissingSubFaults instr_67 = [] := by decide +kernel
theorem instr_67_omitted_sub : internalOmittedSubFaults instr_67 = [] := by decide +kernel
theorem instr_67_external : externalFaults statuteIndex statuteIndexTree instr_67 = [] := by decide +kernel
theorem instr_67_defrefs : defRefFaults instr_67 = [] := by decide +kernel
theorem instr_67_dup_secs : duplicateSectionKeys instr_67 = [] := by decide +kernel
theorem instr_67_dup_subs : duplicateSubPaths instr_67 = [] := by decide +kernel
theorem instr_67_body_gaps : bodySectionGaps instr_67 = [] := by decide +kernel

-- ACT-XI-1963: Cantonments Rent Restriction Act, 1963
def instr_68_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Additional Controller", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Cantonment Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:commercial building", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Controller", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"f/i", .inForce⟩, ⟨"f/ii", .inForce⟩, ⟨"f/iii", .inForce⟩, ⟨"f/iv", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Landlord", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:residential building", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:tenant", .inForce⟩, ⟨"j/i", .inForce⟩, ⟨"j/ii", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6A", .inForce, []⟩,
   ⟨"body", "6B", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/ii/a", .inForce⟩, ⟨"2/ii/b", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/a/i", .inForce⟩, ⟨"4/a/ii", .inForce⟩, ⟨"4/a/iii", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"4/b/iii", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "17A", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩]
def instr_68_defs : List String :=
  ["Additional Controller", "Cantonment Board", "commercial building", "Controller", "Landlord", "prescribed", "residential building", "tenant"]
def instr_68_internalRefs : List InternalRef :=
  [⟨"body:2", "6", "2", 5, 1, "body"⟩, ⟨"body:2", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "7", "3", 8, 6, "body"⟩, ⟨"body:8", "7", "", 8, 11, "body"⟩, ⟨"body:8", "8", "1", 9, 0, "body"⟩, ⟨"body:9", "8", "", 9, 4, "body"⟩, ⟨"body:9", "7", "", 8, 11, "body"⟩, ⟨"body:16", "16", "1", 17, 0, "body"⟩, ⟨"body:17", "17", "2/i", 18, 3, "body"⟩, ⟨"body:17", "17", "4/a", 18, 15, "body"⟩, ⟨"body:17", "17", "4/b", 18, 19, "body"⟩, ⟨"body:17", "17", "4", 18, 14, "body"⟩, ⟨"body:17", "17", "5", 18, 24, "body"⟩, ⟨"body:17", "17", "2/vi", 18, 10, "body"⟩, ⟨"body:17A", "17A", "1", 19, 0, "body"⟩, ⟨"body:17A", "17A", "1", 19, 0, "body"⟩, ⟨"body:17A", "17A", "1", 19, 0, "body"⟩, ⟨"body:17A", "17A", "2", 19, 5, "body"⟩, ⟨"body:17A", "17A", "1/b", 19, 3, "body"⟩, ⟨"body:17A", "17A", "2", 19, 5, "body"⟩, ⟨"body:17A", "17A", "1", 19, 0, "body"⟩, ⟨"body:17A", "17A", "5", 19, 9, "body"⟩, ⟨"body:17A", "17A", "1", 19, 0, "body"⟩, ⟨"body:17A", "17A", "2", 19, 5, "body"⟩, ⟨"body:17A", "17A", "6", 19, 10, "body"⟩, ⟨"body:18", "18", "1", 20, 0, "body"⟩, ⟨"body:22", "17", "2/i", 18, 3, "body"⟩, ⟨"body:22", "17", "2/iv", 18, 8, "body"⟩, ⟨"body:22", "17A", "", 19, 13, "body"⟩, ⟨"body:22", "21", "2/a", 23, 3, "body"⟩, ⟨"body:23", "17", "4", 18, 14, "body"⟩, ⟨"body:23", "17A", "", 19, 13, "body"⟩, ⟨"body:23", "23", "2", 25, 0, "body"⟩, ⟨"body:24", "17A", "6", 19, 10, "body"⟩, ⟨"body:25", "13", "", 14, 4, "body"⟩, ⟨"body:25", "17", "", 18, 32, "body"⟩, ⟨"body:25", "17A", "", 19, 13, "body"⟩, ⟨"body:25", "24", "", 26, 5, "body"⟩, ⟨"body:27", "7", "", 8, 11, "body"⟩, ⟨"body:27", "8", "", 9, 4, "body"⟩, ⟨"body:27", "13", "", 14, 4, "body"⟩, ⟨"body:27", "15", "", 16, 1, "body"⟩, ⟨"body:27", "17", "", 18, 32, "body"⟩, ⟨"body:27", "19", "", 21, 8, "body"⟩]
def instr_68_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-II-1924", 30), ("body:3", "Pakistan (Administration of Evacuee Property) Act, 1957", 962), ("body:7", "ACT-II-1924", 30), ("body:12", "ACT-II-1924", 30), ("body:25", "ACT-V-1908", 165), ("body:27", "ACT-V-1908", 165), ("body:27", "ACT-XLV-1860", 399), ("body:27", "ACT-XLV-1860", 399), ("body:27", "ACT-V-1898", 164), ("body:27", "ACT-V-1898", 164), ("body:30", "ACT-XLV-1860", 399)]
def instr_68_defRefs : List (String × String × Nat) :=
  []
def instr_68 : Instr :=
  { code := "ACT-XI-1963",
    title := "Cantonments Rent Restriction Act, 1963",
    year := 1963,
    sections := instr_68_sections,
    defs := instr_68_defs,
    internalRefs := instr_68_internalRefs,
    externalRefs := instr_68_externalRefs,
    defRefs := instr_68_defRefs }
theorem instr_68_missing_sec : internalMissingSectionFaults instr_68 = [] := by decide +kernel
theorem instr_68_omitted_sec : internalOmittedSectionFaults instr_68 = [] := by decide +kernel
theorem instr_68_missing_sub : internalMissingSubFaults instr_68 = [("body:23", "23", "2")] := by decide +kernel
theorem instr_68_omitted_sub : internalOmittedSubFaults instr_68 = [] := by decide +kernel
theorem instr_68_external : externalFaults statuteIndex statuteIndexTree instr_68 = [("body:3", "Pakistan (Administration of Evacuee Property) Act, 1957")] := by decide +kernel
theorem instr_68_defrefs : defRefFaults instr_68 = [] := by decide +kernel
theorem instr_68_dup_secs : duplicateSectionKeys instr_68 = [] := by decide +kernel
theorem instr_68_dup_subs : duplicateSubPaths instr_68 = [] := by decide +kernel
theorem instr_68_body_gaps : bodySectionGaps instr_68 = [] := by decide +kernel

-- ACT-XXVII-1975: Capital Development Authority (Abatement of Arbitration Proceedings) Act, 1975
def instr_69_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:contractor", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩]
def instr_69_defs : List String :=
  ["Authority", "contractor"]
def instr_69_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1/a", 2, 1, "body"⟩, ⟨"body:3", "3", "1/a", 2, 1, "body"⟩, ⟨"body:3", "3", "1/a", 2, 1, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "2", 2, 6, "body"⟩, ⟨"body:4", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "a", 3, 0, "body"⟩, ⟨"body:4", "4", "b", 3, 1, "body"⟩, ⟨"body:4", "4", "c", 3, 2, "body"⟩]
def instr_69_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XXIII-1960", 874), ("body:2", "ACT-X-1940", 265)]
def instr_69_defRefs : List (String × String × Nat) :=
  []
def instr_69 : Instr :=
  { code := "ACT-XXVII-1975",
    title := "Capital Development Authority (Abatement of Arbitration Proceedings) Act, 1975",
    year := 1975,
    sections := instr_69_sections,
    defs := instr_69_defs,
    internalRefs := instr_69_internalRefs,
    externalRefs := instr_69_externalRefs,
    defRefs := instr_69_defRefs }
theorem instr_69_missing_sec : internalMissingSectionFaults instr_69 = [] := by decide +kernel
theorem instr_69_omitted_sec : internalOmittedSectionFaults instr_69 = [] := by decide +kernel
theorem instr_69_missing_sub : internalMissingSubFaults instr_69 = [] := by decide +kernel
theorem instr_69_omitted_sub : internalOmittedSubFaults instr_69 = [] := by decide +kernel
theorem instr_69_external : externalFaults statuteIndex statuteIndexTree instr_69 = [] := by decide +kernel
theorem instr_69_defrefs : defRefFaults instr_69 = [] := by decide +kernel
theorem instr_69_dup_secs : duplicateSectionKeys instr_69 = [] := by decide +kernel
theorem instr_69_dup_subs : duplicateSubPaths instr_69 = [] := by decide +kernel
theorem instr_69_body_gaps : bodySectionGaps instr_69 = [] := by decide +kernel

-- ORD-XXIII-1960: Capital Development Authority Ordinance (CDA), 1960
def instr_70_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:agency", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:building", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Capital Site", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Commissioner", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Deputy Commissioner", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:land", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:local body", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:market value", .inForce⟩, ⟨"k/i", .inForce⟩, ⟨"k/ii", .inForce⟩, ⟨"k/iii", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:scheme", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Specified Areas", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Vice-Chairman", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .omitted⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩]⟩,
   ⟨"body", "15A", .omitted, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "29A", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "32A", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "33A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩]⟩,
   ⟨"body", "33B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "36A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36B", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "46A", .inForce, []⟩,
   ⟨"body", "46B", .inForce, []⟩,
   ⟨"body", "46C", .inForce, []⟩,
   ⟨"body", "46D", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩]
def instr_70_sections_1 : List Section :=
  [⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "49A", .inForce, []⟩,
   ⟨"body", "49B", .inForce, []⟩,
   ⟨"body", "49C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "49D", .inForce, []⟩,
   ⟨"body", "49E", .inForce, []⟩,
   ⟨"body", "49F", .inForce, []⟩,
   ⟨"body", "49G", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩]
def instr_70_sections : List Section :=
  instr_70_sections_0 ++ (instr_70_sections_1)
def instr_70_defs : List String :=
  ["agency", "Authority", "Board", "building", "Capital Site", "Chairman", "Commissioner", "Deputy Commissioner", "land", "local body", "market value", "Member", "regulations", "rules", "scheme", "Specified Areas", "Vice-Chairman"]
def instr_70_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 2, "body"⟩, ⟨"body:2", "6", "", 5, 7, "body"⟩, ⟨"body:2", "3", "", 2, 2, "body"⟩, ⟨"body:12", "12", "2", 11, 1, "body"⟩, ⟨"body:13", "12", "2", 11, 1, "body"⟩, ⟨"body:14", "12", "", 11, 14, "body"⟩, ⟨"body:14", "13", "", 12, 0, "body"⟩, ⟨"body:15", "13", "", 12, 0, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:24", "23", "", 23, 8, "body"⟩, ⟨"body:25", "25", "1", 25, 0, "body"⟩, ⟨"body:26", "25", "", 25, 2, "body"⟩, ⟨"body:27", "23", "", 23, 8, "body"⟩, ⟨"body:28", "27", "", 27, 3, "body"⟩, ⟨"body:29", "30", "", 31, 7, "body"⟩, ⟨"body:29", "31", "", 32, 0, "body"⟩, ⟨"body:30", "25", "", 25, 2, "body"⟩, ⟨"body:32", "28", "", 28, 5, "body"⟩, ⟨"body:32A", "29", "", 29, 0, "body"⟩, ⟨"body:32A", "30", "3", 31, 2, "body"⟩, ⟨"body:32A", "30", "4", 31, 3, "body"⟩, ⟨"body:33", "27", "1", 27, 0, "body"⟩, ⟨"body:33A", "33A", "1", 36, 0, "body"⟩, ⟨"body:33A", "33A", "3", 36, 2, "body"⟩, ⟨"body:33A", "33A", "2", 36, 1, "body"⟩, ⟨"body:33B", "33B", "1", 37, 0, "body"⟩, ⟨"body:33B", "33B", "2", 37, 1, "body"⟩, ⟨"body:36", "36", "3", 40, 2, "body"⟩, ⟨"body:36A", "36", "", 40, 6, "body"⟩, ⟨"body:37", "37", "1", 43, 0, "body"⟩, ⟨"body:44", "44", "1", 50, 0, "body"⟩, ⟨"body:46B", "46", "", 52, 0, "body"⟩, ⟨"body:49C", "49C", "1", 62, 0, "body"⟩, ⟨"body:50", "38", "", 44, 0, "body"⟩, ⟨"body:52", "52", "2/a/i", 69, 3, "body"⟩, ⟨"body:52", "52", "2/b", 69, 5, "body"⟩, ⟨"body:52", "52", "2/a", 69, 2, "body"⟩, ⟨"body:52", "52", "2/b", 69, 5, "body"⟩, ⟨"body:52", "52", "2/b", 69, 5, "body"⟩, ⟨"body:52", "52", "2/c", 69, 6, "body"⟩, ⟨"body:52", "52", "2/b", 69, 5, "body"⟩, ⟨"body:52", "52", "2/c", 69, 6, "body"⟩, ⟨"body:52", "52", "2/d", 69, 7, "body"⟩]
def instr_70_externalRefs : List (String × String × Nat) :=
  [("body:2", "Basic Democracies Order, 1959", 962), ("body:2", "ACT-I-1894", 5), ("body:36", "Capital Development Authority (Amendment) Act, 1966", 962), ("body:36A", "ACT-V-1908", 165), ("body:36A", "ACT-V-1898", 164), ("body:36A", "ACT-V-1898", 164), ("body:36A", "ACT-XLV-1860", 399), ("body:36A", "ACT-XLV-1860", 399), ("body:39", "ACT-XLV-1860", 399), ("body:44", "Companies Act, 1913", 962), ("body:46D", "ACT-V-1898", 164)]
def instr_70_defRefs : List (String × String × Nat) :=
  []
def instr_70 : Instr :=
  { code := "ORD-XXIII-1960",
    title := "Capital Development Authority Ordinance (CDA), 1960",
    year := 1960,
    sections := instr_70_sections,
    defs := instr_70_defs,
    internalRefs := instr_70_internalRefs,
    externalRefs := instr_70_externalRefs,
    defRefs := instr_70_defRefs }
theorem instr_70_missing_sec : internalMissingSectionFaults instr_70 = [] := by decide +kernel
theorem instr_70_omitted_sec : internalOmittedSectionFaults instr_70 = [] := by decide +kernel
theorem instr_70_missing_sub : internalMissingSubFaults instr_70 = [] := by decide +kernel
theorem instr_70_omitted_sub : internalOmittedSubFaults instr_70 = [] := by decide +kernel
theorem instr_70_external : externalFaults statuteIndex statuteIndexTree instr_70 = [("body:2", "Basic Democracies Order, 1959"), ("body:36", "Capital Development Authority (Amendment) Act, 1966"), ("body:44", "Companies Act, 1913")] := by decide +kernel
theorem instr_70_defrefs : defRefFaults instr_70 = [] := by decide +kernel
theorem instr_70_dup_secs : duplicateSectionKeys instr_70 = [] := by decide +kernel
def instr_70_dup_subs_expected_0 : List (String × String) := [("body:28", "1/ii")]
theorem instr_70_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_70_sections_0, [], [], [], []⟩ = instr_70_dup_subs_expected_0 := by decide +kernel
def instr_70_dup_subs_expected_1 : List (String × String) := []
theorem instr_70_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_70_sections_1, [], [], [], []⟩ = instr_70_dup_subs_expected_1 := by decide +kernel
theorem instr_70_dup_subs : duplicateSubPaths instr_70 = instr_70_dup_subs_expected_0 ++ (instr_70_dup_subs_expected_1) := ((splitDupSub instr_70_sections_0 (instr_70_sections_1)).trans (appEq instr_70_dup_subs_0 instr_70_dup_subs_1))
theorem instr_70_body_gaps : bodySectionGaps instr_70 = [] := by decide +kernel

-- ORD-VI-1963: Capital of the Republic (Determination of Area) Ordinance, 1963
def instr_71_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, []⟩]
def instr_71_defs : List String :=
  []
def instr_71_internalRefs : List InternalRef :=
  []
def instr_71_externalRefs : List (String × String × Nat) :=
  []
def instr_71_defRefs : List (String × String × Nat) :=
  []
def instr_71 : Instr :=
  { code := "ORD-VI-1963",
    title := "Capital of the Republic (Determination of Area) Ordinance, 1963",
    year := 1963,
    sections := instr_71_sections,
    defs := instr_71_defs,
    internalRefs := instr_71_internalRefs,
    externalRefs := instr_71_externalRefs,
    defRefs := instr_71_defRefs }
theorem instr_71_missing_sec : internalMissingSectionFaults instr_71 = [] := by decide +kernel
theorem instr_71_omitted_sec : internalOmittedSectionFaults instr_71 = [] := by decide +kernel
theorem instr_71_missing_sub : internalMissingSubFaults instr_71 = [] := by decide +kernel
theorem instr_71_omitted_sub : internalOmittedSubFaults instr_71 = [] := by decide +kernel
theorem instr_71_external : externalFaults statuteIndex statuteIndexTree instr_71 = [] := by decide +kernel
theorem instr_71_defrefs : defRefFaults instr_71 = [] := by decide +kernel
theorem instr_71_dup_secs : duplicateSectionKeys instr_71 = [] := by decide +kernel
theorem instr_71_dup_subs : duplicateSubPaths instr_71 = [] := by decide +kernel
theorem instr_71_body_gaps : bodySectionGaps instr_71 = [] := by decide +kernel

-- ACT-XVI-2015: Capital University of Science and Technology Act, 2015
def instr_72_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Academic Council", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:College", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Constituent College", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Executive Committee", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Officer", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Patron", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:Professor Emeritus", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Principal", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Representation Committees", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:Search Committee", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Rules", .inForce⟩, ⟨"y", .inForce⟩, ⟨"def:Teacher", .inForce⟩, ⟨"z", .inForce⟩, ⟨"def:Trust", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"def:University", .inForce⟩, ⟨"ab", .inForce⟩, ⟨"def:University Teacher", .inForce⟩, ⟨"ac", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩, ⟨"u", .inForce⟩, ⟨"v", .inForce⟩, ⟨"w", .inForce⟩, ⟨"x", .inForce⟩, ⟨"y", .inForce⟩, ⟨"z", .inForce⟩, ⟨"za", .inForce⟩, ⟨"zb", .inForce⟩, ⟨"zc", .inForce⟩, ⟨"zd", .inForce⟩]⟩,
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
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/b/vii", .inForce⟩, ⟨"1/b/viii", .inForce⟩, ⟨"1/b/ix", .inForce⟩]⟩]
def instr_72_sections_1 : List Section :=
  [⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/n/i", .inForce⟩, ⟨"2/n/ii", .inForce⟩, ⟨"2/n/iii", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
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
def instr_72_sections : List Section :=
  instr_72_sections_0 ++ (instr_72_sections_1)
def instr_72_defs : List String :=
  ["Academic Council", "Authority", "Board", "Chancellor", "College", "Commission", "Constituent College", "Dean", "Department", "Director", "Executive Committee", "Faculty", "Government", "Institute", "Officer", "Patron", "Prescribed", "Professor Emeritus", "Principal", "Registrar", "Review Panel", "Representation Committees", "Search Committee", "Rules", "Teacher", "Trust", "University", "University Teacher", "Vice-Chancellor"]
def instr_72_internalRefs : List InternalRef :=
  [⟨"body:2", "18", "", 17, 15, "body"⟩, ⟨"body:2", "10", "", 9, 12, "body"⟩, ⟨"body:2", "25", "", 24, 14, "body"⟩, ⟨"body:2", "13", "", 12, 10, "body"⟩, ⟨"body:10", "19", "", 18, 22, "body"⟩, ⟨"body:19", "25", "", 24, 14, "body"⟩, ⟨"body:19", "19", "1/e", 18, 6, "body"⟩, ⟨"body:19", "19", "1/f", 18, 7, "body"⟩, ⟨"body:19", "19", "1/g", 18, 8, "body"⟩, ⟨"body:19", "19", "1/h", 18, 9, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:19", "19", "1/e", 18, 6, "body"⟩, ⟨"body:19", "19", "1/f", 18, 7, "body"⟩, ⟨"body:19", "19", "1/g", 18, 8, "body"⟩, ⟨"body:19", "19", "1/e", 18, 6, "body"⟩, ⟨"body:19", "19", "1/f", 18, 7, "body"⟩, ⟨"body:20", "27", "", 26, 18, "body"⟩, ⟨"body:20", "28", "", 27, 13, "body"⟩, ⟨"body:21", "25", "", 24, 14, "body"⟩, ⟨"body:21", "21", "1/c", 20, 3, "body"⟩, ⟨"body:23", "25", "", 24, 14, "body"⟩, ⟨"body:25", "19", "", 18, 22, "body"⟩, ⟨"body:25", "22", "", 21, 23, "body"⟩, ⟨"body:25", "24", "", 23, 14, "body"⟩, ⟨"body:27", "27", "1/a", 26, 1, "body"⟩, ⟨"body:27", "27", "1/l", 26, 12, "body"⟩, ⟨"body:28", "6", "1", 5, 0, "body"⟩, ⟨"body:28", "28", "1/g", 27, 7, "body"⟩, ⟨"body:28", "28", "1/i", 27, 9, "body"⟩, ⟨"body:33", "33", "a", 32, 0, "body"⟩, ⟨"body:41", "19", "4", 18, 13, "body"⟩]
def instr_72_externalRefs : List (String × String × Nat) :=
  [("body:3", "ORD-LIII-2002", 717), ("body:22", "ACT-II-1882", 23), ("body:36", "ACT-XIX-1925", 359)]
def instr_72_defRefs : List (String × String × Nat) :=
  []
def instr_72 : Instr :=
  { code := "ACT-XVI-2015",
    title := "Capital University of Science and Technology Act, 2015",
    year := 2015,
    sections := instr_72_sections,
    defs := instr_72_defs,
    internalRefs := instr_72_internalRefs,
    externalRefs := instr_72_externalRefs,
    defRefs := instr_72_defRefs }
theorem instr_72_missing_sec : internalMissingSectionFaults instr_72 = [] := by decide +kernel
theorem instr_72_omitted_sec : internalOmittedSectionFaults instr_72 = [] := by decide +kernel
theorem instr_72_missing_sub : internalMissingSubFaults instr_72 = [] := by decide +kernel
theorem instr_72_omitted_sub : internalOmittedSubFaults instr_72 = [] := by decide +kernel
theorem instr_72_external : externalFaults statuteIndex statuteIndexTree instr_72 = [] := by decide +kernel
theorem instr_72_defrefs : defRefFaults instr_72 = [] := by decide +kernel
theorem instr_72_dup_secs : duplicateSectionKeys instr_72 = [] := by decide +kernel
def instr_72_dup_subs_expected_0 : List (String × String) := []
theorem instr_72_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_72_sections_0, [], [], [], []⟩ = instr_72_dup_subs_expected_0 := by decide +kernel
def instr_72_dup_subs_expected_1 : List (String × String) := []
theorem instr_72_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_72_sections_1, [], [], [], []⟩ = instr_72_dup_subs_expected_1 := by decide +kernel
theorem instr_72_dup_subs : duplicateSubPaths instr_72 = instr_72_dup_subs_expected_0 ++ (instr_72_dup_subs_expected_1) := ((splitDupSub instr_72_sections_0 (instr_72_sections_1)).trans (appEq instr_72_dup_subs_0 instr_72_dup_subs_1))
theorem instr_72_body_gaps : bodySectionGaps instr_72 = [] := by decide +kernel

-- ACT-IV-2012: Carriage by Air Act, 2012
def instr_73_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:applicable provisions", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Carriage by Air Conventions", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Schedule", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5A", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "5B", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "part1", .inForce, [⟨"3", .inForce⟩, ⟨"3/1", .inForce⟩, ⟨"3/1/a", .inForce⟩, ⟨"3/1/b", .inForce⟩, ⟨"3/1/c", .inForce⟩, ⟨"3/1/d", .inForce⟩, ⟨"3/1/e", .inForce⟩, ⟨"3/2", .inForce⟩]⟩,
   ⟨"sch1", "part1/3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partII", .inForce, [⟨"4", .inForce⟩, ⟨"4/1", .inForce⟩, ⟨"4/2", .inForce⟩, ⟨"4/3", .inForce⟩, ⟨"4/3/a", .inForce⟩, ⟨"4/3/b", .inForce⟩, ⟨"4/3/c", .inForce⟩, ⟨"4/3/d", .inForce⟩, ⟨"4/3/e", .inForce⟩, ⟨"4/3/f", .inForce⟩, ⟨"4/3/g", .inForce⟩, ⟨"4/3/h", .inForce⟩, ⟨"4/4", .inForce⟩]⟩,
   ⟨"sch1", "partII/4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "partIII", .inForce, [⟨"5", .inForce⟩, ⟨"5/1", .inForce⟩, ⟨"5/2", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/1", .inForce⟩, ⟨"6/2", .inForce⟩, ⟨"6/3", .inForce⟩, ⟨"6/4", .inForce⟩, ⟨"6/5", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"8/d", .inForce⟩, ⟨"8/e", .inForce⟩, ⟨"8/f", .inForce⟩, ⟨"8/g", .inForce⟩, ⟨"8/h", .inForce⟩, ⟨"8/i", .inForce⟩, ⟨"8/j", .inForce⟩, ⟨"8/k", .inForce⟩, ⟨"8/l", .inForce⟩, ⟨"8/m", .inForce⟩, ⟨"8/n", .inForce⟩, ⟨"8/o", .inForce⟩, ⟨"8/p", .inForce⟩, ⟨"8/q", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/q", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/1", .inForce⟩, ⟨"10/2", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/1", .inForce⟩, ⟨"11/2", .inForce⟩, ⟨"12", .inForce⟩, ⟨"12/1", .inForce⟩, ⟨"12/2", .inForce⟩, ⟨"12/3", .inForce⟩, ⟨"12/4", .inForce⟩, ⟨"13", .inForce⟩, ⟨"13/1", .inForce⟩, ⟨"13/2", .inForce⟩, ⟨"13/3", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"15/1", .inForce⟩, ⟨"15/2", .inForce⟩, ⟨"15/2/prov", .inForce⟩, ⟨"16", .inForce⟩, ⟨"16/1", .inForce⟩, ⟨"16/2", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"18/1", .inForce⟩, ⟨"18/2", .inForce⟩, ⟨"18/3", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩, ⟨"20/1", .inForce⟩, ⟨"20/2", .inForce⟩, ⟨"21", .inForce⟩, ⟨"22", .inForce⟩, ⟨"22/1", .inForce⟩, ⟨"22/2", .inForce⟩, ⟨"22/3", .inForce⟩, ⟨"22/4", .inForce⟩, ⟨"23", .inForce⟩, ⟨"24", .inForce⟩, ⟨"24/1", .inForce⟩, ⟨"24/2", .inForce⟩, ⟨"25", .inForce⟩, ⟨"25/1", .inForce⟩, ⟨"25/2", .inForce⟩, ⟨"26", .inForce⟩, ⟨"26/1", .inForce⟩, ⟨"26/2", .inForce⟩, ⟨"26/3", .inForce⟩, ⟨"26/4", .inForce⟩, ⟨"27", .inForce⟩, ⟨"28", .inForce⟩, ⟨"29", .inForce⟩, ⟨"30", .inForce⟩, ⟨"30/1", .inForce⟩, ⟨"30/2", .inForce⟩, ⟨"30/3", .inForce⟩, ⟨"31", .inForce⟩, ⟨"31/1", .inForce⟩, ⟨"31/2", .inForce⟩, ⟨"32", .inForce⟩, ⟨"33", .inForce⟩, ⟨"34", .inForce⟩, ⟨"35", .inForce⟩, ⟨"36", .inForce⟩]⟩,
   ⟨"sch1", "partIII/5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partIII/6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "partIII/7", .inForce, []⟩,
   ⟨"sch1", "partIII/8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩]⟩,
   ⟨"sch1", "partIII/9", .inForce, [⟨"q", .inForce⟩]⟩,
   ⟨"sch1", "partIII/10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_73_sections_1 : List Section :=
  [⟨"sch1", "partIII/11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partIII/12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "partIII/13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "partIII/14", .inForce, []⟩,
   ⟨"sch1", "partIII/15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"sch1", "partIII/16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partIII/17", .inForce, []⟩,
   ⟨"sch1", "partIII/18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "partIII/19", .inForce, []⟩,
   ⟨"sch1", "partIII/20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partIII/21", .inForce, []⟩,
   ⟨"sch1", "partIII/22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "partIII/23", .inForce, []⟩,
   ⟨"sch1", "partIII/24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partIII/25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partIII/26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "partIII/27", .inForce, []⟩,
   ⟨"sch1", "partIII/28", .inForce, []⟩,
   ⟨"sch1", "partIII/29", .inForce, []⟩,
   ⟨"sch1", "partIII/30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "partIII/31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partIII/32", .inForce, []⟩,
   ⟨"sch1", "partIII/33", .inForce, []⟩,
   ⟨"sch1", "partIII/34", .inForce, []⟩,
   ⟨"sch1", "partIII/35", .inForce, []⟩,
   ⟨"sch1", "partIII/36", .inForce, []⟩,
   ⟨"sch2", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch2", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch2", "partI", .inForce, [⟨"3", .inForce⟩, ⟨"3/1", .inForce⟩, ⟨"3/1/a", .inForce⟩, ⟨"3/1/b", .inForce⟩, ⟨"3/1/c", .inForce⟩, ⟨"3/2", .inForce⟩]⟩,
   ⟨"sch2", "partI/3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch2", "partII", .inForce, [⟨"4", .inForce⟩, ⟨"4/1", .inForce⟩, ⟨"4/1/a", .inForce⟩, ⟨"4/1/b", .inForce⟩, ⟨"4/1/c", .inForce⟩, ⟨"4/2", .inForce⟩]⟩,
   ⟨"sch2", "partII/4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch2", "partIII", .inForce, [⟨"5", .inForce⟩, ⟨"5/1", .inForce⟩, ⟨"5/2", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/1", .inForce⟩, ⟨"6/2", .inForce⟩, ⟨"6/3", .inForce⟩, ⟨"6/4", .inForce⟩, ⟨"6/5", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"9", .inForce⟩, ⟨"2", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/1", .inForce⟩, ⟨"10/2", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/1", .inForce⟩, ⟨"11/2", .inForce⟩, ⟨"12", .inForce⟩, ⟨"12/1", .inForce⟩, ⟨"12/2", .inForce⟩, ⟨"12/3", .inForce⟩, ⟨"12/4", .inForce⟩, ⟨"13", .inForce⟩, ⟨"13/1", .inForce⟩, ⟨"13/2", .inForce⟩, ⟨"13/3", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"15/1", .inForce⟩, ⟨"15/2", .inForce⟩, ⟨"15/3", .inForce⟩, ⟨"15/3/prov", .inForce⟩, ⟨"16", .inForce⟩, ⟨"16/1", .inForce⟩, ⟨"16/2", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"18/1", .inForce⟩, ⟨"18/2", .inForce⟩, ⟨"18/3", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩, ⟨"21", .inForce⟩, ⟨"22", .inForce⟩, ⟨"22/1", .inForce⟩, ⟨"22/2", .inForce⟩, ⟨"22/2/a", .inForce⟩, ⟨"22/2/b", .inForce⟩, ⟨"22/3", .inForce⟩, ⟨"22/4", .inForce⟩, ⟨"22/5", .inForce⟩, ⟨"23", .inForce⟩, ⟨"23/1", .inForce⟩, ⟨"23/2", .inForce⟩, ⟨"24", .inForce⟩, ⟨"24/1", .inForce⟩, ⟨"24/2", .inForce⟩, ⟨"25", .inForce⟩, ⟨"25/prov", .inForce⟩, ⟨"25A", .inForce⟩, ⟨"25A/1", .inForce⟩, ⟨"25A/2", .inForce⟩, ⟨"25A/3", .inForce⟩, ⟨"26", .inForce⟩, ⟨"26/1", .inForce⟩, ⟨"26/2", .inForce⟩, ⟨"26/3", .inForce⟩, ⟨"26/4", .inForce⟩, ⟨"27", .inForce⟩, ⟨"28", .inForce⟩, ⟨"29", .inForce⟩, ⟨"30", .inForce⟩, ⟨"30/1", .inForce⟩, ⟨"30/2", .inForce⟩, ⟨"30/3", .inForce⟩, ⟨"31", .inForce⟩, ⟨"31/1", .inForce⟩, ⟨"31/2", .inForce⟩, ⟨"32", .inForce⟩, ⟨"33", .inForce⟩, ⟨"34", .inForce⟩, ⟨"35", .inForce⟩, ⟨"36", .inForce⟩, ⟨"37", .inForce⟩]⟩,
   ⟨"sch2", "partIII/5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch2", "partIII/6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch2", "partIII/7", .inForce, []⟩,
   ⟨"sch2", "partIII/8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch2", "partIII/9", .inForce, []⟩,
   ⟨"sch2", "partIII/2", .inForce, []⟩,
   ⟨"sch2", "partIII/10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch2", "partIII/11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch2", "partIII/12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch2", "partIII/13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch2", "partIII/14", .inForce, []⟩,
   ⟨"sch2", "partIII/15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"sch2", "partIII/16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch2", "partIII/17", .inForce, []⟩,
   ⟨"sch2", "partIII/18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch2", "partIII/19", .inForce, []⟩,
   ⟨"sch2", "partIII/20", .inForce, []⟩,
   ⟨"sch2", "partIII/21", .inForce, []⟩,
   ⟨"sch2", "partIII/22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch2", "partIII/23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch2", "partIII/24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch2", "partIII/25", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_73_sections_2 : List Section :=
  [⟨"sch2", "partIII/25A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch2", "partIII/26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch2", "partIII/27", .inForce, []⟩,
   ⟨"sch2", "partIII/28", .inForce, []⟩,
   ⟨"sch2", "partIII/29", .inForce, []⟩,
   ⟨"sch2", "partIII/30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch2", "partIII/31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch2", "partIII/32", .inForce, []⟩,
   ⟨"sch2", "partIII/33", .inForce, []⟩,
   ⟨"sch2", "partIII/34", .inForce, []⟩,
   ⟨"sch2", "partIII/35", .inForce, []⟩,
   ⟨"sch2", "partIII/36", .inForce, []⟩,
   ⟨"sch2", "partIII/37", .inForce, []⟩,
   ⟨"sch3", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch3", "2", .inForce, []⟩,
   ⟨"sch3", "3", .inForce, []⟩,
   ⟨"sch3", "4", .inForce, []⟩,
   ⟨"sch3", "5", .inForce, []⟩,
   ⟨"sch3", "6", .inForce, []⟩,
   ⟨"sch3", "7", .inForce, []⟩,
   ⟨"sch3", "8", .inForce, []⟩,
   ⟨"sch3", "9", .inForce, []⟩,
   ⟨"sch3", "10", .inForce, []⟩,
   ⟨"sch3", "11", .inForce, []⟩,
   ⟨"sch3", "12", .inForce, []⟩,
   ⟨"sch3", "13", .inForce, []⟩,
   ⟨"sch4", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch4", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch4", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch4", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch4", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch4", "6", .inForce, []⟩,
   ⟨"sch4", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch4", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch4", "9", .inForce, []⟩,
   ⟨"sch4", "10", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch4", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch4", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch4", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch4", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch4", "14", .inForce, []⟩,
   ⟨"sch4", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"sch4", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch4", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch4", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch4", "19", .inForce, []⟩,
   ⟨"sch4", "20", .inForce, []⟩,
   ⟨"sch4", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"sch4", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch4", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch4", "24", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch4", "23", .inForce, [⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch4", "25", .inForce, []⟩,
   ⟨"sch4", "26", .inForce, []⟩,
   ⟨"sch4", "27", .inForce, []⟩,
   ⟨"sch4", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch4", "29", .inForce, []⟩,
   ⟨"sch4", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch4", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch4", "32", .inForce, []⟩,
   ⟨"sch4", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"sch4", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch4", "35", .inForce, []⟩,
   ⟨"sch4", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch4", "37", .inForce, []⟩,
   ⟨"sch4", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch4", "39", .inForce, []⟩,
   ⟨"sch4", "40", .inForce, []⟩,
   ⟨"sch4", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch4", "42", .inForce, []⟩,
   ⟨"sch4", "43", .inForce, []⟩,
   ⟨"sch4", "44", .inForce, []⟩,
   ⟨"sch4", "45", .inForce, []⟩,
   ⟨"sch4", "46", .inForce, []⟩,
   ⟨"sch4", "47", .inForce, []⟩,
   ⟨"sch4", "48", .inForce, []⟩,
   ⟨"sch4", "49", .inForce, []⟩,
   ⟨"sch4", "50", .inForce, []⟩,
   ⟨"sch4", "51", .inForce, []⟩,
   ⟨"sch4", "52", .inForce, []⟩,
   ⟨"sch4", "53", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"8/d", .inForce⟩, ⟨"8/e", .inForce⟩]⟩,
   ⟨"sch4", "54", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch4", "55", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch4", "56", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"sch4", "57", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch5", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch5", "2", .inForce, []⟩,
   ⟨"sch5", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch5", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch5", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch5", "6", .inForce, []⟩,
   ⟨"sch5", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_73_sections_3 : List Section :=
  [⟨"sch5", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch5", "9", .inForce, []⟩,
   ⟨"sch5", "10", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"sch5", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch5", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch5", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch5", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch5", "14", .inForce, []⟩,
   ⟨"sch5", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"sch5", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch5", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch5", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch5", "19", .inForce, []⟩,
   ⟨"sch5", "20", .inForce, []⟩,
   ⟨"sch5", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"sch5", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch5", "23", .inForce, []⟩,
   ⟨"sch5", "24", .inForce, []⟩,
   ⟨"sch5", "25", .inForce, []⟩,
   ⟨"sch5", "26", .inForce, []⟩,
   ⟨"sch5", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch5", "28", .inForce, []⟩,
   ⟨"sch5", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch5", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch5", "31", .inForce, []⟩,
   ⟨"sch5", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch5", "33", .inForce, []⟩,
   ⟨"sch5", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch5", "35", .inForce, []⟩,
   ⟨"sch5", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch5", "37", .inForce, []⟩,
   ⟨"sch5", "38", .inForce, []⟩,
   ⟨"sch5", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch5", "40", .inForce, []⟩,
   ⟨"sch5", "41", .inForce, []⟩,
   ⟨"sch5", "42", .inForce, []⟩,
   ⟨"sch5", "43", .inForce, []⟩,
   ⟨"sch5", "44", .inForce, []⟩,
   ⟨"sch5", "45", .inForce, []⟩,
   ⟨"sch5", "46", .inForce, []⟩,
   ⟨"sch5", "47", .inForce, []⟩,
   ⟨"sch5", "5", .inForce, []⟩,
   ⟨"sch5", "48", .inForce, []⟩,
   ⟨"sch5", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch6", "1", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch6", "2", .inForce, []⟩,
   ⟨"sch6", "3", .inForce, []⟩,
   ⟨"sch6", "4", .inForce, []⟩,
   ⟨"sch6", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch6", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch6", "7", .omitted, []⟩,
   ⟨"sch6", "8", .inForce, []⟩]
def instr_73_sections : List Section :=
  instr_73_sections_0 ++ (instr_73_sections_1 ++ (instr_73_sections_2 ++ (instr_73_sections_3)))
def instr_73_defs : List String :=
  ["applicable provisions", "Carriage by Air Conventions", "Court", "Schedule"]
def instr_73_internalRefs : List InternalRef :=
  [⟨"body:1", "1", "4", 0, 3, "body"⟩, ⟨"sch5:23", "5", "3", 4, 2, "body"⟩]
def instr_73_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-XIII-1855", 318), ("body:4", "ACT-V-1908", 165), ("body:5", "ACT-XIII-1855", 318), ("body:6", "ACT-XXVI-1881", 561), ("body:6", "ORD-LI-2002", 712), ("body:6", "ORD-LI-2002", 712), ("body:6", "ORD-LI-2002", 712), ("body:7", "Carriage by Air Act, 1934", 962), ("body:7", "Carriage by Air (International Convention) Act, 1966", 962), ("body:7", "Carriage by Air (Supplementary Convention) Act, 1968", 962), ("sch1:partIII/15", "ACT-XXVI-1881", 561), ("sch1:partIII/15", "ORD-LI-2002", 712), ("sch1:partIII/15", "ORD-LI-2002", 712), ("sch2:partIII/15", "ACT-XXVI-1881", 561), ("sch2:partIII/15", "ORD-LI-2002", 712), ("sch2:partIII/15", "ORD-LI-2002", 712), ("sch4:15", "ACT-XXVI-1881", 561), ("sch4:15", "ORD-LI-2002", 712), ("sch4:15", "ORD-LI-2002", 712), ("sch5:15", "ACT-XXVI-1881", 561), ("sch5:15", "ORD-LI-2002", 712), ("sch5:15", "ORD-LI-2002", 712), ("sch6:6", "ACT-XXXIX-1925", 630)]
def instr_73_defRefs : List (String × String × Nat) :=
  []
def instr_73 : Instr :=
  { code := "ACT-IV-2012",
    title := "Carriage by Air Act, 2012",
    year := 2012,
    sections := instr_73_sections,
    defs := instr_73_defs,
    internalRefs := instr_73_internalRefs,
    externalRefs := instr_73_externalRefs,
    defRefs := instr_73_defRefs }
theorem instr_73_missing_sec : internalMissingSectionFaults instr_73 = [] := by decide +kernel
theorem instr_73_omitted_sec : internalOmittedSectionFaults instr_73 = [] := by decide +kernel
theorem instr_73_missing_sub : internalMissingSubFaults instr_73 = [] := by decide +kernel
theorem instr_73_omitted_sub : internalOmittedSubFaults instr_73 = [] := by decide +kernel
theorem instr_73_external : externalFaults statuteIndex statuteIndexTree instr_73 = [("body:7", "Carriage by Air Act, 1934"), ("body:7", "Carriage by Air (International Convention) Act, 1966"), ("body:7", "Carriage by Air (Supplementary Convention) Act, 1968")] := by decide +kernel
theorem instr_73_defrefs : defRefFaults instr_73 = [] := by decide +kernel
theorem instr_73_dup_secs : duplicateSectionKeys instr_73 = ["sch4:4", "sch4:23", "sch5:4", "sch5:5"] := by decide +kernel
def instr_73_dup_subs_expected_0 : List (String × String) := []
theorem instr_73_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_73_sections_0, [], [], [], []⟩ = instr_73_dup_subs_expected_0 := by decide +kernel
def instr_73_dup_subs_expected_1 : List (String × String) := []
theorem instr_73_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_73_sections_1, [], [], [], []⟩ = instr_73_dup_subs_expected_1 := by decide +kernel
def instr_73_dup_subs_expected_2 : List (String × String) := []
theorem instr_73_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_73_sections_2, [], [], [], []⟩ = instr_73_dup_subs_expected_2 := by decide +kernel
def instr_73_dup_subs_expected_3 : List (String × String) := [("sch5:21", "2"), ("sch5:21", "2/a"), ("sch5:21", "2/b")]
theorem instr_73_dup_subs_3 : duplicateSubPaths ⟨"", "", 0, instr_73_sections_3, [], [], [], []⟩ = instr_73_dup_subs_expected_3 := by decide +kernel
theorem instr_73_dup_subs : duplicateSubPaths instr_73 = instr_73_dup_subs_expected_0 ++ (instr_73_dup_subs_expected_1 ++ (instr_73_dup_subs_expected_2 ++ (instr_73_dup_subs_expected_3))) := ((splitDupSub instr_73_sections_0 (instr_73_sections_1 ++ (instr_73_sections_2 ++ (instr_73_sections_3)))).trans (appEq instr_73_dup_subs_0 ((splitDupSub instr_73_sections_1 (instr_73_sections_2 ++ (instr_73_sections_3))).trans (appEq instr_73_dup_subs_1 ((splitDupSub instr_73_sections_2 (instr_73_sections_3)).trans (appEq instr_73_dup_subs_2 instr_73_dup_subs_3))))))
theorem instr_73_body_gaps : bodySectionGaps instr_73 = [] := by decide +kernel

-- ACT-XXVI-1925: Carriage of Goods by Sea Act, 1925
def instr_74_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_74_defs : List String :=
  []
def instr_74_internalRefs : List InternalRef :=
  []
def instr_74_externalRefs : List (String × String × Nat) :=
  [("body:7", "Merchant Shipping Act, 1894", 962)]
def instr_74_defRefs : List (String × String × Nat) :=
  []
def instr_74 : Instr :=
  { code := "ACT-XXVI-1925",
    title := "Carriage of Goods by Sea Act, 1925",
    year := 1925,
    sections := instr_74_sections,
    defs := instr_74_defs,
    internalRefs := instr_74_internalRefs,
    externalRefs := instr_74_externalRefs,
    defRefs := instr_74_defRefs }
theorem instr_74_missing_sec : internalMissingSectionFaults instr_74 = [] := by decide +kernel
theorem instr_74_omitted_sec : internalOmittedSectionFaults instr_74 = [] := by decide +kernel
theorem instr_74_missing_sub : internalMissingSubFaults instr_74 = [] := by decide +kernel
theorem instr_74_omitted_sub : internalOmittedSubFaults instr_74 = [] := by decide +kernel
theorem instr_74_external : externalFaults statuteIndex statuteIndexTree instr_74 = [("body:7", "Merchant Shipping Act, 1894")] := by decide +kernel
theorem instr_74_defrefs : defRefFaults instr_74 = [] := by decide +kernel
theorem instr_74_dup_secs : duplicateSectionKeys instr_74 = ["sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:5", "sch1:6"] := by decide +kernel
theorem instr_74_dup_subs : duplicateSubPaths instr_74 = [] := by decide +kernel
theorem instr_74_body_gaps : bodySectionGaps instr_74 = [] := by decide +kernel

-- ACT-III-1865: Carriers Act, 1865
def instr_75_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, [⟨"def:person", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩]
def instr_75_defs : List String :=
  ["person"]
def instr_75_internalRefs : List InternalRef :=
  [⟨"body:8", "3", "", 2, 0, "body"⟩]
def instr_75_externalRefs : List (String × String × Nat) :=
  [("body:6", "ACT-I-1894", 5), ("body:7", "ACT-I-1894", 5)]
def instr_75_defRefs : List (String × String × Nat) :=
  []
def instr_75 : Instr :=
  { code := "ACT-III-1865",
    title := "Carriers Act, 1865",
    year := 1865,
    sections := instr_75_sections,
    defs := instr_75_defs,
    internalRefs := instr_75_internalRefs,
    externalRefs := instr_75_externalRefs,
    defRefs := instr_75_defRefs }
theorem instr_75_missing_sec : internalMissingSectionFaults instr_75 = [] := by decide +kernel
theorem instr_75_omitted_sec : internalOmittedSectionFaults instr_75 = [] := by decide +kernel
theorem instr_75_missing_sub : internalMissingSubFaults instr_75 = [] := by decide +kernel
theorem instr_75_omitted_sub : internalOmittedSubFaults instr_75 = [] := by decide +kernel
theorem instr_75_external : externalFaults statuteIndex statuteIndexTree instr_75 = [] := by decide +kernel
theorem instr_75_defrefs : defRefFaults instr_75 = [] := by decide +kernel
theorem instr_75_dup_secs : duplicateSectionKeys instr_75 = [] := by decide +kernel
theorem instr_75_dup_subs : duplicateSubPaths instr_75 = [] := by decide +kernel
theorem instr_75_body_gaps : bodySectionGaps instr_75 = [] := by decide +kernel

-- ACT-XXI-1850: Caste Disabilities Removal Act, 1850
def instr_76_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩]
def instr_76_defs : List String :=
  []
def instr_76_internalRefs : List InternalRef :=
  []
def instr_76_externalRefs : List (String × String × Nat) :=
  []
def instr_76_defRefs : List (String × String × Nat) :=
  []
def instr_76 : Instr :=
  { code := "ACT-XXI-1850",
    title := "Caste Disabilities Removal Act, 1850",
    year := 1850,
    sections := instr_76_sections,
    defs := instr_76_defs,
    internalRefs := instr_76_internalRefs,
    externalRefs := instr_76_externalRefs,
    defRefs := instr_76_defRefs }
theorem instr_76_missing_sec : internalMissingSectionFaults instr_76 = [] := by decide +kernel
theorem instr_76_omitted_sec : internalOmittedSectionFaults instr_76 = [] := by decide +kernel
theorem instr_76_missing_sub : internalMissingSubFaults instr_76 = [] := by decide +kernel
theorem instr_76_omitted_sub : internalOmittedSubFaults instr_76 = [] := by decide +kernel
theorem instr_76_external : externalFaults statuteIndex statuteIndexTree instr_76 = [] := by decide +kernel
theorem instr_76_defrefs : defRefFaults instr_76 = [] := by decide +kernel
theorem instr_76_dup_secs : duplicateSectionKeys instr_76 = [] := by decide +kernel
theorem instr_76_dup_subs : duplicateSubPaths instr_76 = [] := by decide +kernel
theorem instr_76_body_gaps : bodySectionGaps instr_76 = [] := by decide +kernel

-- ACT-I-1871: Cattle-trespass Act, 1871
def instr_77_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, [⟨"def:officer of police", .inForce⟩, ⟨"def:local authority", .inForce⟩, ⟨"def:local fund", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .repealed, []⟩,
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
   ⟨"body", "31", .inForce, [⟨"a", .inForce⟩]⟩]
def instr_77_defs : List String :=
  ["officer of police", "local authority", "local fund"]
def instr_77_internalRefs : List InternalRef :=
  [⟨"body:15", "20", "", 19, 0, "body"⟩, ⟨"body:16", "15", "", 14, 0, "body"⟩, ⟨"body:16", "14", "", 13, 4, "body"⟩, ⟨"body:17", "16", "", 15, 6, "body"⟩, ⟨"body:17", "13", "", 12, 0, "body"⟩, ⟨"body:23", "22", "", 21, 0, "body"⟩, ⟨"body:27", "19", "", 18, 0, "body"⟩, ⟨"body:28", "25", "", 24, 0, "body"⟩, ⟨"body:28", "26", "", 25, 0, "body"⟩, ⟨"body:28", "27", "", 26, 0, "body"⟩]
def instr_77_externalRefs : List (String × String × Nat) :=
  [("body:6", "ACT-XLV-1860", 399)]
def instr_77_defRefs : List (String × String × Nat) :=
  []
def instr_77 : Instr :=
  { code := "ACT-I-1871",
    title := "Cattle-trespass Act, 1871",
    year := 1871,
    sections := instr_77_sections,
    defs := instr_77_defs,
    internalRefs := instr_77_internalRefs,
    externalRefs := instr_77_externalRefs,
    defRefs := instr_77_defRefs }
theorem instr_77_missing_sec : internalMissingSectionFaults instr_77 = [] := by decide +kernel
theorem instr_77_omitted_sec : internalOmittedSectionFaults instr_77 = [] := by decide +kernel
theorem instr_77_missing_sub : internalMissingSubFaults instr_77 = [] := by decide +kernel
theorem instr_77_omitted_sub : internalOmittedSubFaults instr_77 = [] := by decide +kernel
theorem instr_77_external : externalFaults statuteIndex statuteIndexTree instr_77 = [] := by decide +kernel
theorem instr_77_defrefs : defRefFaults instr_77 = [] := by decide +kernel
theorem instr_77_dup_secs : duplicateSectionKeys instr_77 = [] := by decide +kernel
theorem instr_77_dup_subs : duplicateSubPaths instr_77 = [] := by decide +kernel
theorem instr_77_body_gaps : bodySectionGaps instr_77 = [] := by decide +kernel

-- ACT-XIX-1997: Central Depositories Act, 1997
def instr_78_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:account", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:account-holder", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:central depository", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:central depository register", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:central depository system", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:debenture", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:document evidencing title", .inForce⟩, ⟨"10/a", .inForce⟩, ⟨"10/b", .inForce⟩, ⟨"11", .inForce⟩, ⟨"def:eligible pledgee", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"def:information", .inForce⟩, ⟨"14", .inForce⟩, ⟨"def:issuer", .inForce⟩, ⟨"15", .inForce⟩, ⟨"def:jumbo certificates", .inForce⟩, ⟨"16", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"17", .inForce⟩, ⟨"def:participant", .inForce⟩, ⟨"17/a", .inForce⟩, ⟨"17/b", .inForce⟩, ⟨"17/prov", .inForce⟩, ⟨"17/b/i", .inForce⟩, ⟨"17/b/ii", .inForce⟩, ⟨"17/b/iii", .inForce⟩, ⟨"18", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"19", .inForce⟩, ⟨"def:record", .inForce⟩, ⟨"19/a", .inForce⟩, ⟨"19/b", .inForce⟩, ⟨"19/c", .inForce⟩, ⟨"19/d", .inForce⟩, ⟨"19/d/i", .inForce⟩, ⟨"19/d/ii", .inForce⟩, ⟨"19/d/iii", .inForce⟩, ⟨"20", .inForce⟩, ⟨"def:register of members", .inForce⟩, ⟨"21", .inForce⟩, ⟨"def:register of debenture-holders", .inForce⟩, ⟨"22", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"23", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"24", .inForce⟩, ⟨"def:security", .inForce⟩, ⟨"24/a", .inForce⟩, ⟨"24/b", .inForce⟩, ⟨"24/c", .inForce⟩, ⟨"24/d", .inForce⟩, ⟨"25", .inForce⟩, ⟨"def:State Bank", .inForce⟩, ⟨"26", .inForce⟩, ⟨"def:stock exchange", .inForce⟩, ⟨"27", .inForce⟩, ⟨"def:sub-account", .inForce⟩, ⟨"28", .inForce⟩, ⟨"def:sub-account holder", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/expl", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩]
def instr_78_sections_1 : List Section :=
  [⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩]
def instr_78_sections : List Section :=
  instr_78_sections_0 ++ (instr_78_sections_1)
def instr_78_defs : List String :=
  ["account", "account-holder", "Authority", "central depository", "central depository register", "central depository system", "debenture", "document evidencing title", "eligible pledgee", "information", "issuer", "jumbo certificates", "member", "participant", "prescribed", "record", "register of members", "register of debenture-holders", "Registrar", "regulations", "security", "State Bank", "stock exchange", "sub-account", "sub-account holder"]
def instr_78_internalRefs : List InternalRef :=
  [⟨"body:2", "14", "", 13, 4, "body"⟩, ⟨"body:2", "12", "", 11, 11, "body"⟩, ⟨"body:4", "12", "", 11, 11, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "5", "2/b", 4, 5, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "6", "", 5, 2, "body"⟩, ⟨"body:9", "5", "", 4, 15, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "2", 8, 7, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "5", 8, 12, "body"⟩, ⟨"body:9", "9", "6", 8, 13, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "3", 8, 9, "body"⟩, ⟨"body:9", "9", "3", 8, 9, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:12", "12", "2", 11, 1, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "3", 13, 2, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:21", "20", "", 19, 2, "body"⟩, ⟨"body:22", "22", "1", 21, 0, "body"⟩, ⟨"body:22", "22", "1", 21, 0, "body"⟩, ⟨"body:26", "26", "1", 25, 0, "body"⟩, ⟨"body:27", "27", "3", 26, 2, "body"⟩, ⟨"body:27", "27", "7", 26, 12, "body"⟩, ⟨"body:27", "27", "8", 26, 13, "body"⟩, ⟨"body:28", "24", "", 23, 2, "body"⟩, ⟨"body:28", "28", "1", 27, 0, "body"⟩, ⟨"body:28", "28", "3", 27, 2, "body"⟩, ⟨"body:32", "31", "1", 30, 0, "body"⟩, ⟨"body:32", "31", "1", 30, 0, "body"⟩, ⟨"body:35", "9", "2", 8, 7, "body"⟩, ⟨"body:35", "9", "3", 8, 9, "body"⟩, ⟨"body:35", "9", "5", 8, 12, "body"⟩, ⟨"body:35", "35", "4", 34, 22, "body"⟩]
def instr_78_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Securities and Exchange Ordinance, 1969", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Securities and Exchange Ordinance, 1969", 962), ("body:2", "ACT-XXXIII-1956", 617), ("body:2", "Securities and Exchange Ordinance, 1969", 962), ("body:3", "Companies Ordinance, 1984", 962), ("body:5", "Companies Ordinance, 1984", 962), ("body:5", "Companies Ordinance, 1984", 962), ("body:5", "Companies Ordinance, 1984", 962), ("body:9", "Companies Ordinance, 1984", 962), ("body:11", "Companies Ordinance, 1984", 962), ("body:12", "ACT-IX-1872", 102), ("body:12", "ACT-IX-1872", 102), ("body:25", "Companies Ordinance, 1984", 962), ("body:25", "Companies Ordinance, 1984", 962), ("body:25", "Companies Ordinance, 1984", 962), ("body:27", "Companies Ordinance, 1984", 962), ("body:27", "Companies Ordinance, 1984", 962), ("body:27", "ACT-V-1908", 165), ("body:27", "ACT-XLV-1860", 399), ("body:27", "ACT-XLV-1860", 399), ("body:27", "ACT-V-1908", 165), ("body:27", "ACT-XLV-1860", 399), ("body:30", "ACT-V-1898", 164), ("body:33", "ACT-V-1908", 165), ("body:33", "ACT-XLV-1860", 399), ("body:33", "ACT-XLV-1860", 399), ("body:33", "ACT-V-1898", 164), ("body:34", "Companies Ordinance, 1984", 962), ("body:34", "Companies Ordinance, 1984", 962), ("body:34", "Companies Ordinance, 1984", 962), ("body:34", "Companies Ordinance, 1984", 962), ("body:34", "Companies Ordinance, 1984", 962)]
def instr_78_defRefs : List (String × String × Nat) :=
  []
def instr_78 : Instr :=
  { code := "ACT-XIX-1997",
    title := "Central Depositories Act, 1997",
    year := 1997,
    sections := instr_78_sections,
    defs := instr_78_defs,
    internalRefs := instr_78_internalRefs,
    externalRefs := instr_78_externalRefs,
    defRefs := instr_78_defRefs }
theorem instr_78_missing_sec : internalMissingSectionFaults instr_78 = [] := by decide +kernel
theorem instr_78_omitted_sec : internalOmittedSectionFaults instr_78 = [] := by decide +kernel
theorem instr_78_missing_sub : internalMissingSubFaults instr_78 = [] := by decide +kernel
theorem instr_78_omitted_sub : internalOmittedSubFaults instr_78 = [] := by decide +kernel
theorem instr_78_external : externalFaults statuteIndex statuteIndexTree instr_78 = [("body:2", "Companies Ordinance, 1984"), ("body:2", "Securities and Exchange Ordinance, 1969"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Securities and Exchange Ordinance, 1969"), ("body:2", "Securities and Exchange Ordinance, 1969"), ("body:3", "Companies Ordinance, 1984"), ("body:5", "Companies Ordinance, 1984"), ("body:5", "Companies Ordinance, 1984"), ("body:5", "Companies Ordinance, 1984"), ("body:9", "Companies Ordinance, 1984"), ("body:11", "Companies Ordinance, 1984"), ("body:25", "Companies Ordinance, 1984"), ("body:25", "Companies Ordinance, 1984"), ("body:25", "Companies Ordinance, 1984"), ("body:27", "Companies Ordinance, 1984"), ("body:27", "Companies Ordinance, 1984"), ("body:34", "Companies Ordinance, 1984"), ("body:34", "Companies Ordinance, 1984"), ("body:34", "Companies Ordinance, 1984"), ("body:34", "Companies Ordinance, 1984"), ("body:34", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_78_defrefs : defRefFaults instr_78 = [] := by decide +kernel
theorem instr_78_dup_secs : duplicateSectionKeys instr_78 = [] := by decide +kernel
def instr_78_dup_subs_expected_0 : List (String × String) := []
theorem instr_78_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_78_sections_0, [], [], [], []⟩ = instr_78_dup_subs_expected_0 := by decide +kernel
def instr_78_dup_subs_expected_1 : List (String × String) := []
theorem instr_78_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_78_sections_1, [], [], [], []⟩ = instr_78_dup_subs_expected_1 := by decide +kernel
theorem instr_78_dup_subs : duplicateSubPaths instr_78 = instr_78_dup_subs_expected_0 ++ (instr_78_dup_subs_expected_1) := ((splitDupSub instr_78_sections_0 (instr_78_sections_1)).trans (appEq instr_78_dup_subs_0 instr_78_dup_subs_1))
theorem instr_78_body_gaps : bodySectionGaps instr_78 = [] := by decide +kernel

-- ORD-XXXIV-1979: Central Excise Duty on Sugar (Validation) Ordinance, 1979
def instr_79_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩]
def instr_79_defs : List String :=
  []
def instr_79_internalRefs : List InternalRef :=
  []
def instr_79_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-I-1944", 9)]
def instr_79_defRefs : List (String × String × Nat) :=
  []
def instr_79 : Instr :=
  { code := "ORD-XXXIV-1979",
    title := "Central Excise Duty on Sugar (Validation) Ordinance, 1979",
    year := 1979,
    sections := instr_79_sections,
    defs := instr_79_defs,
    internalRefs := instr_79_internalRefs,
    externalRefs := instr_79_externalRefs,
    defRefs := instr_79_defRefs }
theorem instr_79_missing_sec : internalMissingSectionFaults instr_79 = [] := by decide +kernel
theorem instr_79_omitted_sec : internalOmittedSectionFaults instr_79 = [] := by decide +kernel
theorem instr_79_missing_sub : internalMissingSubFaults instr_79 = [] := by decide +kernel
theorem instr_79_omitted_sub : internalOmittedSubFaults instr_79 = [] := by decide +kernel
theorem instr_79_external : externalFaults statuteIndex statuteIndexTree instr_79 = [] := by decide +kernel
theorem instr_79_defrefs : defRefFaults instr_79 = [] := by decide +kernel
theorem instr_79_dup_secs : duplicateSectionKeys instr_79 = [] := by decide +kernel
theorem instr_79_dup_subs : duplicateSubPaths instr_79 = [] := by decide +kernel
theorem instr_79_body_gaps : bodySectionGaps instr_79 = [] := by decide +kernel

-- ACT-I-1944: Central Excises And Salt Act,1944)
def instr_80_sections : List Section :=
  []
def instr_80_defs : List String :=
  []
def instr_80_internalRefs : List InternalRef :=
  []
def instr_80_externalRefs : List (String × String × Nat) :=
  []
def instr_80_defRefs : List (String × String × Nat) :=
  []
def instr_80 : Instr :=
  { code := "ACT-I-1944",
    title := "Central Excises And Salt Act,1944)",
    year := 1944,
    sections := instr_80_sections,
    defs := instr_80_defs,
    internalRefs := instr_80_internalRefs,
    externalRefs := instr_80_externalRefs,
    defRefs := instr_80_defRefs }
theorem instr_80_missing_sec : internalMissingSectionFaults instr_80 = [] := by decide +kernel
theorem instr_80_omitted_sec : internalOmittedSectionFaults instr_80 = [] := by decide +kernel
theorem instr_80_missing_sub : internalMissingSubFaults instr_80 = [] := by decide +kernel
theorem instr_80_omitted_sub : internalOmittedSubFaults instr_80 = [] := by decide +kernel
theorem instr_80_external : externalFaults statuteIndex statuteIndexTree instr_80 = [] := by decide +kernel
theorem instr_80_defrefs : defRefFaults instr_80 = [] := by decide +kernel
theorem instr_80_dup_secs : duplicateSectionKeys instr_80 = [] := by decide +kernel
theorem instr_80_dup_subs : duplicateSubPaths instr_80 = [] := by decide +kernel
theorem instr_80_body_gaps : bodySectionGaps instr_80 = [] := by decide +kernel

-- ORD-VII-1970: Central Law Officers Ordinance, 1970
def instr_81_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "3A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4A", .inForce, []⟩,
   ⟨"body", "5", .omitted, []⟩]
def instr_81_defs : List String :=
  []
def instr_81_internalRefs : List InternalRef :=
  [⟨"body:2", "2", "1", 1, 0, "body"⟩, ⟨"body:3", "2", "1", 1, 0, "body"⟩, ⟨"body:3A", "2", "2", 1, 1, "body"⟩]
def instr_81_externalRefs : List (String × String × Nat) :=
  [("body:3A", "Central Law Officers (Amendment) Ordinance, 1979", 962)]
def instr_81_defRefs : List (String × String × Nat) :=
  []
def instr_81 : Instr :=
  { code := "ORD-VII-1970",
    title := "Central Law Officers Ordinance, 1970",
    year := 1970,
    sections := instr_81_sections,
    defs := instr_81_defs,
    internalRefs := instr_81_internalRefs,
    externalRefs := instr_81_externalRefs,
    defRefs := instr_81_defRefs }
theorem instr_81_missing_sec : internalMissingSectionFaults instr_81 = [] := by decide +kernel
theorem instr_81_omitted_sec : internalOmittedSectionFaults instr_81 = [] := by decide +kernel
theorem instr_81_missing_sub : internalMissingSubFaults instr_81 = [] := by decide +kernel
theorem instr_81_omitted_sub : internalOmittedSubFaults instr_81 = [] := by decide +kernel
theorem instr_81_external : externalFaults statuteIndex statuteIndexTree instr_81 = [("body:3A", "Central Law Officers (Amendment) Ordinance, 1979")] := by decide +kernel
theorem instr_81_defrefs : defRefFaults instr_81 = [] := by decide +kernel
theorem instr_81_dup_secs : duplicateSectionKeys instr_81 = [] := by decide +kernel
theorem instr_81_dup_subs : duplicateSubPaths instr_81 = [] := by decide +kernel
theorem instr_81_body_gaps : bodySectionGaps instr_81 = [] := by decide +kernel

end PkLaw.Gen
