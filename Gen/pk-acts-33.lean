-- shard-weight: 79336 heavy=false
-- Generated shard pk-acts-33 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-XXXIII-1956, ORD-LXVII-2001, ORD-VI-1981, ACT-VII-2023, ACT-XV-2012, ACT-XXXIX-1925, ORD-XX-1970, ACT-XV-1934, PK-1887-SUITS-VALUATION-ACT-1887, ACT-VII-1887, ACT-VIII-2020, ACT-XXXIII-1997, ACT-XVII-2023, ACT-XXIII-2023, ACT-XXVII-1973, ACT-X-2018, ACT-XXI-1991, ORD-XV-2000, ACT-I-2014, ACT-XL-1976, ORD-XXVIII-1960, ORD-XLVI-1959, ORD-XXXIX-1962, ACT-XIII-1885, ACT-X-1992, ACT-XXXV-1964, ACT-XIII-2024, ACT-II-1901, ACT-VIII-1851, ACT-XXVIII-2022, ACT-III-2024, ACT-III-2013, ACT-LVI-2023, ORD-XIX-2001, ACT-II-2013, ORD-XXXIX-1981, ACT-XXX-2023, ACT-XI-1886, ACT-XLV-1956, ACT-XIII-1972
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

-- ACT-XXXIII-1956: State Bank of Pakistan (SBP) Act, 1956
def instr_834_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .omitted⟩, ⟨"aa", .inForce⟩, ⟨"def:advanced degree", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:approved foreign exchange", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:the Bank", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:bank notes", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Co-operative Bank", .inForce⟩, ⟨"ff", .inForce⟩, ⟨"def:debentures", .inForce⟩, ⟨"ffa", .inForce⟩, ⟨"def:development finance activity", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"h", .omitted⟩, ⟨"i", .inForce⟩, ⟨"def:Deputy Governor", .inForce⟩, ⟨"i/ia", .inForce⟩, ⟨"def:international reserves", .inForce⟩, ⟨"i/ii", .inForce⟩, ⟨"def:loans and advances", .inForce⟩, ⟨"j", .omitted⟩, ⟨"k", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"ka", .inForce⟩, ⟨"def:monetary liabilities", .inForce⟩, ⟨"ka/i", .inForce⟩, ⟨"ka/ii", .inForce⟩, ⟨"ka/iii", .inForce⟩, ⟨"ka/iv", .inForce⟩, ⟨"ka/v", .inForce⟩, ⟨"kb", .inForce⟩, ⟨"def:price stability", .inForce⟩, ⟨"kc", .inForce⟩, ⟨"def:recognized university", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:rupee coin", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:scheduled bank", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:securities", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:shares", .inForce⟩, ⟨"oa", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Monetary Policy Committee", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "4A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "4B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4C", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩]⟩,
   ⟨"body", "5", .omitted, []⟩,
   ⟨"body", "6", .omitted, []⟩,
   ⟨"body", "7", .omitted, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "8A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "9A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩]⟩,
   ⟨"body", "9B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "9C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "9D", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .omitted⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "9E", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "9F", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "9G", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11", .omitted, []⟩,
   ⟨"body", "11A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "12", .omitted, []⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "14A", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "14B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .omitted⟩]⟩,
   ⟨"body", "16", .omitted, []⟩,
   ⟨"body", "16A", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_834_sections_1 : List Section :=
  [⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .omitted⟩, ⟨"2/b", .omitted⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .omitted⟩, ⟨"2/e", .omitted⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4A", .omitted⟩, ⟨"4B", .omitted⟩, ⟨"4C", .omitted⟩, ⟨"4D", .inForce⟩, ⟨"5", .omitted⟩, ⟨"6", .omitted⟩, ⟨"6A", .omitted⟩, ⟨"6B", .omitted⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/a", .inForce⟩, ⟨"10/b", .inForce⟩, ⟨"10/c", .inForce⟩, ⟨"10/prov", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"13/a", .inForce⟩, ⟨"13/b", .inForce⟩, ⟨"13/c", .inForce⟩, ⟨"13/d", .inForce⟩, ⟨"13/e", .inForce⟩, ⟨"13/f", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"16/a", .inForce⟩, ⟨"16/b", .inForce⟩, ⟨"16/c", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"18A", .inForce⟩, ⟨"19", .omitted⟩, ⟨"19A", .omitted⟩, ⟨"20", .inForce⟩]⟩,
   ⟨"body", "17A", .omitted, []⟩,
   ⟨"body", "17B", .omitted, []⟩,
   ⟨"body", "17C", .omitted, []⟩,
   ⟨"body", "17D", .omitted, []⟩,
   ⟨"body", "17E", .omitted, []⟩,
   ⟨"body", "17F", .inForce, []⟩,
   ⟨"body", "17G", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "17H", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5A", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "45A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "46A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "46B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .omitted, []⟩,
   ⟨"body", "52A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_834_sections_2 : List Section :=
  [⟨"body", "54", .inForce, [⟨"1", .omitted⟩, ⟨"2", .inForce⟩, ⟨"2/a", .omitted⟩, ⟨"2/b", .omitted⟩, ⟨"2/c", .omitted⟩, ⟨"2/d", .omitted⟩, ⟨"2/e", .omitted⟩, ⟨"2/f", .omitted⟩, ⟨"2/g", .omitted⟩, ⟨"2/h", .omitted⟩, ⟨"2/i", .omitted⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .omitted⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .omitted⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .omitted⟩, ⟨"2/t", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "54A", .inForce, []⟩,
   ⟨"body", "54B", .inForce, []⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_834_sections : List Section :=
  instr_834_sections_0 ++ (instr_834_sections_1 ++ (instr_834_sections_2))
def instr_834_defs : List String :=
  ["advanced degree", "approved foreign exchange", "the Bank", "bank notes", "Co-operative Bank", "debentures", "development finance activity", "Director", "Deputy Governor", "international reserves", "loans and advances", "member", "monetary liabilities", "price stability", "recognized university", "rupee coin", "scheduled bank", "securities", "shares", "Government", "Monetary Policy Committee"]
def instr_834_internalRefs : List InternalRef :=
  [⟨"body:1", "46", "", 69, 3, "body"⟩, ⟨"body:2", "19", "", 41, 0, "body"⟩, ⟨"body:2", "24", "", 46, 3, "body"⟩, ⟨"body:2", "37", "1", 59, 0, "body"⟩, ⟨"body:2", "9D", "", 16, 10, "body"⟩, ⟨"body:4", "42", "", 64, 8, "body"⟩, ⟨"body:4", "4", "2", 3, 1, "body"⟩, ⟨"body:4", "4", "2", 3, 1, "body"⟩, ⟨"body:4A", "4", "", 3, 7, "body"⟩, ⟨"body:4A", "4A", "a", 4, 0, "body"⟩, ⟨"body:4A", "4A", "b", 4, 1, "body"⟩, ⟨"body:4B", "4B", "1", 5, 0, "body"⟩, ⟨"body:4B", "4B", "2", 5, 1, "body"⟩, ⟨"body:4C", "4B", "", 5, 3, "body"⟩, ⟨"body:9", "9D", "", 16, 10, "body"⟩, ⟨"body:9A", "9D", "", 16, 10, "body"⟩, ⟨"body:9C", "9C", "1", 15, 0, "body"⟩, ⟨"body:10", "10", "1", 20, 0, "body"⟩, ⟨"body:10", "10", "3", 20, 2, "body"⟩, ⟨"body:11A", "11A", "1", 22, 0, "body"⟩, ⟨"body:11A", "11A", "2", 22, 1, "body"⟩, ⟨"body:11A", "11A", "3", 22, 2, "body"⟩, ⟨"body:14B", "14B", "1", 27, 0, "body"⟩, ⟨"body:14B", "14B", "1", 27, 0, "body"⟩, ⟨"body:15", "13", "", 24, 10, "body"⟩, ⟨"body:15", "13", "", 24, 10, "body"⟩, ⟨"body:15", "15", "1", 28, 0, "body"⟩, ⟨"body:15", "15", "2", 28, 4, "body"⟩, ⟨"body:16A", "11A", "", 22, 6, "body"⟩, ⟨"body:16A", "11A", "", 22, 6, "body"⟩, ⟨"body:17", "17A", "", 32, 0, "body"⟩, ⟨"body:17", "17B", "", 33, 0, "body"⟩, ⟨"body:17", "17C", "", 34, 0, "body"⟩, ⟨"body:17", "17D", "", 35, 0, "body"⟩, ⟨"body:17", "17E", "", 36, 0, "body"⟩, ⟨"body:17", "17", "2", 31, 3, "body"⟩, ⟨"body:17G", "20", "2", 42, 1, "body"⟩, ⟨"body:17G", "20", "3", 42, 2, "body"⟩, ⟨"body:17G", "20", "3A", 42, 3, "body"⟩, ⟨"body:17G", "20", "2", 42, 1, "body"⟩, ⟨"body:17G", "20", "3", 42, 2, "body"⟩, ⟨"body:17G", "20", "3A", 42, 3, "body"⟩, ⟨"body:17G", "17G", "1", 38, 0, "body"⟩, ⟨"body:17H", "17H", "1", 39, 0, "body"⟩, ⟨"body:18", "17G", "", 38, 5, "body"⟩, ⟨"body:24", "35", "", 57, 4, "body"⟩, ⟨"body:25", "25", "2", 47, 1, "body"⟩, ⟨"body:26", "32", "", 54, 2, "body"⟩, ⟨"body:30", "17", "", 31, 57, "body"⟩, ⟨"body:30", "17", "", 31, 57, "body"⟩, ⟨"body:30", "17", "", 31, 57, "body"⟩, ⟨"body:30", "30", "4", 52, 11, "body"⟩, ⟨"body:31", "30", "1/a", 52, 1, "body"⟩, ⟨"body:32", "26", "2", 48, 1, "body"⟩, ⟨"body:34", "33", "3", 55, 2, "body"⟩, ⟨"body:36", "36", "2", 58, 1, "body"⟩, ⟨"body:37", "37", "2/a", 59, 2, "body"⟩, ⟨"body:37", "37", "2/a", 59, 2, "body"⟩, ⟨"body:37", "37", "2/b", 59, 7, "body"⟩, ⟨"body:37", "37", "2/a/ii", 59, 4, "body"⟩, ⟨"body:37", "37", "2/a/iii", 59, 6, "body"⟩, ⟨"body:37", "37", "2", 59, 1, "body"⟩, ⟨"body:38", "17", "", 31, 57, "body"⟩, ⟨"body:38", "36", "3", 58, 2, "body"⟩, ⟨"body:38", "36", "6", 58, 3, "body"⟩, ⟨"body:38", "36", "7", 58, 3, "body"⟩, ⟨"body:38", "36", "8", 58, 3, "body"⟩, ⟨"body:42", "42", "2", 64, 1, "body"⟩, ⟨"body:44", "43", "", 65, 5, "body"⟩, ⟨"body:45", "9", "5", 12, 8, "body"⟩, ⟨"body:46B", "39", "", 61, 3, "body"⟩, ⟨"body:52A", "52A", "1", 78, 0, "body"⟩, ⟨"body:54", "17", "", 31, 57, "body"⟩]
def instr_834_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-II-1912", 28), ("body:2", "Capital Issues (Continuance of Control) Act, 1947", 962), ("body:9C", "State Bank of Pakistan (Amendment) Act, 2021", 962), ("body:9C", "State Bank of Pakistan (Amendment) Act, 2021", 962), ("body:14", "State Bank of Pakistan (Amendment) Act, 2021", 962), ("body:17", "Pakistan (Monetary System and Reserve Bank) Order, 1947", 962), ("body:17G", "State Bank of Pakistan (Amendment) Act, 2021", 962), ("body:18", "State Bank of Pakistan (Amendment) Act, 2021", 962), ("body:23", "Pakistan (Monetary System and Reserve Bank) Order, 1947", 962), ("body:30", "Pakistan (Monetary System and Reserve Bank) Order, 1947", 962), ("body:35", "ACT-XXVI-1881", 561), ("body:37", "Companies Act, 1913", 962), ("body:46", "Evidence Act, 1872", 962), ("body:46", "ACT-V-1908", 165), ("body:46", "ACT-XLV-1860", 399), ("body:46A", "ORD-LVII-1962", 726), ("body:46A", "ACT-XIX-1974", 369), ("body:48", "ACT-II-1899", 26), ("body:49", "Wealth Tax Act, 1963", 962), ("body:49", "Income Tax Ordinance, 1979", 962), ("body:55", "State Bank of Pakistan Ordinance, 1955", 962), ("body:55", "State Bank of Pakistan Ordinance, 1955", 962)]
def instr_834_defRefs : List (String × String × Nat) :=
  []
def instr_834 : Instr :=
  { code := "ACT-XXXIII-1956",
    title := "State Bank of Pakistan (SBP) Act, 1956",
    year := 1956,
    sections := instr_834_sections,
    defs := instr_834_defs,
    internalRefs := instr_834_internalRefs,
    externalRefs := instr_834_externalRefs,
    defRefs := instr_834_defRefs }
theorem instr_834_missing_sec : internalMissingSectionFaults instr_834 = [] := by decide +kernel
theorem instr_834_omitted_sec : internalOmittedSectionFaults instr_834 = [("body:17", "17A"), ("body:17", "17B"), ("body:17", "17C"), ("body:17", "17D"), ("body:17", "17E")] := by decide +kernel
theorem instr_834_missing_sub : internalMissingSubFaults instr_834 = [("body:38", "36", "6"), ("body:38", "36", "7"), ("body:38", "36", "8")] := by decide +kernel
theorem instr_834_omitted_sub : internalOmittedSubFaults instr_834 = [] := by decide +kernel
theorem instr_834_external : externalFaults statuteIndex statuteIndexTree instr_834 = [("body:2", "Capital Issues (Continuance of Control) Act, 1947"), ("body:9C", "State Bank of Pakistan (Amendment) Act, 2021"), ("body:9C", "State Bank of Pakistan (Amendment) Act, 2021"), ("body:14", "State Bank of Pakistan (Amendment) Act, 2021"), ("body:17", "Pakistan (Monetary System and Reserve Bank) Order, 1947"), ("body:17G", "State Bank of Pakistan (Amendment) Act, 2021"), ("body:18", "State Bank of Pakistan (Amendment) Act, 2021"), ("body:23", "Pakistan (Monetary System and Reserve Bank) Order, 1947"), ("body:30", "Pakistan (Monetary System and Reserve Bank) Order, 1947"), ("body:37", "Companies Act, 1913"), ("body:46", "Evidence Act, 1872"), ("body:49", "Wealth Tax Act, 1963"), ("body:49", "Income Tax Ordinance, 1979"), ("body:55", "State Bank of Pakistan Ordinance, 1955"), ("body:55", "State Bank of Pakistan Ordinance, 1955")] := by decide +kernel
theorem instr_834_defrefs : defRefFaults instr_834 = [] := by decide +kernel
theorem instr_834_dup_secs : duplicateSectionKeys instr_834 = [] := by decide +kernel
def instr_834_dup_subs_expected_0 : List (String × String) := []
theorem instr_834_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_834_sections_0, [], [], [], []⟩ = instr_834_dup_subs_expected_0 := by decide +kernel
def instr_834_dup_subs_expected_1 : List (String × String) := []
theorem instr_834_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_834_sections_1, [], [], [], []⟩ = instr_834_dup_subs_expected_1 := by decide +kernel
def instr_834_dup_subs_expected_2 : List (String × String) := []
theorem instr_834_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_834_sections_2, [], [], [], []⟩ = instr_834_dup_subs_expected_2 := by decide +kernel
theorem instr_834_dup_subs : duplicateSubPaths instr_834 = instr_834_dup_subs_expected_0 ++ (instr_834_dup_subs_expected_1 ++ (instr_834_dup_subs_expected_2)) := ((splitDupSub instr_834_sections_0 (instr_834_sections_1 ++ (instr_834_sections_2))).trans (appEq instr_834_dup_subs_0 ((splitDupSub instr_834_sections_1 (instr_834_sections_2)).trans (appEq instr_834_dup_subs_1 instr_834_dup_subs_2))))
theorem instr_834_body_gaps : bodySectionGaps instr_834 = [] := by decide +kernel

-- ORD-LXVII-2001: State Bank of Pakistan (SBP) Banking Services Corporation Ordinance, 2001
def instr_835_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Act", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Bank", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Committee of Directors", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Governor", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Managing Director", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:seal", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:State Bank", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Transfer Date", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Transfer Order", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Transferred Employees", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Transferred Undertaking", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/e/i", .inForce⟩, ⟨"3/e/ii", .inForce⟩, ⟨"3/e/iii", .inForce⟩, ⟨"3/e/iv", .inForce⟩, ⟨"3/e/v", .inForce⟩, ⟨"3/e/vi", .inForce⟩, ⟨"3/e/vii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "24A", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_835_defs : List String :=
  ["Act", "Bank", "Board", "Chairman", "Committee of Directors", "Director", "Governor", "Managing Director", "regulations", "rules", "seal", "State Bank", "Transfer Date", "Transfer Order", "Transferred Employees", "Transferred Undertaking"]
def instr_835_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:2", "11", "", 10, 5, "body"⟩, ⟨"body:2", "9", "", 8, 7, "body"⟩, ⟨"body:2", "15", "1", 14, 0, "body"⟩, ⟨"body:2", "15", "1", 14, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:5", "5", "2", 4, 6, "body"⟩, ⟨"body:6", "15", "7", 14, 20, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:10", "9", "5", 8, 4, "body"⟩, ⟨"body:13", "13", "3", 12, 2, "body"⟩, ⟨"body:13", "13", "4", 12, 3, "body"⟩, ⟨"body:15", "5", "", 4, 11, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:18", "5", "", 4, 11, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:23", "23", "1", 22, 0, "body"⟩, ⟨"body:23", "23", "2", 22, 1, "body"⟩, ⟨"body:27", "27", "3", 27, 2, "body"⟩]
def instr_835_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXXIII-1956", 617), ("body:5", "ACT-XXXIII-1956", 617), ("body:10", "Companies Ordinance, 1984", 962), ("body:10", "ORD-LVII-1962", 726), ("body:13", "ORD-X-1961", 775), ("body:15", "ACT-VII-1947", 222), ("body:15", "ORD-LVII-1962", 726), ("body:15", "ACT-XVIII-1944", 471), ("body:15", "ACT-X-1920", 263), ("body:15", "ACT-II-1899", 26), ("body:18", "ORD-LVII-1962", 726), ("body:18", "ACT-VII-1947", 222), ("body:19", "ACT-VII-1947", 222), ("body:19", "ACT-VII-1947", 222), ("body:21", "PO-X-1984", 961), ("body:21", "ACT-V-1908", 165), ("body:21", "PO-X-1984", 961), ("body:22", "ACT-XLV-1860", 399), ("body:25", "Wealth Tax Act, 1963", 962), ("body:25", "Income Tax Ordinance, 1979", 962), ("body:29", "ORD-LVII-1962", 726)]
def instr_835_defRefs : List (String × String × Nat) :=
  []
def instr_835 : Instr :=
  { code := "ORD-LXVII-2001",
    title := "State Bank of Pakistan (SBP) Banking Services Corporation Ordinance, 2001",
    year := 2001,
    sections := instr_835_sections,
    defs := instr_835_defs,
    internalRefs := instr_835_internalRefs,
    externalRefs := instr_835_externalRefs,
    defRefs := instr_835_defRefs }
theorem instr_835_missing_sec : internalMissingSectionFaults instr_835 = [] := by decide +kernel
theorem instr_835_omitted_sec : internalOmittedSectionFaults instr_835 = [] := by decide +kernel
theorem instr_835_missing_sub : internalMissingSubFaults instr_835 = [] := by decide +kernel
theorem instr_835_omitted_sub : internalOmittedSubFaults instr_835 = [] := by decide +kernel
theorem instr_835_external : externalFaults statuteIndex statuteIndexTree instr_835 = [("body:10", "Companies Ordinance, 1984"), ("body:25", "Wealth Tax Act, 1963"), ("body:25", "Income Tax Ordinance, 1979")] := by decide +kernel
theorem instr_835_defrefs : defRefFaults instr_835 = [] := by decide +kernel
theorem instr_835_dup_secs : duplicateSectionKeys instr_835 = [] := by decide +kernel
theorem instr_835_dup_subs : duplicateSubPaths instr_835 = [] := by decide +kernel
theorem instr_835_body_gaps : bodySectionGaps instr_835 = [] := by decide +kernel

-- ORD-VI-1981: State Immunity Ordinance, 1981
def instr_836_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:Court", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/a/i", .inForce⟩, ⟨"4/a/ii", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/expl", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩]
def instr_836_defs : List String :=
  ["Court"]
def instr_836_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "14", "3", 13, 4, "body"⟩, ⟨"body:4", "4", "4", 3, 6, "body"⟩, ⟨"body:4", "4", "3/b", 3, 5, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "6", "3", 5, 6, "body"⟩, ⟨"body:6", "6", "4", 5, 7, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "2/a", 5, 3, "body"⟩, ⟨"body:6", "6", "2/b", 5, 4, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "2/c", 5, 5, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "7", "4/b", 6, 7, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:11", "5", "", 4, 8, "body"⟩, ⟨"body:11", "6", "", 5, 8, "body"⟩, ⟨"body:11", "11", "2/a", 10, 4, "body"⟩, ⟨"body:11", "11", "4", 10, 7, "body"⟩, ⟨"body:11", "11", "2", 10, 3, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:13", "13", "2", 12, 1, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:13", "13", "2", 12, 1, "body"⟩, ⟨"body:13", "13", "4", 12, 3, "body"⟩, ⟨"body:14", "14", "2", 13, 1, "body"⟩, ⟨"body:14", "14", "3", 13, 4, "body"⟩, ⟨"body:14", "14", "2/b", 13, 3, "body"⟩, ⟨"body:15", "14", "1", 13, 0, "body"⟩, ⟨"body:15", "14", "2", 13, 1, "body"⟩, ⟨"body:15", "14", "3", 13, 4, "body"⟩, ⟨"body:15", "14", "3", 13, 4, "body"⟩, ⟨"body:15", "13", "", 12, 7, "body"⟩, ⟨"body:15", "15", "2", 14, 4, "body"⟩, ⟨"body:15", "15", "5", 14, 9, "body"⟩, ⟨"body:15", "15", "2", 14, 4, "body"⟩, ⟨"body:15", "15", "3", 14, 7, "body"⟩, ⟨"body:17", "6", "", 5, 8, "body"⟩, ⟨"body:17", "12", "", 11, 2, "body"⟩, ⟨"body:18", "13", "1", 12, 0, "body"⟩, ⟨"body:18", "13", "5", 12, 4, "body"⟩]
def instr_836_externalRefs : List (String × String × Nat) :=
  [("body:17", "ACT-IX-1972", 113), ("body:19", "ACT-V-1908", 165), ("body:19", "ACT-V-1908", 165)]
def instr_836_defRefs : List (String × String × Nat) :=
  []
def instr_836 : Instr :=
  { code := "ORD-VI-1981",
    title := "State Immunity Ordinance, 1981",
    year := 1981,
    sections := instr_836_sections,
    defs := instr_836_defs,
    internalRefs := instr_836_internalRefs,
    externalRefs := instr_836_externalRefs,
    defRefs := instr_836_defRefs }
theorem instr_836_missing_sec : internalMissingSectionFaults instr_836 = [] := by decide +kernel
theorem instr_836_omitted_sec : internalOmittedSectionFaults instr_836 = [] := by decide +kernel
theorem instr_836_missing_sub : internalMissingSubFaults instr_836 = [] := by decide +kernel
theorem instr_836_omitted_sub : internalOmittedSubFaults instr_836 = [] := by decide +kernel
theorem instr_836_external : externalFaults statuteIndex statuteIndexTree instr_836 = [] := by decide +kernel
theorem instr_836_defrefs : defRefFaults instr_836 = [] := by decide +kernel
theorem instr_836_dup_secs : duplicateSectionKeys instr_836 = [] := by decide +kernel
theorem instr_836_dup_subs : duplicateSubPaths instr_836 = [] := by decide +kernel
theorem instr_836_body_gaps : bodySectionGaps instr_836 = [] := by decide +kernel

-- ACT-VII-2023: State-owned Enterprises (Governance and Operations) Act, 2023
def instr_837_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:articles", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:board", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:chief executive officer", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:controlled by the Government", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:commercial state-owned enterprise", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:company", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:director", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"g/ii", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:nominee director", .inForce⟩, ⟨"i", .inForce⟩, ⟨"i/ii", .inForce⟩, ⟨"i/i", .inForce⟩, ⟨"def:independent director", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:owned by the Federal Government", .inForce⟩, ⟨"j/i", .inForce⟩, ⟨"j/ii", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:public service obligation", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:public service obligation agreement", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:state-owned enterprise", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:statutory state-owned enterprise", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .omitted⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/a/i", .inForce⟩, ⟨"3/a/ii", .inForce⟩, ⟨"3/a/iii", .inForce⟩, ⟨"3/a/iv", .inForce⟩, ⟨"3/a/v", .inForce⟩, ⟨"3/a/vi", .inForce⟩, ⟨"3/a/vii", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩, ⟨"3/b/iii", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/c/i", .inForce⟩, ⟨"3/c/ii", .inForce⟩, ⟨"3/c/iii", .inForce⟩, ⟨"3/c/iv", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .omitted⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/d/i", .inForce⟩, ⟨"2/d/ii", .inForce⟩, ⟨"2/d/iii", .inForce⟩, ⟨"2/d/iv", .inForce⟩, ⟨"2/d/v", .inForce⟩, ⟨"2/d/v", .inForce⟩, ⟨"2/d/vi", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩]
def instr_837_sections_1 : List Section :=
  [⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"sch2", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch2", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch2", "3", .inForce, []⟩,
   ⟨"sch2", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch2", "5", .inForce, []⟩,
   ⟨"sch2", "6", .inForce, []⟩,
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
   ⟨"sch3", "11", .inForce, []⟩,
   ⟨"sch3", "12", .inForce, []⟩,
   ⟨"sch3", "13", .inForce, []⟩,
   ⟨"sch3", "14", .inForce, []⟩,
   ⟨"sch5", "1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"sch5", "2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩]⟩,
   ⟨"sch5", "3", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"sch5", "4", .inForce, []⟩,
   ⟨"sch5", "5", .inForce, []⟩,
   ⟨"sch5", "6", .inForce, []⟩,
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
   ⟨"sch6", "12", .inForce, []⟩,
   ⟨"sch6", "13", .inForce, []⟩,
   ⟨"sch6", "14", .inForce, []⟩]
def instr_837_sections : List Section :=
  instr_837_sections_0 ++ (instr_837_sections_1)
def instr_837_defs : List String :=
  ["articles", "board", "chief executive officer", "controlled by the Government", "commercial state-owned enterprise", "company", "director", "nominee director", "independent director", "owned by the Federal Government", "prescribed", "public service obligation", "public service obligation agreement", "Schedule", "state-owned enterprise", "statutory state-owned enterprise"]
def instr_837_internalRefs : List InternalRef :=
  [⟨"body:2", "11", "", 10, 10, "body"⟩, ⟨"body:2", "2", "", 1, 46, "body"⟩, ⟨"body:3", "3", "2", 2, 4, "body"⟩, ⟨"body:4", "29", "", 28, 5, "body"⟩, ⟨"body:4", "10", "", 9, 17, "body"⟩, ⟨"body:4", "3", "1/c", 2, 3, "body"⟩, ⟨"body:4", "8", "", 7, 5, "body"⟩, ⟨"body:4", "18", "", 17, 3, "body"⟩, ⟨"body:4", "20", "", 19, 0, "body"⟩, ⟨"body:4", "21", "", 20, 9, "body"⟩, ⟨"body:4", "24", "", 23, 9, "body"⟩, ⟨"body:4", "28", "", 27, 5, "body"⟩, ⟨"body:4", "32", "", 31, 4, "body"⟩, ⟨"body:4", "31", "", 30, 19, "body"⟩, ⟨"body:4", "31", "2", 30, 5, "body"⟩, ⟨"body:4", "31", "3", 30, 17, "body"⟩, ⟨"body:4", "34", "", 33, 9, "body"⟩, ⟨"body:4", "33", "1", 32, 0, "body"⟩, ⟨"body:4", "7", "", 6, 10, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:10", "10", "2/c", 9, 8, "body"⟩, ⟨"body:10", "10", "2/d", 9, 9, "body"⟩, ⟨"body:10", "10", "2/a", 9, 6, "body"⟩, ⟨"body:10", "10", "2/b", 9, 7, "body"⟩, ⟨"body:13", "10", "2/d", 9, 9, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:26", "26", "2", 25, 1, "body"⟩, ⟨"body:27", "27", "1", 26, 0, "body"⟩, ⟨"body:31", "32", "", 31, 4, "body"⟩, ⟨"body:31", "31", "2", 30, 5, "body"⟩, ⟨"body:32", "32", "2", 31, 2, "body"⟩, ⟨"body:36", "36", "1", 35, 0, "body"⟩]
def instr_837_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XIX-2017", 374), ("body:2", "ACT-XIX-2017", 374), ("body:2", "ACT-XIX-2017", 374), ("body:3", "ACT-XIX-2017", 374), ("body:10", "ACT-XIX-2017", 374), ("body:13", "ACT-XIX-2017", 374), ("body:17", "ORD-XXII-2002", 873), ("body:17", "ORD-XXII-2002", 873)]
def instr_837_defRefs : List (String × String × Nat) :=
  []
def instr_837 : Instr :=
  { code := "ACT-VII-2023",
    title := "State-owned Enterprises (Governance and Operations) Act, 2023",
    year := 2023,
    sections := instr_837_sections,
    defs := instr_837_defs,
    internalRefs := instr_837_internalRefs,
    externalRefs := instr_837_externalRefs,
    defRefs := instr_837_defRefs }
theorem instr_837_missing_sec : internalMissingSectionFaults instr_837 = [] := by decide +kernel
theorem instr_837_omitted_sec : internalOmittedSectionFaults instr_837 = [] := by decide +kernel
theorem instr_837_missing_sub : internalMissingSubFaults instr_837 = [] := by decide +kernel
theorem instr_837_omitted_sub : internalOmittedSubFaults instr_837 = [] := by decide +kernel
theorem instr_837_external : externalFaults statuteIndex statuteIndexTree instr_837 = [] := by decide +kernel
theorem instr_837_defrefs : defRefFaults instr_837 = [] := by decide +kernel
theorem instr_837_dup_secs : duplicateSectionKeys instr_837 = [] := by decide +kernel
def instr_837_dup_subs_expected_0 : List (String × String) := [("body:13", "2/d/v")]
theorem instr_837_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_837_sections_0, [], [], [], []⟩ = instr_837_dup_subs_expected_0 := by decide +kernel
def instr_837_dup_subs_expected_1 : List (String × String) := []
theorem instr_837_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_837_sections_1, [], [], [], []⟩ = instr_837_dup_subs_expected_1 := by decide +kernel
theorem instr_837_dup_subs : duplicateSubPaths instr_837 = instr_837_dup_subs_expected_0 ++ (instr_837_dup_subs_expected_1) := ((splitDupSub instr_837_sections_0 (instr_837_sections_1)).trans (appEq instr_837_dup_subs_0 instr_837_dup_subs_1))
theorem instr_837_body_gaps : bodySectionGaps instr_837 = [] := by decide +kernel

-- ACT-XV-2012: Stock Exchange (Corporatisation, Demutualization and Integration) Act, 2012
def instr_838_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:assets", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"def:blocked account", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"def:CDC", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"def:Companies Ordinance", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"def:Connected Person", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"def:corporatisation", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"def:date of corporatisation", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"def:date of demutualization", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"def:demutualization", .inForce⟩, ⟨"1/xii", .inForce⟩, ⟨"def:financial institution", .inForce⟩, ⟨"1/xiii", .inForce⟩, ⟨"def:first directors", .inForce⟩, ⟨"1/xiv", .inForce⟩, ⟨"def:initial shareholders", .inForce⟩, ⟨"1/xv", .inForce⟩, ⟨"def:integration", .inForce⟩, ⟨"1/xvi", .inForce⟩, ⟨"def:liabilities", .inForce⟩, ⟨"1/xvii", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"1/xviii", .inForce⟩, ⟨"def:prescribe or prescribed", .inForce⟩, ⟨"1/xix", .inForce⟩, ⟨"def:scheme of integration", .inForce⟩, ⟨"1/xx", .inForce⟩, ⟨"def:Securities Ordinance", .inForce⟩, ⟨"1/xxi", .inForce⟩, ⟨"def:security", .inForce⟩, ⟨"1/xxii", .inForce⟩, ⟨"def:shareholders", .inForce⟩, ⟨"1/xxiii", .inForce⟩, ⟨"def:stakeholders", .inForce⟩, ⟨"1/xxiv", .inForce⟩, ⟨"def:stock exchange", .inForce⟩, ⟨"1/xxv", .inForce⟩, ⟨"def:strategic investor", .inForce⟩, ⟨"1/xxvi", .inForce⟩, ⟨"def:substantial shareholder", .inForce⟩, ⟨"1/xxvii", .inForce⟩, ⟨"def:trading right entitlement certificate or TRE certificate", .inForce⟩, ⟨"1/xxviii", .inForce⟩, ⟨"def:trading right entitlement certificate holder or TRE certificate holder", .inForce⟩, ⟨"1/xxix", .inForce⟩, ⟨"def:undertaking", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩, ⟨"8/expl", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/prov", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩]
def instr_838_defs : List String :=
  ["assets", "blocked account", "CDC", "Commission", "Committee", "Companies Ordinance", "Connected Person", "corporatisation", "date of corporatisation", "date of demutualization", "demutualization", "financial institution", "first directors", "initial shareholders", "integration", "liabilities", "member", "prescribe or prescribed", "scheme of integration", "Securities Ordinance", "security", "shareholders", "stakeholders", "stock exchange", "strategic investor", "substantial shareholder", "trading right entitlement certificate or TRE certificate", "trading right entitlement certificate holder or TRE certificate holder", "undertaking"]
def instr_838_internalRefs : List InternalRef :=
  [⟨"body:2", "5", "1/c", 4, 4, "body"⟩, ⟨"body:2", "3", "", 2, 7, "body"⟩, ⟨"body:2", "6", "", 5, 2, "body"⟩, ⟨"body:2", "12", "", 11, 13, "body"⟩, ⟨"body:2", "5", "", 4, 12, "body"⟩, ⟨"body:2", "16", "", 15, 16, "body"⟩, ⟨"body:3", "4", "", 3, 25, "body"⟩, ⟨"body:4", "12", "", 11, 13, "body"⟩, ⟨"body:4", "4", "1/b", 3, 3, "body"⟩, ⟨"body:4", "4", "1/c", 3, 4, "body"⟩, ⟨"body:4", "4", "1/d", 3, 5, "body"⟩, ⟨"body:4", "4", "1/e", 3, 6, "body"⟩, ⟨"body:4", "4", "1/f", 3, 7, "body"⟩, ⟨"body:4", "4", "1/g", 3, 8, "body"⟩, ⟨"body:4", "4", "1/h", 3, 9, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "4", 3, 20, "body"⟩, ⟨"body:4", "4", "2", 3, 10, "body"⟩, ⟨"body:4", "4", "2", 3, 10, "body"⟩, ⟨"body:4", "4", "1/a", 3, 1, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "1/a", 3, 1, "body"⟩, ⟨"body:4", "4", "1/b", 3, 3, "body"⟩, ⟨"body:5", "4", "2", 3, 10, "body"⟩, ⟨"body:5", "4", "6", 3, 23, "body"⟩, ⟨"body:5", "12", "", 11, 13, "body"⟩, ⟨"body:5", "5", "1/c", 4, 4, "body"⟩, ⟨"body:6", "5", "3", 4, 8, "body"⟩, ⟨"body:8", "6", "", 5, 2, "body"⟩, ⟨"body:9", "12", "", 11, 13, "body"⟩, ⟨"body:9", "12", "", 11, 13, "body"⟩, ⟨"body:12", "12", "", 11, 13, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:12", "12", "2", 11, 5, "body"⟩, ⟨"body:12", "12", "3", 11, 6, "body"⟩, ⟨"body:12", "12", "4", 11, 7, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:13", "12", "", 11, 13, "body"⟩, ⟨"body:13", "12", "", 11, 13, "body"⟩, ⟨"body:13", "12", "", 11, 13, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:13", "13", "2", 12, 1, "body"⟩, ⟨"body:13", "13", "3", 12, 5, "body"⟩, ⟨"body:14", "12", "", 11, 13, "body"⟩, ⟨"body:14", "14", "2", 13, 2, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "2", 13, 2, "body"⟩, ⟨"body:15", "15", "4", 14, 3, "body"⟩, ⟨"body:16", "5", "", 4, 12, "body"⟩, ⟨"body:16", "5", "", 4, 12, "body"⟩, ⟨"body:16", "16", "2", 15, 2, "body"⟩, ⟨"body:16", "16", "4", 15, 5, "body"⟩, ⟨"body:16", "16", "5", 15, 6, "body"⟩, ⟨"body:16", "16", "2", 15, 2, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:18", "17", "", 16, 3, "body"⟩, ⟨"body:18", "18", "3", 17, 2, "body"⟩, ⟨"body:19", "19", "2", 18, 1, "body"⟩]
def instr_838_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLII-1997", 389), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Securities and Exchange Ordinance, 1969", 962), ("body:13", "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002", 962), ("body:16", "Companies Ordinance, 1984", 962), ("body:26", "ACT-XLII-1997", 389)]
def instr_838_defRefs : List (String × String × Nat) :=
  []
def instr_838 : Instr :=
  { code := "ACT-XV-2012",
    title := "Stock Exchange (Corporatisation, Demutualization and Integration) Act, 2012",
    year := 2012,
    sections := instr_838_sections,
    defs := instr_838_defs,
    internalRefs := instr_838_internalRefs,
    externalRefs := instr_838_externalRefs,
    defRefs := instr_838_defRefs }
theorem instr_838_missing_sec : internalMissingSectionFaults instr_838 = [] := by decide +kernel
theorem instr_838_omitted_sec : internalOmittedSectionFaults instr_838 = [] := by decide +kernel
theorem instr_838_missing_sub : internalMissingSubFaults instr_838 = [] := by decide +kernel
theorem instr_838_omitted_sub : internalOmittedSubFaults instr_838 = [] := by decide +kernel
theorem instr_838_external : externalFaults statuteIndex statuteIndexTree instr_838 = [("body:2", "Companies Ordinance, 1984"), ("body:2", "Securities and Exchange Ordinance, 1969"), ("body:13", "Listed Companies (Substantial Acquisition of Voting Shares and Takeovers) Ordinance, 2002"), ("body:16", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_838_defrefs : defRefFaults instr_838 = [] := by decide +kernel
theorem instr_838_dup_secs : duplicateSectionKeys instr_838 = [] := by decide +kernel
theorem instr_838_dup_subs : duplicateSubPaths instr_838 = [] := by decide +kernel
theorem instr_838_body_gaps : bodySectionGaps instr_838 = [] := by decide +kernel

-- ACT-XXXIX-1925: Succession Act, 1925
def instr_839_sections_0 : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:administrator", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:codicil", .inForce⟩, ⟨"bb", .inForce⟩, ⟨"def:District Judge", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:executor", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Pakistan Christian", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:minor", .inForce⟩, ⟨"def:minority", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:probate", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Province", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:will", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"expl", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "33A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/a/i", .inForce⟩, ⟨"5/a/ii", .inForce⟩, ⟨"5/a/iii", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, [⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"expl", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, []⟩,
   ⟨"body", "63", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, []⟩,
   ⟨"body", "69", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, []⟩,
   ⟨"body", "75", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, []⟩,
   ⟨"body", "78", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "79", .inForce, [⟨"expl", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "81", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩]
def instr_839_sections_1 : List Section :=
  [⟨"body", "82", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, []⟩,
   ⟨"body", "85", .inForce, []⟩,
   ⟨"body", "86", .inForce, []⟩,
   ⟨"body", "87", .inForce, []⟩,
   ⟨"body", "88", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "89", .inForce, []⟩,
   ⟨"body", "90", .inForce, []⟩,
   ⟨"body", "91", .inForce, []⟩,
   ⟨"body", "92", .inForce, []⟩,
   ⟨"body", "93", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"body", "94", .inForce, []⟩,
   ⟨"body", "95", .inForce, []⟩,
   ⟨"body", "96", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩]⟩,
   ⟨"body", "97", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "98", .inForce, []⟩,
   ⟨"body", "99", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "100", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩]⟩,
   ⟨"body", "101", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩, ⟨"d/iv", .inForce⟩, ⟨"d/v", .inForce⟩, ⟨"d/vi", .inForce⟩, ⟨"d/vii", .inForce⟩, ⟨"d/viii", .inForce⟩, ⟨"d/ix", .inForce⟩]⟩,
   ⟨"body", "102", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "103", .inForce, []⟩,
   ⟨"body", "104", .inForce, []⟩,
   ⟨"body", "105", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩]⟩,
   ⟨"body", "106", .inForce, []⟩,
   ⟨"body", "107", .inForce, []⟩,
   ⟨"body", "108", .inForce, []⟩,
   ⟨"body", "109", .inForce, []⟩,
   ⟨"body", "110", .inForce, []⟩,
   ⟨"body", "111", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩]⟩,
   ⟨"body", "112", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"body", "113", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"body", "114", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"body", "115", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "116", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "117", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩]⟩,
   ⟨"body", "118", .inForce, []⟩,
   ⟨"body", "119", .inForce, [⟨"expl", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"body", "120", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"3/vi", .inForce⟩, ⟨"3/vii", .inForce⟩, ⟨"3/viii", .inForce⟩, ⟨"3/ix", .inForce⟩, ⟨"3/x", .inForce⟩, ⟨"3/xi", .inForce⟩, ⟨"3/xii", .inForce⟩, ⟨"3/xiii", .inForce⟩]⟩,
   ⟨"body", "121", .inForce, []⟩,
   ⟨"body", "122", .inForce, []⟩,
   ⟨"body", "123", .inForce, []⟩,
   ⟨"body", "124", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"body", "125", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"body", "126", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "127", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "128", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩]⟩,
   ⟨"body", "129", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "130", .inForce, []⟩,
   ⟨"body", "131", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩]⟩,
   ⟨"body", "132", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "133", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "134", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"body", "135", .inForce, []⟩,
   ⟨"body", "136", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "137", .inForce, []⟩,
   ⟨"body", "138", .inForce, []⟩,
   ⟨"body", "139", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "140", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "141", .inForce, []⟩,
   ⟨"body", "142", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩]⟩,
   ⟨"body", "143", .inForce, []⟩,
   ⟨"body", "144", .inForce, []⟩,
   ⟨"body", "145", .inForce, []⟩,
   ⟨"body", "146", .inForce, []⟩,
   ⟨"body", "147", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "148", .inForce, []⟩,
   ⟨"body", "149", .inForce, []⟩,
   ⟨"body", "150", .inForce, [⟨"expl", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "151", .inForce, []⟩,
   ⟨"body", "152", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "153", .inForce, []⟩]
def instr_839_sections_2 : List Section :=
  [⟨"body", "154", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "155", .inForce, []⟩,
   ⟨"body", "156", .inForce, []⟩,
   ⟨"body", "157", .inForce, []⟩,
   ⟨"body", "158", .inForce, []⟩,
   ⟨"body", "159", .inForce, []⟩,
   ⟨"body", "160", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "161", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "162", .inForce, []⟩,
   ⟨"body", "163", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "164", .inForce, []⟩,
   ⟨"body", "165", .inForce, []⟩,
   ⟨"body", "166", .inForce, []⟩,
   ⟨"body", "167", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩]⟩,
   ⟨"body", "168", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "169", .inForce, []⟩,
   ⟨"body", "170", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"body", "171", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "172", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "173", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "174", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "175", .inForce, []⟩,
   ⟨"body", "176", .inForce, []⟩,
   ⟨"body", "177", .inForce, []⟩,
   ⟨"body", "178", .inForce, []⟩,
   ⟨"body", "179", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "180", .inForce, []⟩,
   ⟨"body", "181", .inForce, []⟩,
   ⟨"body", "182", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"body", "183", .inForce, []⟩,
   ⟨"body", "184", .inForce, []⟩,
   ⟨"body", "185", .inForce, []⟩,
   ⟨"body", "186", .inForce, []⟩,
   ⟨"body", "187", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "188", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "189", .inForce, []⟩,
   ⟨"body", "190", .inForce, []⟩,
   ⟨"body", "191", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩]⟩,
   ⟨"body", "192", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "193", .inForce, []⟩,
   ⟨"body", "194", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "195", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "196", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "197", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "198", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "199", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "200", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "201", .inForce, []⟩,
   ⟨"body", "202", .inForce, []⟩,
   ⟨"body", "203", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "204", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "205", .inForce, []⟩,
   ⟨"body", "206", .inForce, []⟩,
   ⟨"body", "207", .inForce, []⟩,
   ⟨"body", "208", .inForce, []⟩,
   ⟨"body", "209", .inForce, []⟩,
   ⟨"body", "210", .inForce, []⟩,
   ⟨"body", "211", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "212", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "213", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "214", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "215", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "216", .inForce, []⟩,
   ⟨"body", "217", .inForce, []⟩,
   ⟨"body", "218", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "219", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "220", .inForce, []⟩,
   ⟨"body", "221", .inForce, []⟩,
   ⟨"body", "222", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩]⟩,
   ⟨"body", "223", .inForce, []⟩,
   ⟨"body", "224", .inForce, []⟩,
   ⟨"body", "225", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "226", .inForce, []⟩,
   ⟨"body", "227", .inForce, []⟩,
   ⟨"body", "228", .inForce, []⟩,
   ⟨"body", "229", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "230", .inForce, []⟩,
   ⟨"body", "231", .inForce, []⟩,
   ⟨"body", "232", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "233", .inForce, []⟩,
   ⟨"body", "234", .inForce, []⟩,
   ⟨"body", "235", .inForce, []⟩,
   ⟨"body", "236", .inForce, []⟩,
   ⟨"body", "237", .inForce, []⟩,
   ⟨"body", "238", .inForce, []⟩,
   ⟨"body", "239", .inForce, []⟩,
   ⟨"body", "240", .inForce, []⟩,
   ⟨"body", "241", .inForce, []⟩,
   ⟨"body", "242", .inForce, []⟩,
   ⟨"body", "243", .inForce, []⟩,
   ⟨"body", "244", .inForce, []⟩,
   ⟨"body", "245", .inForce, []⟩,
   ⟨"body", "246", .inForce, []⟩,
   ⟨"body", "247", .inForce, []⟩,
   ⟨"body", "248", .inForce, []⟩,
   ⟨"body", "249", .inForce, []⟩,
   ⟨"body", "250", .inForce, []⟩,
   ⟨"body", "251", .inForce, []⟩,
   ⟨"body", "252", .inForce, []⟩,
   ⟨"body", "253", .inForce, []⟩,
   ⟨"body", "254", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "255", .inForce, []⟩,
   ⟨"body", "256", .inForce, []⟩,
   ⟨"body", "257", .inForce, []⟩,
   ⟨"body", "258", .inForce, []⟩,
   ⟨"body", "259", .inForce, []⟩,
   ⟨"body", "260", .inForce, []⟩,
   ⟨"body", "261", .inForce, []⟩,
   ⟨"body", "262", .inForce, []⟩,
   ⟨"body", "263", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"e/iii", .inForce⟩, ⟨"e/iv", .inForce⟩, ⟨"e/v", .inForce⟩, ⟨"e/vi", .inForce⟩, ⟨"e/vii", .inForce⟩, ⟨"e/viii", .inForce⟩]⟩,
   ⟨"body", "264", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "265", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "266", .inForce, []⟩,
   ⟨"body", "267", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "268", .inForce, []⟩,
   ⟨"body", "269", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "270", .inForce, []⟩]
def instr_839_sections_3 : List Section :=
  [⟨"body", "271", .inForce, []⟩,
   ⟨"body", "272", .inForce, []⟩,
   ⟨"body", "273", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "274", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "275", .inForce, []⟩,
   ⟨"body", "276", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "277", .inForce, []⟩,
   ⟨"body", "278", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "279", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "280", .inForce, []⟩,
   ⟨"body", "281", .inForce, []⟩,
   ⟨"body", "282", .inForce, []⟩,
   ⟨"body", "283", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "284", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "285", .inForce, []⟩,
   ⟨"body", "286", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "287", .inForce, []⟩,
   ⟨"body", "288", .inForce, []⟩,
   ⟨"body", "289", .inForce, []⟩,
   ⟨"body", "290", .inForce, []⟩,
   ⟨"body", "291", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "292", .inForce, []⟩,
   ⟨"body", "293", .inForce, []⟩,
   ⟨"body", "294", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "295", .inForce, []⟩,
   ⟨"body", "296", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "297", .inForce, []⟩,
   ⟨"body", "298", .inForce, []⟩,
   ⟨"body", "299", .inForce, []⟩,
   ⟨"body", "300", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "301", .inForce, []⟩,
   ⟨"body", "302", .inForce, []⟩,
   ⟨"body", "303", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩]⟩,
   ⟨"body", "304", .inForce, []⟩,
   ⟨"body", "305", .inForce, []⟩,
   ⟨"body", "306", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "307", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/ii/a", .inForce⟩, ⟨"2/ii/b", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "308", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "309", .inForce, []⟩,
   ⟨"body", "310", .inForce, []⟩,
   ⟨"body", "311", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"body", "312", .inForce, []⟩,
   ⟨"body", "313", .inForce, []⟩,
   ⟨"body", "314", .inForce, []⟩,
   ⟨"body", "315", .inForce, []⟩,
   ⟨"body", "316", .inForce, []⟩,
   ⟨"body", "317", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "318", .inForce, []⟩,
   ⟨"body", "319", .inForce, []⟩,
   ⟨"body", "320", .inForce, []⟩,
   ⟨"body", "321", .inForce, []⟩,
   ⟨"body", "322", .inForce, []⟩,
   ⟨"body", "323", .inForce, []⟩,
   ⟨"body", "324", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "325", .inForce, []⟩,
   ⟨"body", "326", .inForce, []⟩,
   ⟨"body", "327", .inForce, []⟩,
   ⟨"body", "328", .inForce, []⟩,
   ⟨"body", "329", .inForce, []⟩,
   ⟨"body", "330", .inForce, []⟩,
   ⟨"body", "331", .inForce, []⟩,
   ⟨"body", "332", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "333", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩]⟩,
   ⟨"body", "334", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "335", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "336", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "337", .inForce, []⟩,
   ⟨"body", "338", .inForce, []⟩,
   ⟨"body", "339", .inForce, []⟩,
   ⟨"body", "340", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "341", .inForce, []⟩,
   ⟨"body", "342", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "343", .inForce, []⟩,
   ⟨"body", "344", .inForce, []⟩,
   ⟨"body", "345", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "346", .inForce, []⟩,
   ⟨"body", "347", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "348", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "349", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "350", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "351", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "352", .inForce, []⟩,
   ⟨"body", "353", .inForce, []⟩,
   ⟨"body", "354", .inForce, []⟩,
   ⟨"body", "355", .inForce, []⟩,
   ⟨"body", "356", .inForce, []⟩,
   ⟨"body", "357", .inForce, []⟩,
   ⟨"body", "358", .inForce, []⟩,
   ⟨"body", "359", .inForce, []⟩,
   ⟨"body", "360", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "361", .inForce, []⟩,
   ⟨"body", "362", .inForce, []⟩,
   ⟨"body", "363", .inForce, []⟩,
   ⟨"body", "364", .inForce, []⟩,
   ⟨"body", "365", .inForce, []⟩,
   ⟨"body", "366", .inForce, []⟩,
   ⟨"body", "367", .inForce, []⟩,
   ⟨"body", "368", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "369", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "370", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "371", .inForce, []⟩,
   ⟨"body", "372", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "373", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_839_sections_4 : List Section :=
  [⟨"body", "374", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "375", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "376", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "377", .inForce, []⟩,
   ⟨"body", "378", .inForce, []⟩,
   ⟨"body", "379", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "380", .inForce, []⟩,
   ⟨"body", "381", .inForce, []⟩,
   ⟨"body", "382", .inForce, []⟩,
   ⟨"body", "383", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "384", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "385", .inForce, []⟩,
   ⟨"body", "386", .inForce, []⟩,
   ⟨"body", "387", .inForce, []⟩,
   ⟨"body", "388", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "389", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "390", .inForce, []⟩,
   ⟨"body", "391", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"body", "392", .repealed, []⟩,
   ⟨"sch2", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch2", "partI/1", .inForce, []⟩,
   ⟨"sch2", "partI/2", .inForce, []⟩,
   ⟨"sch2", "partI/3", .inForce, []⟩,
   ⟨"sch2", "partI/4", .inForce, []⟩,
   ⟨"sch2", "partI/5", .inForce, []⟩,
   ⟨"sch2", "partI/6", .inForce, []⟩,
   ⟨"sch2", "partII", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩]⟩,
   ⟨"sch2", "partII/1", .inForce, []⟩,
   ⟨"sch2", "partII/2", .inForce, []⟩,
   ⟨"sch2", "partII/3", .inForce, []⟩,
   ⟨"sch2", "partII/4", .inForce, []⟩,
   ⟨"sch2", "partII/5", .inForce, []⟩,
   ⟨"sch2", "partII/6", .inForce, []⟩,
   ⟨"sch2", "partII/7", .inForce, []⟩,
   ⟨"sch2", "partII/8", .inForce, []⟩,
   ⟨"sch2", "partII/9", .inForce, []⟩,
   ⟨"sch2", "partII/10", .inForce, []⟩,
   ⟨"sch2", "partII/11", .inForce, []⟩,
   ⟨"sch2", "partII/12", .inForce, []⟩,
   ⟨"sch2", "partII/13", .inForce, []⟩,
   ⟨"sch2", "partII/14", .inForce, []⟩,
   ⟨"sch2", "partII/15", .inForce, []⟩,
   ⟨"sch2", "partII/16", .inForce, []⟩,
   ⟨"sch2", "partII/17", .inForce, []⟩,
   ⟨"sch2", "partII/18", .inForce, []⟩,
   ⟨"sch3", "117", .inForce, []⟩,
   ⟨"sch3", "1", .inForce, []⟩,
   ⟨"sch3", "2", .inForce, []⟩,
   ⟨"sch3", "3", .inForce, []⟩,
   ⟨"sch3", "4", .inForce, []⟩,
   ⟨"sch3", "5", .inForce, []⟩]
def instr_839_sections : List Section :=
  instr_839_sections_0 ++ (instr_839_sections_1 ++ (instr_839_sections_2 ++ (instr_839_sections_3 ++ (instr_839_sections_4))))
def instr_839_defs : List String :=
  ["administrator", "codicil", "District Judge", "executor", "Pakistan Christian", "minor", "minority", "probate", "Province", "will"]
def instr_839_internalRefs : List InternalRef :=
  [⟨"body:3", "5", "", 4, 4, "body"⟩, ⟨"body:3", "49", "", 49, 0, "body"⟩, ⟨"body:3", "58", "", 58, 2, "body"⟩, ⟨"body:3", "191", "", 191, 6, "body"⟩, ⟨"body:3", "212", "", 212, 2, "body"⟩, ⟨"body:3", "213", "", 213, 2, "body"⟩, ⟨"body:3", "215", "", 215, 3, "body"⟩, ⟨"body:3", "369", "", 369, 2, "body"⟩, ⟨"body:22", "21", "", 20, 0, "body"⟩, ⟨"body:29", "29", "1", 28, 0, "body"⟩, ⟨"body:33", "33A", "", 33, 10, "body"⟩, ⟨"body:33A", "33", "", 32, 3, "body"⟩, ⟨"body:36", "37", "", 37, 0, "body"⟩, ⟨"body:36", "40", "", 40, 6, "body"⟩, ⟨"body:41", "42", "", 42, 0, "body"⟩, ⟨"body:41", "48", "", 48, 4, "body"⟩, ⟨"body:51", "51", "2", 51, 3, "body"⟩, ⟨"body:53", "53", "a", 53, 0, "body"⟩, ⟨"body:53", "53", "b", 53, 2, "body"⟩, ⟨"body:53", "53", "c", 53, 3, "body"⟩, ⟨"body:54", "54", "a", 54, 0, "body"⟩, ⟨"body:54", "54", "b", 54, 1, "body"⟩, ⟨"body:54", "54", "c", 54, 2, "body"⟩, ⟨"body:54", "54", "d", 54, 3, "body"⟩, ⟨"body:57", "57", "a", 57, 2, "body"⟩, ⟨"body:57", "57", "b", 57, 2, "body"⟩, ⟨"body:58", "57", "", 57, 2, "body"⟩, ⟨"body:58", "58", "1", 58, 0, "body"⟩, ⟨"body:65", "66", "", 66, 10, "body"⟩, ⟨"body:79", "78", "", 78, 2, "body"⟩, ⟨"body:81", "89", "", 89, 0, "body"⟩, ⟨"body:87", "118", "", 118, 0, "body"⟩, ⟨"body:101", "101", "a", 101, 0, "body"⟩, ⟨"body:101", "101", "b", 101, 1, "body"⟩, ⟨"body:101", "101", "c", 101, 2, "body"⟩, ⟨"body:101", "101", "d", 101, 3, "body"⟩, ⟨"body:103", "118", "", 118, 0, "body"⟩, ⟨"body:115", "113", "", 113, 4, "body"⟩, ⟨"body:115", "114", "", 114, 4, "body"⟩, ⟨"body:116", "113", "", 113, 4, "body"⟩, ⟨"body:116", "114", "", 114, 4, "body"⟩, ⟨"body:116", "114", "", 114, 4, "body"⟩, ⟨"body:116", "114", "", 114, 4, "body"⟩, ⟨"body:131", "120", "", 120, 16, "body"⟩, ⟨"body:131", "121", "", 121, 0, "body"⟩, ⟨"body:131", "122", "", 122, 0, "body"⟩, ⟨"body:131", "123", "", 123, 0, "body"⟩, ⟨"body:131", "124", "", 124, 5, "body"⟩, ⟨"body:131", "125", "", 125, 4, "body"⟩, ⟨"body:131", "126", "", 126, 2, "body"⟩, ⟨"body:131", "127", "", 127, 2, "body"⟩, ⟨"body:131", "129", "", 129, 2, "body"⟩, ⟨"body:131", "130", "", 130, 0, "body"⟩, ⟨"body:132", "131", "", 131, 7, "body"⟩, ⟨"body:133", "105", "", 105, 8, "body"⟩, ⟨"body:135", "120", "", 120, 16, "body"⟩, ⟨"body:181", "180", "", 180, 0, "body"⟩, ⟨"body:182", "180", "", 180, 0, "body"⟩, ⟨"body:182", "181", "", 181, 0, "body"⟩, ⟨"body:186", "180", "", 180, 0, "body"⟩, ⟨"body:186", "185", "", 185, 0, "body"⟩, ⟨"body:213", "57", "a", 57, 2, "body"⟩, ⟨"body:213", "57", "b", 57, 2, "body"⟩, ⟨"body:213", "213", "1", 213, 0, "body"⟩, ⟨"body:214", "214", "1", 214, 0, "body"⟩, ⟨"body:219", "218", "", 218, 3, "body"⟩, ⟨"body:242", "241", "", 241, 0, "body"⟩, ⟨"body:243", "241", "", 241, 0, "body"⟩, ⟨"body:264", "57", "", 57, 2, "body"⟩, ⟨"body:274", "273", "", 273, 3, "body"⟩, ⟨"body:274", "276", "", 276, 10, "body"⟩, ⟨"body:274", "278", "", 278, 8, "body"⟩, ⟨"body:274", "274", "1", 274, 0, "body"⟩, ⟨"body:274", "274", "1", 274, 0, "body"⟩, ⟨"body:276", "237", "", 237, 0, "body"⟩, ⟨"body:276", "238", "", 238, 0, "body"⟩, ⟨"body:276", "239", "", 239, 0, "body"⟩, ⟨"body:279", "273", "", 273, 3, "body"⟩, ⟨"body:279", "276", "", 276, 10, "body"⟩, ⟨"body:279", "278", "", 278, 8, "body"⟩, ⟨"body:279", "273", "", 273, 3, "body"⟩, ⟨"body:291", "241", "", 241, 0, "body"⟩, ⟨"body:291", "241", "", 241, 0, "body"⟩, ⟨"body:291", "291", "1", 291, 0, "body"⟩, ⟨"body:298", "57", "", 57, 2, "body"⟩, ⟨"body:300", "57", "", 57, 2, "body"⟩, ⟨"body:307", "211", "", 211, 2, "body"⟩, ⟨"body:307", "211", "", 211, 2, "body"⟩, ⟨"body:307", "307", "2", 307, 3, "body"⟩, ⟨"body:307", "307", "1", 307, 0, "body"⟩, ⟨"body:307", "307", "2/i", 307, 4, "body"⟩, ⟨"body:307", "307", "2/ii", 307, 5, "body"⟩, ⟨"body:307", "307", "1", 307, 0, "body"⟩, ⟨"body:307", "307", "2/i", 307, 4, "body"⟩, ⟨"body:307", "307", "2/iii", 307, 8, "body"⟩, ⟨"body:307", "307", "1", 307, 0, "body"⟩, ⟨"body:307", "307", "2/ii", 307, 5, "body"⟩, ⟨"body:307", "307", "2/iii", 307, 8, "body"⟩, ⟨"body:307", "307", "3", 307, 9, "body"⟩, ⟨"body:324", "324", "1", 324, 0, "body"⟩, ⟨"body:342", "341", "", 341, 0, "body"⟩, ⟨"body:343", "341", "", 341, 0, "body"⟩, ⟨"body:345", "341", "", 341, 0, "body"⟩, ⟨"body:347", "345", "", 345, 2, "body"⟩, ⟨"body:347", "346", "", 346, 0, "body"⟩, ⟨"body:358", "137", "", 137, 0, "body"⟩, ⟨"body:362", "361", "", 361, 0, "body"⟩, ⟨"body:367", "360", "", 360, 1, "body"⟩, ⟨"body:370", "212", "", 212, 2, "body"⟩, ⟨"body:370", "213", "", 213, 2, "body"⟩, ⟨"body:372", "370", "", 370, 8, "body"⟩, ⟨"body:375", "373", "3", 373, 4, "body"⟩, ⟨"body:375", "373", "4", 373, 5, "body"⟩, ⟨"body:376", "375", "", 375, 2, "body"⟩, ⟨"body:379", "379", "1", 379, 0, "body"⟩, ⟨"body:379", "379", "2", 379, 1, "body"⟩, ⟨"body:381", "370", "", 370, 8, "body"⟩, ⟨"body:384", "384", "1", 384, 0, "body"⟩, ⟨"body:386", "383", "", 383, 5, "body"⟩, ⟨"body:386", "384", "", 384, 3, "body"⟩, ⟨"body:388", "384", "1", 384, 0, "body"⟩, ⟨"body:388", "388", "1", 388, 0, "body"⟩, ⟨"body:389", "386", "", 386, 0, "body"⟩, ⟨"body:390", "370", "2", 370, 2, "body"⟩, ⟨"body:390", "372", "1/f", 372, 6, "body"⟩, ⟨"body:390", "374", "", 374, 3, "body"⟩, ⟨"body:390", "375", "", 375, 2, "body"⟩, ⟨"body:390", "376", "", 376, 2, "body"⟩, ⟨"body:390", "377", "", 377, 0, "body"⟩, ⟨"body:390", "378", "", 378, 0, "body"⟩, ⟨"body:390", "379", "", 379, 3, "body"⟩, ⟨"body:390", "381", "", 381, 0, "body"⟩, ⟨"body:390", "383", "", 383, 5, "body"⟩, ⟨"body:390", "384", "", 384, 3, "body"⟩, ⟨"body:390", "387", "", 387, 0, "body"⟩, ⟨"body:390", "388", "", 388, 7, "body"⟩, ⟨"body:390", "389", "", 389, 2, "body"⟩, ⟨"body:390", "317", "", 317, 4, "body"⟩, ⟨"sch2:partI", "54", "", 54, 5, "body"⟩, ⟨"sch2:partII", "55", "", 55, 0, "body"⟩, ⟨"sch3:4", "70", "", 70, 2, "body"⟩]
def instr_839_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IX-1875", 103), ("body:3", "Indian Succession Act, 1865", 962), ("body:33A", "ACT-III-1872", 45), ("body:214", "ACT-III-1913", 53), ("body:214", "ACT-III-1913", 53), ("body:267", "ACT-XLV-1860", 399), ("body:268", "ACT-V-1908", 165), ("body:282", "ACT-XLV-1860", 399), ("body:295", "ACT-V-1908", 165), ("body:299", "ACT-V-1908", 165), ("body:306", "ACT-XLV-1860", 399), ("body:309", "ACT-III-1913", 53), ("body:317", "ACT-XLV-1860", 399), ("body:372", "ACT-V-1908", 165), ("body:372", "ACT-XLV-1860", 399), ("body:379", "Court-fees Act, 1870", 962), ("body:382", "ACT-VII-1870", 214), ("body:384", "ACT-V-1908", 165), ("body:384", "ACT-V-1908", 165), ("body:388", "ACT-V-1908", 165), ("body:391", "ACT-III-1913", 53)]
def instr_839_defRefs : List (String × String × Nat) :=
  [("body:101", "will", 9)]
def instr_839 : Instr :=
  { code := "ACT-XXXIX-1925",
    title := "Succession Act, 1925",
    year := 1925,
    sections := instr_839_sections,
    defs := instr_839_defs,
    internalRefs := instr_839_internalRefs,
    externalRefs := instr_839_externalRefs,
    defRefs := instr_839_defRefs }
theorem instr_839_missing_sec : internalMissingSectionFaults instr_839 = [] := by decide +kernel
theorem instr_839_omitted_sec : internalOmittedSectionFaults instr_839 = [] := by decide +kernel
theorem instr_839_missing_sub : internalMissingSubFaults instr_839 = [("body:57", "57", "a"), ("body:57", "57", "b"), ("body:213", "57", "a"), ("body:213", "57", "b")] := by decide +kernel
theorem instr_839_omitted_sub : internalOmittedSubFaults instr_839 = [] := by decide +kernel
theorem instr_839_external : externalFaults statuteIndex statuteIndexTree instr_839 = [("body:3", "Indian Succession Act, 1865"), ("body:379", "Court-fees Act, 1870")] := by decide +kernel
theorem instr_839_defrefs : defRefFaults instr_839 = [] := by decide +kernel
theorem instr_839_dup_secs : duplicateSectionKeys instr_839 = [] := by decide +kernel
def instr_839_dup_subs_expected_0 : List (String × String) := []
theorem instr_839_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_839_sections_0, [], [], [], []⟩ = instr_839_dup_subs_expected_0 := by decide +kernel
def instr_839_dup_subs_expected_1 : List (String × String) := []
theorem instr_839_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_839_sections_1, [], [], [], []⟩ = instr_839_dup_subs_expected_1 := by decide +kernel
def instr_839_dup_subs_expected_2 : List (String × String) := []
theorem instr_839_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_839_sections_2, [], [], [], []⟩ = instr_839_dup_subs_expected_2 := by decide +kernel
def instr_839_dup_subs_expected_3 : List (String × String) := []
theorem instr_839_dup_subs_3 : duplicateSubPaths ⟨"", "", 0, instr_839_sections_3, [], [], [], []⟩ = instr_839_dup_subs_expected_3 := by decide +kernel
def instr_839_dup_subs_expected_4 : List (String × String) := []
theorem instr_839_dup_subs_4 : duplicateSubPaths ⟨"", "", 0, instr_839_sections_4, [], [], [], []⟩ = instr_839_dup_subs_expected_4 := by decide +kernel
theorem instr_839_dup_subs : duplicateSubPaths instr_839 = instr_839_dup_subs_expected_0 ++ (instr_839_dup_subs_expected_1 ++ (instr_839_dup_subs_expected_2 ++ (instr_839_dup_subs_expected_3 ++ (instr_839_dup_subs_expected_4)))) := ((splitDupSub instr_839_sections_0 (instr_839_sections_1 ++ (instr_839_sections_2 ++ (instr_839_sections_3 ++ (instr_839_sections_4))))).trans (appEq instr_839_dup_subs_0 ((splitDupSub instr_839_sections_1 (instr_839_sections_2 ++ (instr_839_sections_3 ++ (instr_839_sections_4)))).trans (appEq instr_839_dup_subs_1 ((splitDupSub instr_839_sections_2 (instr_839_sections_3 ++ (instr_839_sections_4))).trans (appEq instr_839_dup_subs_2 ((splitDupSub instr_839_sections_3 (instr_839_sections_4)).trans (appEq instr_839_dup_subs_3 instr_839_dup_subs_4))))))))
theorem instr_839_body_gaps : bodySectionGaps instr_839 = [] := by decide +kernel

-- ORD-XX-1970: Sugar Export Subsidy Fund Ordinance, 1970
def instr_840_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:export", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:sugar-cane", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩]
def instr_840_defs : List String :=
  ["export", "prescribed", "sugar-cane"]
def instr_840_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "3", "", 2, 6, "body"⟩]
def instr_840_externalRefs : List (String × String × Nat) :=
  []
def instr_840_defRefs : List (String × String × Nat) :=
  []
def instr_840 : Instr :=
  { code := "ORD-XX-1970",
    title := "Sugar Export Subsidy Fund Ordinance, 1970",
    year := 1970,
    sections := instr_840_sections,
    defs := instr_840_defs,
    internalRefs := instr_840_internalRefs,
    externalRefs := instr_840_externalRefs,
    defRefs := instr_840_defRefs }
theorem instr_840_missing_sec : internalMissingSectionFaults instr_840 = [] := by decide +kernel
theorem instr_840_omitted_sec : internalOmittedSectionFaults instr_840 = [] := by decide +kernel
theorem instr_840_missing_sub : internalMissingSubFaults instr_840 = [] := by decide +kernel
theorem instr_840_omitted_sub : internalOmittedSubFaults instr_840 = [] := by decide +kernel
theorem instr_840_external : externalFaults statuteIndex statuteIndexTree instr_840 = [] := by decide +kernel
theorem instr_840_defrefs : defRefFaults instr_840 = [] := by decide +kernel
theorem instr_840_dup_secs : duplicateSectionKeys instr_840 = [] := by decide +kernel
theorem instr_840_dup_subs : duplicateSubPaths instr_840 = [] := by decide +kernel
theorem instr_840_body_gaps : bodySectionGaps instr_840 = [] := by decide +kernel

-- ACT-XV-1934: SugarCane Act, 1934
def instr_841_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:controlled area", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:factory", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:sugar", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩]
def instr_841_defs : List String :=
  ["controlled area", "factory", "sugar"]
def instr_841_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "3", "2", 2, 1, "body"⟩, ⟨"body:5", "3", "2", 2, 1, "body"⟩, ⟨"body:5", "3", "3", 2, 2, "body"⟩, ⟨"body:6", "5", "", 4, 0, "body"⟩, ⟨"body:7", "3", "", 2, 3, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "2/c", 6, 4, "body"⟩, ⟨"body:7", "7", "2/f", 6, 7, "body"⟩]
def instr_841_externalRefs : List (String × String × Nat) :=
  []
def instr_841_defRefs : List (String × String × Nat) :=
  []
def instr_841 : Instr :=
  { code := "ACT-XV-1934",
    title := "SugarCane Act, 1934",
    year := 1934,
    sections := instr_841_sections,
    defs := instr_841_defs,
    internalRefs := instr_841_internalRefs,
    externalRefs := instr_841_externalRefs,
    defRefs := instr_841_defRefs }
theorem instr_841_missing_sec : internalMissingSectionFaults instr_841 = [] := by decide +kernel
theorem instr_841_omitted_sec : internalOmittedSectionFaults instr_841 = [] := by decide +kernel
theorem instr_841_missing_sub : internalMissingSubFaults instr_841 = [] := by decide +kernel
theorem instr_841_omitted_sub : internalOmittedSubFaults instr_841 = [] := by decide +kernel
theorem instr_841_external : externalFaults statuteIndex statuteIndexTree instr_841 = [] := by decide +kernel
theorem instr_841_defrefs : defRefFaults instr_841 = [] := by decide +kernel
theorem instr_841_dup_secs : duplicateSectionKeys instr_841 = [] := by decide +kernel
theorem instr_841_dup_subs : duplicateSubPaths instr_841 = [] := by decide +kernel
theorem instr_841_body_gaps : bodySectionGaps instr_841 = [] := by decide +kernel

-- PK-1887-SUITS-VALUATION-ACT-1887: Suits Valuation Act, 1887
def instr_842_sections : List Section :=
  []
def instr_842_defs : List String :=
  []
def instr_842_internalRefs : List InternalRef :=
  []
def instr_842_externalRefs : List (String × String × Nat) :=
  []
def instr_842_defRefs : List (String × String × Nat) :=
  []
def instr_842 : Instr :=
  { code := "PK-1887-SUITS-VALUATION-ACT-1887",
    title := "Suits Valuation Act, 1887",
    year := 1887,
    sections := instr_842_sections,
    defs := instr_842_defs,
    internalRefs := instr_842_internalRefs,
    externalRefs := instr_842_externalRefs,
    defRefs := instr_842_defRefs }
theorem instr_842_missing_sec : internalMissingSectionFaults instr_842 = [] := by decide +kernel
theorem instr_842_omitted_sec : internalOmittedSectionFaults instr_842 = [] := by decide +kernel
theorem instr_842_missing_sub : internalMissingSubFaults instr_842 = [] := by decide +kernel
theorem instr_842_omitted_sub : internalOmittedSubFaults instr_842 = [] := by decide +kernel
theorem instr_842_external : externalFaults statuteIndex statuteIndexTree instr_842 = [] := by decide +kernel
theorem instr_842_defrefs : defRefFaults instr_842 = [] := by decide +kernel
theorem instr_842_dup_secs : duplicateSectionKeys instr_842 = [] := by decide +kernel
theorem instr_842_dup_subs : duplicateSubPaths instr_842 = [] := by decide +kernel
theorem instr_842_body_gaps : bodySectionGaps instr_842 = [] := by decide +kernel

-- ACT-VII-1887: Suits Valuation Act, 1887
def instr_843_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .omitted, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .repealed, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩]
def instr_843_defs : List String :=
  []
def instr_843_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1/d", 2, 2, "body"⟩, ⟨"body:5", "3", "", 2, 2, "body"⟩, ⟨"body:11", "11", "1/a", 10, 1, "body"⟩]
def instr_843_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-VII-1870", 214), ("body:8", "ACT-VII-1870", 214), ("body:8", "ACT-VII-1870", 214), ("body:9", "ACT-VII-1870", 214), ("body:9", "ACT-VII-1870", 214), ("body:11", "ACT-V-1908", 165), ("body:11", "ACT-V-1908", 165)]
def instr_843_defRefs : List (String × String × Nat) :=
  []
def instr_843 : Instr :=
  { code := "ACT-VII-1887",
    title := "Suits Valuation Act, 1887",
    year := 1887,
    sections := instr_843_sections,
    defs := instr_843_defs,
    internalRefs := instr_843_internalRefs,
    externalRefs := instr_843_externalRefs,
    defRefs := instr_843_defRefs }
theorem instr_843_missing_sec : internalMissingSectionFaults instr_843 = [] := by decide +kernel
theorem instr_843_omitted_sec : internalOmittedSectionFaults instr_843 = [] := by decide +kernel
theorem instr_843_missing_sub : internalMissingSubFaults instr_843 = [("body:3", "3", "1/d")] := by decide +kernel
theorem instr_843_omitted_sub : internalOmittedSubFaults instr_843 = [] := by decide +kernel
theorem instr_843_external : externalFaults statuteIndex statuteIndexTree instr_843 = [] := by decide +kernel
theorem instr_843_defrefs : defRefFaults instr_843 = [] := by decide +kernel
theorem instr_843_dup_secs : duplicateSectionKeys instr_843 = [] := by decide +kernel
theorem instr_843_dup_subs : duplicateSubPaths instr_843 = [] := by decide +kernel
theorem instr_843_body_gaps : bodySectionGaps instr_843 = [] := by decide +kernel

-- ACT-VIII-2020: Superior Courts (Court Dress and Mode of Address) Order (Repeal) Act, 2020
def instr_844_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩]
def instr_844_defs : List String :=
  []
def instr_844_internalRefs : List InternalRef :=
  []
def instr_844_externalRefs : List (String × String × Nat) :=
  [("body:2", "Superior Courts (Court Dress and Mode of Address) Order, 1980", 962)]
def instr_844_defRefs : List (String × String × Nat) :=
  []
def instr_844 : Instr :=
  { code := "ACT-VIII-2020",
    title := "Superior Courts (Court Dress and Mode of Address) Order (Repeal) Act, 2020",
    year := 2020,
    sections := instr_844_sections,
    defs := instr_844_defs,
    internalRefs := instr_844_internalRefs,
    externalRefs := instr_844_externalRefs,
    defRefs := instr_844_defRefs }
theorem instr_844_missing_sec : internalMissingSectionFaults instr_844 = [] := by decide +kernel
theorem instr_844_omitted_sec : internalOmittedSectionFaults instr_844 = [] := by decide +kernel
theorem instr_844_missing_sub : internalMissingSubFaults instr_844 = [] := by decide +kernel
theorem instr_844_omitted_sub : internalOmittedSubFaults instr_844 = [] := by decide +kernel
theorem instr_844_external : externalFaults statuteIndex statuteIndexTree instr_844 = [("body:2", "Superior Courts (Court Dress and Mode of Address) Order, 1980")] := by decide +kernel
theorem instr_844_defrefs : defRefFaults instr_844 = [] := by decide +kernel
theorem instr_844_dup_secs : duplicateSectionKeys instr_844 = [] := by decide +kernel
theorem instr_844_dup_subs : duplicateSubPaths instr_844 = [] := by decide +kernel
theorem instr_844_body_gaps : bodySectionGaps instr_844 = [] := by decide +kernel

-- ACT-XXXIII-1997: Supreme Court (Number of Judges) Act, 1997
def instr_845_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩]
def instr_845_defs : List String :=
  []
def instr_845_internalRefs : List InternalRef :=
  []
def instr_845_externalRefs : List (String × String × Nat) :=
  []
def instr_845_defRefs : List (String × String × Nat) :=
  []
def instr_845 : Instr :=
  { code := "ACT-XXXIII-1997",
    title := "Supreme Court (Number of Judges) Act, 1997",
    year := 1997,
    sections := instr_845_sections,
    defs := instr_845_defs,
    internalRefs := instr_845_internalRefs,
    externalRefs := instr_845_externalRefs,
    defRefs := instr_845_defRefs }
theorem instr_845_missing_sec : internalMissingSectionFaults instr_845 = [] := by decide +kernel
theorem instr_845_omitted_sec : internalOmittedSectionFaults instr_845 = [] := by decide +kernel
theorem instr_845_missing_sub : internalMissingSubFaults instr_845 = [] := by decide +kernel
theorem instr_845_omitted_sub : internalOmittedSubFaults instr_845 = [] := by decide +kernel
theorem instr_845_external : externalFaults statuteIndex statuteIndexTree instr_845 = [] := by decide +kernel
theorem instr_845_defrefs : defRefFaults instr_845 = [] := by decide +kernel
theorem instr_845_dup_secs : duplicateSectionKeys instr_845 = [] := by decide +kernel
theorem instr_845_dup_subs : duplicateSubPaths instr_845 = [] := by decide +kernel
theorem instr_845_body_gaps : bodySectionGaps instr_845 = [] := by decide +kernel

-- ACT-XVII-2023: Supreme Court (Practice and Procedure) Act, 2023
def instr_846_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "3", .omitted, []⟩,
   ⟨"body", "4", .omitted, []⟩,
   ⟨"body", "5", .omitted, []⟩,
   ⟨"body", "6", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "7A", .inForce, []⟩,
   ⟨"body", "7B", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩]
def instr_846_defs : List String :=
  []
def instr_846_internalRefs : List InternalRef :=
  []
def instr_846_externalRefs : List (String × String × Nat) :=
  [("body:1", "Constitution (Twenty-sixth Amendment) Act, 2024", 962), ("body:2A", "the Constitution", 962), ("body:2A", "the Constitution", 962), ("body:2A", "the Constitution", 962), ("body:2A", "the Constitution", 962), ("body:6", "the Constitution", 962)]
def instr_846_defRefs : List (String × String × Nat) :=
  []
def instr_846 : Instr :=
  { code := "ACT-XVII-2023",
    title := "Supreme Court (Practice and Procedure) Act, 2023",
    year := 2023,
    sections := instr_846_sections,
    defs := instr_846_defs,
    internalRefs := instr_846_internalRefs,
    externalRefs := instr_846_externalRefs,
    defRefs := instr_846_defRefs }
theorem instr_846_missing_sec : internalMissingSectionFaults instr_846 = [] := by decide +kernel
theorem instr_846_omitted_sec : internalOmittedSectionFaults instr_846 = [] := by decide +kernel
theorem instr_846_missing_sub : internalMissingSubFaults instr_846 = [] := by decide +kernel
theorem instr_846_omitted_sub : internalOmittedSubFaults instr_846 = [] := by decide +kernel
theorem instr_846_external : externalFaults statuteIndex statuteIndexTree instr_846 = [("body:1", "Constitution (Twenty-sixth Amendment) Act, 2024"), ("body:2A", "the Constitution"), ("body:2A", "the Constitution"), ("body:2A", "the Constitution"), ("body:2A", "the Constitution"), ("body:6", "the Constitution")] := by decide +kernel
theorem instr_846_defrefs : defRefFaults instr_846 = [] := by decide +kernel
theorem instr_846_dup_secs : duplicateSectionKeys instr_846 = [] := by decide +kernel
theorem instr_846_dup_subs : duplicateSubPaths instr_846 = [] := by decide +kernel
theorem instr_846_body_gaps : bodySectionGaps instr_846 = [] := by decide +kernel

-- ACT-XXIII-2023: Supreme Court (Review of Judgments and Orders) Act, 2023
def instr_847_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩]
def instr_847_defs : List String :=
  []
def instr_847_internalRefs : List InternalRef :=
  []
def instr_847_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962), ("body:2", "the Constitution", 962), ("body:5", "the Constitution", 962)]
def instr_847_defRefs : List (String × String × Nat) :=
  []
def instr_847 : Instr :=
  { code := "ACT-XXIII-2023",
    title := "Supreme Court (Review of Judgments and Orders) Act, 2023",
    year := 2023,
    sections := instr_847_sections,
    defs := instr_847_defs,
    internalRefs := instr_847_internalRefs,
    externalRefs := instr_847_externalRefs,
    defRefs := instr_847_defRefs }
theorem instr_847_missing_sec : internalMissingSectionFaults instr_847 = [] := by decide +kernel
theorem instr_847_omitted_sec : internalOmittedSectionFaults instr_847 = [] := by decide +kernel
theorem instr_847_missing_sub : internalMissingSubFaults instr_847 = [] := by decide +kernel
theorem instr_847_omitted_sub : internalOmittedSubFaults instr_847 = [] := by decide +kernel
theorem instr_847_external : externalFaults statuteIndex statuteIndexTree instr_847 = [("body:2", "the Constitution"), ("body:2", "the Constitution"), ("body:5", "the Constitution")] := by decide +kernel
theorem instr_847_defrefs : defRefFaults instr_847 = [] := by decide +kernel
theorem instr_847_dup_secs : duplicateSectionKeys instr_847 = [] := by decide +kernel
theorem instr_847_dup_subs : duplicateSubPaths instr_847 = [] := by decide +kernel
theorem instr_847_body_gaps : bodySectionGaps instr_847 = [] := by decide +kernel

-- ACT-XXVII-1973: Supreme Court and High Court (Extension of Jurisdiction to certain Tribal Areas) Act, 1973
def instr_848_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .omitted, []⟩]
def instr_848_defs : List String :=
  []
def instr_848_internalRefs : List InternalRef :=
  [⟨"body:3", "2", "", 1, 0, "body"⟩]
def instr_848_externalRefs : List (String × String × Nat) :=
  []
def instr_848_defRefs : List (String × String × Nat) :=
  []
def instr_848 : Instr :=
  { code := "ACT-XXVII-1973",
    title := "Supreme Court and High Court (Extension of Jurisdiction to certain Tribal Areas) Act, 1973",
    year := 1973,
    sections := instr_848_sections,
    defs := instr_848_defs,
    internalRefs := instr_848_internalRefs,
    externalRefs := instr_848_externalRefs,
    defRefs := instr_848_defRefs }
theorem instr_848_missing_sec : internalMissingSectionFaults instr_848 = [] := by decide +kernel
theorem instr_848_omitted_sec : internalOmittedSectionFaults instr_848 = [] := by decide +kernel
theorem instr_848_missing_sub : internalMissingSubFaults instr_848 = [] := by decide +kernel
theorem instr_848_omitted_sub : internalOmittedSubFaults instr_848 = [] := by decide +kernel
theorem instr_848_external : externalFaults statuteIndex statuteIndexTree instr_848 = [] := by decide +kernel
theorem instr_848_defrefs : defRefFaults instr_848 = [] := by decide +kernel
theorem instr_848_dup_secs : duplicateSectionKeys instr_848 = [] := by decide +kernel
theorem instr_848_dup_subs : duplicateSubPaths instr_848 = [] := by decide +kernel
theorem instr_848_body_gaps : bodySectionGaps instr_848 = [] := by decide +kernel

-- ACT-X-2018: Supreme Court and High Court (Extension of Jurisdiction to Federally Administered Tribal Areas) Act, 2018
def instr_849_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩]
def instr_849_defs : List String :=
  []
def instr_849_internalRefs : List InternalRef :=
  []
def instr_849_externalRefs : List (String × String × Nat) :=
  []
def instr_849_defRefs : List (String × String × Nat) :=
  []
def instr_849 : Instr :=
  { code := "ACT-X-2018",
    title := "Supreme Court and High Court (Extension of Jurisdiction to Federally Administered Tribal Areas) Act, 2018",
    year := 2018,
    sections := instr_849_sections,
    defs := instr_849_defs,
    internalRefs := instr_849_internalRefs,
    externalRefs := instr_849_externalRefs,
    defRefs := instr_849_defRefs }
theorem instr_849_missing_sec : internalMissingSectionFaults instr_849 = [] := by decide +kernel
theorem instr_849_omitted_sec : internalOmittedSectionFaults instr_849 = [] := by decide +kernel
theorem instr_849_missing_sub : internalMissingSubFaults instr_849 = [] := by decide +kernel
theorem instr_849_omitted_sub : internalOmittedSubFaults instr_849 = [] := by decide +kernel
theorem instr_849_external : externalFaults statuteIndex statuteIndexTree instr_849 = [] := by decide +kernel
theorem instr_849_defrefs : defRefFaults instr_849 = [] := by decide +kernel
theorem instr_849_dup_secs : duplicateSectionKeys instr_849 = [] := by decide +kernel
theorem instr_849_dup_subs : duplicateSubPaths instr_849 = [] := by decide +kernel
theorem instr_849_body_gaps : bodySectionGaps instr_849 = [] := by decide +kernel

-- ACT-XXI-1991: Surrender of Illicit Arms Act, 1991
def instr_850_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:illicit arms", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/a/v", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩]
def instr_850_defs : List String :=
  ["illicit arms", "prescribed"]
def instr_850_internalRefs : List InternalRef :=
  [⟨"body:2", "2", "1/a/iv", 1, 6, "body"⟩, ⟨"body:5", "4", "", 3, 2, "body"⟩, ⟨"body:7", "2", "1/a/i", 1, 3, "body"⟩, ⟨"body:7", "2", "1/a/ii", 1, 4, "body"⟩, ⟨"body:7", "2", "1/a/iii", 1, 5, "body"⟩, ⟨"body:7", "2", "1/a/iv", 1, 6, "body"⟩, ⟨"body:7", "2", "1/a/v", 1, 7, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:8", "4", "", 3, 2, "body"⟩, ⟨"body:8", "5", "", 4, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩, ⟨"body:12", "11", "", 10, 3, "body"⟩]
def instr_850_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XX-1965", 855), ("body:2", "ACT-VI-1908", 195), ("body:2", "ACT-IV-1884", 77), ("body:2", "ACT-XI-1878", 280), ("body:2", "ACT-IV-1884", 77), ("body:2", "ACT-VI-1908", 195), ("body:2", "ORD-XX-1965", 855), ("body:9", "ACT-V-1898", 164), ("body:11", "ORD-XX-1965", 855), ("body:11", "ACT-VI-1908", 195), ("body:11", "ACT-IV-1884", 77), ("body:11", "ACT-XI-1878", 280), ("body:13", "ORD-XX-1965", 855)]
def instr_850_defRefs : List (String × String × Nat) :=
  []
def instr_850 : Instr :=
  { code := "ACT-XXI-1991",
    title := "Surrender of Illicit Arms Act, 1991",
    year := 1991,
    sections := instr_850_sections,
    defs := instr_850_defs,
    internalRefs := instr_850_internalRefs,
    externalRefs := instr_850_externalRefs,
    defRefs := instr_850_defRefs }
theorem instr_850_missing_sec : internalMissingSectionFaults instr_850 = [] := by decide +kernel
theorem instr_850_omitted_sec : internalOmittedSectionFaults instr_850 = [] := by decide +kernel
theorem instr_850_missing_sub : internalMissingSubFaults instr_850 = [] := by decide +kernel
theorem instr_850_omitted_sub : internalOmittedSubFaults instr_850 = [] := by decide +kernel
theorem instr_850_external : externalFaults statuteIndex statuteIndexTree instr_850 = [] := by decide +kernel
theorem instr_850_defrefs : defRefFaults instr_850 = [] := by decide +kernel
theorem instr_850_dup_secs : duplicateSectionKeys instr_850 = [] := by decide +kernel
theorem instr_850_dup_subs : duplicateSubPaths instr_850 = [] := by decide +kernel
theorem instr_850_body_gaps : bodySectionGaps instr_850 = [] := by decide +kernel

-- ORD-XV-2000: Survey for Documentation of National Economy Ordinance, 2000
def instr_851_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩]
def instr_851_defs : List String :=
  []
def instr_851_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "2", 3, 1, "body"⟩]
def instr_851_externalRefs : List (String × String × Nat) :=
  [("body:3", "Income Tax Ordinance, 1979", 962), ("body:5", "ACT-V-1898", 164), ("body:5", "ACT-V-1898", 164)]
def instr_851_defRefs : List (String × String × Nat) :=
  []
def instr_851 : Instr :=
  { code := "ORD-XV-2000",
    title := "Survey for Documentation of National Economy Ordinance, 2000",
    year := 2000,
    sections := instr_851_sections,
    defs := instr_851_defs,
    internalRefs := instr_851_internalRefs,
    externalRefs := instr_851_externalRefs,
    defRefs := instr_851_defRefs }
theorem instr_851_missing_sec : internalMissingSectionFaults instr_851 = [] := by decide +kernel
theorem instr_851_omitted_sec : internalOmittedSectionFaults instr_851 = [] := by decide +kernel
theorem instr_851_missing_sub : internalMissingSubFaults instr_851 = [] := by decide +kernel
theorem instr_851_omitted_sub : internalOmittedSubFaults instr_851 = [] := by decide +kernel
theorem instr_851_external : externalFaults statuteIndex statuteIndexTree instr_851 = [("body:3", "Income Tax Ordinance, 1979")] := by decide +kernel
theorem instr_851_defrefs : defRefFaults instr_851 = [] := by decide +kernel
theorem instr_851_dup_secs : duplicateSectionKeys instr_851 = [] := by decide +kernel
theorem instr_851_dup_subs : duplicateSubPaths instr_851 = [] := by decide +kernel
theorem instr_851_body_gaps : bodySectionGaps instr_851 = [] := by decide +kernel

-- ACT-I-2014: Surveying and Mapping Act, 2014
def instr_852_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:aerial photography", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:datum", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:deposit works", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:digital maps", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:engineering maps", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:gravity datum", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:Government department", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:geodetic datum", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:geographical maps", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:geospatial data", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:imagery", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:local plane coordinate system", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:mapping", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:national co-ordinate system", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:National Naming Authority", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:National Spatial Data Infrastructure", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:photogrammetry", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:public survey", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:registered surveyor", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:remote sensing", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:registered organization", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:survey", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:satellite", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:Survey of Pakistan", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:Surveyor General of Pakistan", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:survey mark", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:sub-standard work", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"def:topographical data", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"def:vertical datum", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩, ⟨"d/iv", .inForce⟩, ⟨"d/v", .inForce⟩, ⟨"d/vi", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩]
def instr_852_defs : List String :=
  ["aerial photography", "datum", "deposit works", "digital maps", "engineering maps", "gravity datum", "Government department", "geodetic datum", "geographical maps", "geospatial data", "imagery", "local plane coordinate system", "mapping", "national co-ordinate system", "National Naming Authority", "National Spatial Data Infrastructure", "prescribed", "photogrammetry", "public survey", "registered surveyor", "remote sensing", "registered organization", "survey", "satellite", "Survey of Pakistan", "Surveyor General of Pakistan", "survey mark", "sub-standard work", "topographical data", "vertical datum"]
def instr_852_internalRefs : List InternalRef :=
  [⟨"body:2", "19", "", 18, 3, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩]
def instr_852_externalRefs : List (String × String × Nat) :=
  [("body:21", "ACT-V-1898", 164), ("body:25", "ACT-LXXI-1973", 151)]
def instr_852_defRefs : List (String × String × Nat) :=
  []
def instr_852 : Instr :=
  { code := "ACT-I-2014",
    title := "Surveying and Mapping Act, 2014",
    year := 2014,
    sections := instr_852_sections,
    defs := instr_852_defs,
    internalRefs := instr_852_internalRefs,
    externalRefs := instr_852_externalRefs,
    defRefs := instr_852_defRefs }
theorem instr_852_missing_sec : internalMissingSectionFaults instr_852 = [] := by decide +kernel
theorem instr_852_omitted_sec : internalOmittedSectionFaults instr_852 = [] := by decide +kernel
theorem instr_852_missing_sub : internalMissingSubFaults instr_852 = [] := by decide +kernel
theorem instr_852_omitted_sub : internalOmittedSubFaults instr_852 = [] := by decide +kernel
theorem instr_852_external : externalFaults statuteIndex statuteIndexTree instr_852 = [] := by decide +kernel
theorem instr_852_defrefs : defRefFaults instr_852 = [] := by decide +kernel
theorem instr_852_dup_secs : duplicateSectionKeys instr_852 = [] := by decide +kernel
theorem instr_852_dup_subs : duplicateSubPaths instr_852 = [] := by decide +kernel
theorem instr_852_body_gaps : bodySectionGaps instr_852 = [] := by decide +kernel

-- ACT-XL-1976: System of Sardari (Abolition) Act, 1976
def instr_853_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:Sardar", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩]
def instr_853_defs : List String :=
  ["Sardar"]
def instr_853_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 6, "body"⟩]
def instr_853_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-V-1898", 164), ("body:6", "(Abolition) Ordinance, 1976", 962)]
def instr_853_defRefs : List (String × String × Nat) :=
  []
def instr_853 : Instr :=
  { code := "ACT-XL-1976",
    title := "System of Sardari (Abolition) Act, 1976",
    year := 1976,
    sections := instr_853_sections,
    defs := instr_853_defs,
    internalRefs := instr_853_internalRefs,
    externalRefs := instr_853_externalRefs,
    defRefs := instr_853_defRefs }
theorem instr_853_missing_sec : internalMissingSectionFaults instr_853 = [] := by decide +kernel
theorem instr_853_omitted_sec : internalOmittedSectionFaults instr_853 = [] := by decide +kernel
theorem instr_853_missing_sub : internalMissingSubFaults instr_853 = [] := by decide +kernel
theorem instr_853_omitted_sub : internalOmittedSubFaults instr_853 = [] := by decide +kernel
theorem instr_853_external : externalFaults statuteIndex statuteIndexTree instr_853 = [("body:6", "(Abolition) Ordinance, 1976")] := by decide +kernel
theorem instr_853_defrefs : defRefFaults instr_853 = [] := by decide +kernel
theorem instr_853_dup_secs : duplicateSectionKeys instr_853 = [] := by decide +kernel
theorem instr_853_dup_subs : duplicateSubPaths instr_853 = [] := by decide +kernel
theorem instr_853_body_gaps : bodySectionGaps instr_853 = [] := by decide +kernel

-- ORD-XXVIII-1960: Tea (Control of Prices, Distribution and Movement) Ordinance, 1960
def instr_854_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:approved dealer", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"def:appropriate Government", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:bidder", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:blender", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:brewed tea", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:broker", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Controller-General", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:dealer", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:importer", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:retailer", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:tea", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:wholesaler", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"b", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩]
def instr_854_defs : List String :=
  ["approved dealer", "appropriate Government", "bidder", "blender", "brewed tea", "broker", "Controller-General", "dealer", "importer", "prescribed", "retailer", "tea", "wholesaler"]
def instr_854_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "3", "", 2, 4, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:10", "9", "a", 8, 0, "body"⟩, ⟨"body:10", "9", "b", 8, 1, "body"⟩, ⟨"body:18", "18", "1", 17, 0, "body"⟩, ⟨"body:18", "18", "2", 17, 1, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩]
def instr_854_externalRefs : List (String × String × Nat) :=
  [("body:26", "ACT-V-1898", 164), ("body:27", "ACT-V-1898", 164), ("body:28", "Evidence Act, 1872", 962)]
def instr_854_defRefs : List (String × String × Nat) :=
  []
def instr_854 : Instr :=
  { code := "ORD-XXVIII-1960",
    title := "Tea (Control of Prices, Distribution and Movement) Ordinance, 1960",
    year := 1960,
    sections := instr_854_sections,
    defs := instr_854_defs,
    internalRefs := instr_854_internalRefs,
    externalRefs := instr_854_externalRefs,
    defRefs := instr_854_defRefs }
theorem instr_854_missing_sec : internalMissingSectionFaults instr_854 = [] := by decide +kernel
theorem instr_854_omitted_sec : internalOmittedSectionFaults instr_854 = [] := by decide +kernel
theorem instr_854_missing_sub : internalMissingSubFaults instr_854 = [] := by decide +kernel
theorem instr_854_omitted_sub : internalOmittedSubFaults instr_854 = [] := by decide +kernel
theorem instr_854_external : externalFaults statuteIndex statuteIndexTree instr_854 = [("body:28", "Evidence Act, 1872")] := by decide +kernel
theorem instr_854_defrefs : defRefFaults instr_854 = [] := by decide +kernel
theorem instr_854_dup_secs : duplicateSectionKeys instr_854 = [] := by decide +kernel
theorem instr_854_dup_subs : duplicateSubPaths instr_854 = [] := by decide +kernel
theorem instr_854_body_gaps : bodySectionGaps instr_854 = [] := by decide +kernel

-- ORD-XLVI-1959: Tea Ordinance, 1959
def instr_855_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"def:Collector", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Committee", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:estate", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:export", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:owner", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:tea", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:tea seed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/aa", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "19A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩]
def instr_855_defs : List String :=
  ["Board", "Collector", "Committee", "estate", "export", "owner", "prescribed", "tea", "tea seed"]
def instr_855_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 15, "body"⟩, ⟨"body:2", "9", "", 8, 4, "body"⟩, ⟨"body:3", "3", "4", 2, 10, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:13A", "13A", "1", 13, 0, "body"⟩, ⟨"body:13A", "13A", "2", 13, 1, "body"⟩, ⟨"body:14", "14", "1", 14, 0, "body"⟩, ⟨"body:16", "17", "", 17, 3, "body"⟩, ⟨"body:23", "13A", "", 13, 3, "body"⟩, ⟨"body:23", "17", "", 17, 3, "body"⟩, ⟨"body:23", "23", "2", 24, 1, "body"⟩]
def instr_855_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1969", 87), ("body:3", "Pakistan Tea Act, 1950", 962), ("body:17", "ACT-IV-1969", 87), ("body:27", "ACT-V-1898", 164), ("body:28", "Evidence Act, 1872", 962)]
def instr_855_defRefs : List (String × String × Nat) :=
  []
def instr_855 : Instr :=
  { code := "ORD-XLVI-1959",
    title := "Tea Ordinance, 1959",
    year := 1959,
    sections := instr_855_sections,
    defs := instr_855_defs,
    internalRefs := instr_855_internalRefs,
    externalRefs := instr_855_externalRefs,
    defRefs := instr_855_defRefs }
theorem instr_855_missing_sec : internalMissingSectionFaults instr_855 = [] := by decide +kernel
theorem instr_855_omitted_sec : internalOmittedSectionFaults instr_855 = [] := by decide +kernel
theorem instr_855_missing_sub : internalMissingSubFaults instr_855 = [] := by decide +kernel
theorem instr_855_omitted_sub : internalOmittedSubFaults instr_855 = [] := by decide +kernel
theorem instr_855_external : externalFaults statuteIndex statuteIndexTree instr_855 = [("body:3", "Pakistan Tea Act, 1950"), ("body:28", "Evidence Act, 1872")] := by decide +kernel
theorem instr_855_defrefs : defRefFaults instr_855 = [] := by decide +kernel
theorem instr_855_dup_secs : duplicateSectionKeys instr_855 = [] := by decide +kernel
theorem instr_855_dup_subs : duplicateSubPaths instr_855 = [] := by decide +kernel
theorem instr_855_body_gaps : bodySectionGaps instr_855 = [] := by decide +kernel

-- ORD-XXXIX-1962: Tea Plantations Labour Ordinance, 1962
def instr_856_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:adolescent", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:adult", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:child", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:day", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:tea plantation", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:week", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:worker", .inForce⟩, ⟨"j/i", .inForce⟩, ⟨"j/ii", .inForce⟩, ⟨"j/iii", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩]
def instr_856_defs : List String :=
  ["adolescent", "adult", "child", "day", "prescribed", "tea plantation", "week", "worker"]
def instr_856_internalRefs : List InternalRef :=
  [⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:11", "11", "2/c", 10, 4, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:19", "31", "", 30, 0, "body"⟩, ⟨"body:19", "19", "1/a", 18, 1, "body"⟩, ⟨"body:23", "24", "", 23, 3, "body"⟩, ⟨"body:26", "27", "", 26, 6, "body"⟩, ⟨"body:27", "27", "1", 26, 0, "body"⟩, ⟨"body:30", "27", "", 26, 6, "body"⟩, ⟨"body:30", "28", "", 27, 0, "body"⟩, ⟨"body:30", "27", "", 26, 6, "body"⟩, ⟨"body:31", "18", "", 17, 0, "body"⟩, ⟨"body:33", "10", "", 9, 0, "body"⟩, ⟨"body:34", "24", "", 23, 3, "body"⟩]
def instr_856_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1936", 84), ("body:3", "ACT-XLV-1860", 399), ("body:42", "ACT-XXV-1934", 550)]
def instr_856_defRefs : List (String × String × Nat) :=
  []
def instr_856 : Instr :=
  { code := "ORD-XXXIX-1962",
    title := "Tea Plantations Labour Ordinance, 1962",
    year := 1962,
    sections := instr_856_sections,
    defs := instr_856_defs,
    internalRefs := instr_856_internalRefs,
    externalRefs := instr_856_externalRefs,
    defRefs := instr_856_defRefs }
theorem instr_856_missing_sec : internalMissingSectionFaults instr_856 = [] := by decide +kernel
theorem instr_856_omitted_sec : internalOmittedSectionFaults instr_856 = [] := by decide +kernel
theorem instr_856_missing_sub : internalMissingSubFaults instr_856 = [] := by decide +kernel
theorem instr_856_omitted_sub : internalOmittedSubFaults instr_856 = [] := by decide +kernel
theorem instr_856_external : externalFaults statuteIndex statuteIndexTree instr_856 = [] := by decide +kernel
theorem instr_856_defrefs : defRefFaults instr_856 = [] := by decide +kernel
theorem instr_856_dup_secs : duplicateSectionKeys instr_856 = [] := by decide +kernel
theorem instr_856_dup_subs : duplicateSubPaths instr_856 = [("body:38", "a"), ("body:38", "b")] := by decide +kernel
theorem instr_856_body_gaps : bodySectionGaps instr_856 = [] := by decide +kernel

-- ACT-XIII-1885: Telegraphs Act, 1885
def instr_857_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"def:telegraph", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:telegraph officer", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:message", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:telegraph line", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:post", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:telegraph authority", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:local authority", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:works", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩]⟩,
   ⟨"body", "7A", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "19A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19B", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20A", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "25A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "25B", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "25C", .inForce, []⟩,
   ⟨"body", "25D", .inForce, []⟩,
   ⟨"body", "25E", .inForce, []⟩,
   ⟨"body", "25F", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "29A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "34", .omitted, []⟩]
def instr_857_defs : List String :=
  ["telegraph", "telegraph officer", "message", "telegraph line", "post", "telegraph authority", "local authority", "works"]
def instr_857_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:7", "7", "3/i", 6, 8, "body"⟩, ⟨"body:8", "4", "", 3, 5, "body"⟩, ⟨"body:10", "10", "c", 10, 3, "body"⟩, ⟨"body:12", "10", "c", 10, 3, "body"⟩, ⟨"body:12", "15", "", 15, 2, "body"⟩, ⟨"body:12", "12", "1", 12, 0, "body"⟩, ⟨"body:14", "14", "a", 14, 1, "body"⟩, ⟨"body:15", "10", "c", 10, 3, "body"⟩, ⟨"body:15", "12", "", 12, 4, "body"⟩, ⟨"body:15", "13", "", 13, 0, "body"⟩, ⟨"body:16", "10", "", 10, 5, "body"⟩, ⟨"body:16", "16", "1", 16, 0, "body"⟩, ⟨"body:16", "16", "3", 16, 2, "body"⟩, ⟨"body:16", "16", "3", 16, 2, "body"⟩, ⟨"body:16", "16", "4", 16, 3, "body"⟩, ⟨"body:17", "10", "d", 10, 4, "body"⟩, ⟨"body:17", "17", "2", 17, 2, "body"⟩, ⟨"body:18", "18", "1", 18, 0, "body"⟩, ⟨"body:19A", "19A", "1", 20, 0, "body"⟩, ⟨"body:19A", "19A", "1", 20, 0, "body"⟩, ⟨"body:19B", "4", "", 3, 5, "body"⟩, ⟨"body:19B", "19A", "", 20, 3, "body"⟩, ⟨"body:19B", "19A", "1", 20, 0, "body"⟩, ⟨"body:20", "4", "", 3, 5, "body"⟩, ⟨"body:20A", "4", "", 3, 5, "body"⟩, ⟨"body:22", "6", "", 5, 0, "body"⟩, ⟨"body:24", "23", "", 26, 4, "body"⟩, ⟨"body:24", "23", "", 26, 4, "body"⟩, ⟨"body:25A", "25", "", 28, 3, "body"⟩, ⟨"body:25A", "19A", "1", 20, 0, "body"⟩, ⟨"body:25F", "25B", "", 30, 1, "body"⟩, ⟨"body:33", "33", "2", 43, 1, "body"⟩]
def instr_857_externalRefs : List (String × String × Nat) :=
  [("body:16", "ACT-XLV-1860", 399), ("body:20", "ACT-V-1898", 164), ("body:25B", "ACT-XLV-1860", 399), ("body:25E", "ACT-V-1898", 164), ("body:31", "ACT-XLV-1860", 399), ("body:31", "ACT-XLV-1860", 399), ("body:31", "ACT-XLV-1860", 399), ("body:31", "ACT-XLV-1860", 399), ("body:31", "ACT-XLV-1860", 399)]
def instr_857_defRefs : List (String × String × Nat) :=
  []
def instr_857 : Instr :=
  { code := "ACT-XIII-1885",
    title := "Telegraphs Act, 1885",
    year := 1885,
    sections := instr_857_sections,
    defs := instr_857_defs,
    internalRefs := instr_857_internalRefs,
    externalRefs := instr_857_externalRefs,
    defRefs := instr_857_defRefs }
theorem instr_857_missing_sec : internalMissingSectionFaults instr_857 = [] := by decide +kernel
theorem instr_857_omitted_sec : internalOmittedSectionFaults instr_857 = [] := by decide +kernel
theorem instr_857_missing_sub : internalMissingSubFaults instr_857 = [] := by decide +kernel
theorem instr_857_omitted_sub : internalOmittedSubFaults instr_857 = [] := by decide +kernel
theorem instr_857_external : externalFaults statuteIndex statuteIndexTree instr_857 = [] := by decide +kernel
theorem instr_857_defrefs : defRefFaults instr_857 = [] := by decide +kernel
theorem instr_857_dup_secs : duplicateSectionKeys instr_857 = [] := by decide +kernel
theorem instr_857_dup_subs : duplicateSubPaths instr_857 = [] := by decide +kernel
theorem instr_857_body_gaps : bodySectionGaps instr_857 = [] := by decide +kernel

-- ACT-X-1992: Terrorist Affected Areas (Special Courts) Act, 1992
def instr_858_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Civil armed forces", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Notification", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:Public Prosecutor", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:Schedule offence", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:Special Court", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:terrorist affected area", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:Zone", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/a", .inForce⟩, ⟨"10/b", .inForce⟩, ⟨"10/prov", .inForce⟩, ⟨"10/expl", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"12/prov", .inForce⟩, ⟨"13", .inForce⟩, ⟨"13/prov", .inForce⟩, ⟨"14", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, []⟩,
   ⟨"sch1", "9", .inForce, []⟩]
def instr_858_defs : List String :=
  ["Code", "Government", "Civil armed forces", "Notification", "Public Prosecutor", "Schedule offence", "Special Court", "terrorist affected area", "Zone"]
def instr_858_internalRefs : List InternalRef :=
  [⟨"body:2", "12", "", 11, 3, "body"⟩, ⟨"body:2", "6", "", 5, 7, "body"⟩, ⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "4", "1/a", 3, 1, "body"⟩, ⟨"body:5", "4", "1/c", 3, 3, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:9", "6", "2", 5, 3, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "2", 8, 1, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:13", "10", "1", 9, 0, "body"⟩, ⟨"body:13", "10", "", 9, 4, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:13", "13", "4", 12, 4, "body"⟩, ⟨"body:13", "13", "5", 12, 6, "body"⟩, ⟨"body:13", "13", "10/a", 12, 12, "body"⟩, ⟨"body:13", "13", "10", 12, 11, "body"⟩, ⟨"body:13", "13", "10", 12, 11, "body"⟩, ⟨"body:13", "13", "10", 12, 11, "body"⟩, ⟨"body:14", "14", "2", 13, 2, "body"⟩, ⟨"body:14", "14", "2", 13, 2, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:24", "24", "1", 23, 0, "body"⟩, ⟨"body:25", "25", "3", 24, 2, "body"⟩, ⟨"body:25", "25", "2", 24, 1, "body"⟩]
def instr_858_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:24", "Suppression of the Terrorist Activities (Special Courts) Act, 1975", 962), ("body:25", "ACT-XLV-1860", 399), ("body:25", "ACT-XLV-1860", 399), ("body:25", "ACT-XLV-1860", 399), ("body:25", "ACT-XLV-1860", 399), ("body:25", "ACT-XLV-1860", 399), ("body:25", "ACT-XLV-1860", 399), ("sch1:1", "ACT-XLV-1860", 399), ("sch1:2", "ACT-XIII-1885", 320), ("sch1:3", "ACT-IX-1890", 104), ("sch1:3", "ACT-IX-1890", 104), ("sch1:3", "ACT-IX-1890", 104), ("sch1:4", "ACT-VI-1908", 195), ("sch1:5", "ACT-XI-1878", 280), ("sch1:6", "ORD-XX-1965", 855), ("sch1:7", "ACT-VII-1974", 224), ("sch1:8", "ACT-XXI-1991", 500)]
def instr_858_defRefs : List (String × String × Nat) :=
  []
def instr_858 : Instr :=
  { code := "ACT-X-1992",
    title := "Terrorist Affected Areas (Special Courts) Act, 1992",
    year := 1992,
    sections := instr_858_sections,
    defs := instr_858_defs,
    internalRefs := instr_858_internalRefs,
    externalRefs := instr_858_externalRefs,
    defRefs := instr_858_defRefs }
theorem instr_858_missing_sec : internalMissingSectionFaults instr_858 = [] := by decide +kernel
theorem instr_858_omitted_sec : internalOmittedSectionFaults instr_858 = [] := by decide +kernel
theorem instr_858_missing_sub : internalMissingSubFaults instr_858 = [] := by decide +kernel
theorem instr_858_omitted_sub : internalOmittedSubFaults instr_858 = [] := by decide +kernel
theorem instr_858_external : externalFaults statuteIndex statuteIndexTree instr_858 = [("body:24", "Suppression of the Terrorist Activities (Special Courts) Act, 1975")] := by decide +kernel
theorem instr_858_defrefs : defRefFaults instr_858 = [] := by decide +kernel
theorem instr_858_dup_secs : duplicateSectionKeys instr_858 = [] := by decide +kernel
theorem instr_858_dup_subs : duplicateSubPaths instr_858 = [] := by decide +kernel
theorem instr_858_body_gaps : bodySectionGaps instr_858 = [] := by decide +kernel

-- ACT-XXXV-1964: The Family Courts Act, 1964
def instr_859_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Family Court", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:party", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/expl", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"1B/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"bb", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17A", .inForce, []⟩,
   ⟨"body", "17B", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "21A", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "25A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2B", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "25B", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6A", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"sch1", "partI/1", .inForce, []⟩,
   ⟨"sch1", "partI/2", .inForce, []⟩,
   ⟨"sch1", "partI/3", .inForce, []⟩,
   ⟨"sch1", "partI/4", .inForce, []⟩,
   ⟨"sch1", "partI/5", .inForce, []⟩,
   ⟨"sch1", "partI/6", .inForce, []⟩,
   ⟨"sch1", "partI/6A", .inForce, []⟩,
   ⟨"sch1", "partI/7", .inForce, []⟩,
   ⟨"sch1", "partI/8", .inForce, []⟩,
   ⟨"sch1", "partI/9", .inForce, []⟩,
   ⟨"sch1", "partII", .inForce, []⟩]
def instr_859_defs : List String :=
  ["Family Court", "Government", "party", "prescribed"]
def instr_859_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:7", "7", "3", 6, 3, "body"⟩, ⟨"body:8", "7", "2", 6, 1, "body"⟩, ⟨"body:8", "7", "2", 6, 1, "body"⟩, ⟨"body:8", "8", "1/b", 7, 2, "body"⟩, ⟨"body:8", "8", "1/b", 7, 2, "body"⟩, ⟨"body:8", "8", "1/c", 7, 3, "body"⟩, ⟨"body:8", "8", "1/c", 7, 3, "body"⟩, ⟨"body:8", "8", "1/b", 7, 2, "body"⟩, ⟨"body:9", "8", "1/a", 7, 1, "body"⟩, ⟨"body:9", "10", "4", 9, 3, "body"⟩, ⟨"body:9", "8", "4", 7, 6, "body"⟩, ⟨"body:9", "8", "1/b", 7, 2, "body"⟩, ⟨"body:9", "8", "1/c", 7, 3, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "2", 8, 4, "body"⟩, ⟨"body:9", "9", "6", 8, 11, "body"⟩, ⟨"body:9", "9", "7", 8, 12, "body"⟩, ⟨"body:11", "11", "3", 10, 2, "body"⟩, ⟨"body:14", "14", "1", 14, 0, "body"⟩, ⟨"body:17", "10", "", 9, 5, "body"⟩, ⟨"body:17", "11", "", 10, 7, "body"⟩]
def instr_859_externalRefs : List (String × String × Nat) :=
  [("body:1", "ACT-VIII-1890", 240), ("body:1", "ACT-VIII-1890", 240), ("body:2", "ORD-VIII-1961", 768), ("body:2", "ACT-V-1908", 165), ("body:5", "ORD-VIII-1961", 768), ("body:5", "ORD-XLIV-1961", 821), ("body:5", "ACT-V-1898", 164), ("body:8", "ACT-V-1908", 165), ("body:8", "ACT-V-1908", 165), ("body:14", "ACT-VIII-1939", 245), ("body:15", "ACT-V-1908", 165), ("body:17", "PO-X-1984", 961), ("body:17", "ACT-V-1908", 165), ("body:17", "ACT-X-1873", 257), ("body:17", "ACT-X-1873", 257), ("body:19", "ACT-VII-1870", 214), ("body:21", "ORD-VIII-1961", 768), ("body:23", "ORD-VIII-1961", 768), ("body:23", "ORD-VIII-1961", 768), ("body:24", "ORD-VIII-1961", 768), ("body:24", "ORD-VIII-1961", 768), ("body:25", "ACT-VIII-1890", 240), ("sch1:partII", "ACT-XLV-1860", 399), ("sch1:partII", "ACT-XLV-1860", 399), ("sch1:partII", "ACT-XLV-1860", 399), ("sch1:partII", "ACT-XLV-1860", 399), ("sch1:partII", "ACT-XLV-1860", 399), ("sch1:partII", "ACT-XLV-1860", 399), ("sch1:partII", "ACT-XLV-1860", 399), ("sch1:partII", "ACT-XLV-1860", 399), ("sch1:partII", "ACT-XLV-1860", 399), ("sch1:partII", "ACT-XLV-1860", 399)]
def instr_859_defRefs : List (String × String × Nat) :=
  []
def instr_859 : Instr :=
  { code := "ACT-XXXV-1964",
    title := "The Family Courts Act, 1964",
    year := 1964,
    sections := instr_859_sections,
    defs := instr_859_defs,
    internalRefs := instr_859_internalRefs,
    externalRefs := instr_859_externalRefs,
    defRefs := instr_859_defRefs }
theorem instr_859_missing_sec : internalMissingSectionFaults instr_859 = [] := by decide +kernel
theorem instr_859_omitted_sec : internalOmittedSectionFaults instr_859 = [] := by decide +kernel
theorem instr_859_missing_sub : internalMissingSubFaults instr_859 = [] := by decide +kernel
theorem instr_859_omitted_sub : internalOmittedSubFaults instr_859 = [] := by decide +kernel
theorem instr_859_external : externalFaults statuteIndex statuteIndexTree instr_859 = [] := by decide +kernel
theorem instr_859_defrefs : defRefFaults instr_859 = [] := by decide +kernel
theorem instr_859_dup_secs : duplicateSectionKeys instr_859 = [] := by decide +kernel
theorem instr_859_dup_subs : duplicateSubPaths instr_859 = [] := by decide +kernel
theorem instr_859_body_gaps : bodySectionGaps instr_859 = [] := by decide +kernel

-- ACT-XIII-2024: The International Islamic Institute for Peace (IIIP) Act, 2024
def instr_860_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:Academic Council", .inForce⟩, ⟨"def:Act", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"def:Chancellor", .inForce⟩, ⟨"def:College or School", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"def:Controller", .inForce⟩, ⟨"def:Dean", .inForce⟩, ⟨"def:Department", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"def:Faculty", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"def:Head of the department", .inForce⟩, ⟨"def:Institute", .inForce⟩, ⟨"def:Prescribed", .inForce⟩, ⟨"def:Registrar", .inForce⟩, ⟨"def:Representation Committee", .inForce⟩, ⟨"def:Review Panel", .inForce⟩, ⟨"def:Senate", .inForce⟩, ⟨"def:Syndicate", .inForce⟩, ⟨"def:Teacher", .inForce⟩, ⟨"def:Treasurer", .inForce⟩, ⟨"def:Vice-Chancellor", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"7/e", .inForce⟩, ⟨"7/f", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"c", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_860_sections_1 : List Section :=
  [⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"sch1", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"sch1", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"sch1", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩]
def instr_860_sections : List Section :=
  instr_860_sections_0 ++ (instr_860_sections_1)
def instr_860_defs : List String :=
  ["Academic Council", "Act", "Authority", "Board", "Chancellor", "College or School", "Commission", "Controller", "Dean", "Department", "Director", "Faculty", "Government", "Head of the department", "Institute", "Prescribed", "Registrar", "Representation Committee", "Review Panel", "Senate", "Syndicate", "Teacher", "Treasurer", "Vice-Chancellor"]
def instr_860_internalRefs : List InternalRef :=
  [⟨"body:9", "19", "", 18, 11, "body"⟩, ⟨"body:21", "21", "2", 20, 1, "body"⟩]
def instr_860_externalRefs : List (String × String × Nat) :=
  [("body:2", "International Islamic Institute for Peace Act 2021", 962), ("body:2", "ORD-LIII-2002", 717), ("body:3", "ORD-LIII-2002", 717)]
def instr_860_defRefs : List (String × String × Nat) :=
  []
def instr_860 : Instr :=
  { code := "ACT-XIII-2024",
    title := "The International Islamic Institute for Peace (IIIP) Act, 2024",
    year := 2024,
    sections := instr_860_sections,
    defs := instr_860_defs,
    internalRefs := instr_860_internalRefs,
    externalRefs := instr_860_externalRefs,
    defRefs := instr_860_defRefs }
theorem instr_860_missing_sec : internalMissingSectionFaults instr_860 = [] := by decide +kernel
theorem instr_860_omitted_sec : internalOmittedSectionFaults instr_860 = [] := by decide +kernel
theorem instr_860_missing_sub : internalMissingSubFaults instr_860 = [] := by decide +kernel
theorem instr_860_omitted_sub : internalOmittedSubFaults instr_860 = [] := by decide +kernel
theorem instr_860_external : externalFaults statuteIndex statuteIndexTree instr_860 = [("body:2", "International Islamic Institute for Peace Act 2021")] := by decide +kernel
theorem instr_860_defrefs : defRefFaults instr_860 = [] := by decide +kernel
theorem instr_860_dup_secs : duplicateSectionKeys instr_860 = [] := by decide +kernel
def instr_860_dup_subs_expected_0 : List (String × String) := [("body:19", "c")]
theorem instr_860_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_860_sections_0, [], [], [], []⟩ = instr_860_dup_subs_expected_0 := by decide +kernel
def instr_860_dup_subs_expected_1 : List (String × String) := [("body:28", "1/c")]
theorem instr_860_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_860_sections_1, [], [], [], []⟩ = instr_860_dup_subs_expected_1 := by decide +kernel
theorem instr_860_dup_subs : duplicateSubPaths instr_860 = instr_860_dup_subs_expected_0 ++ (instr_860_dup_subs_expected_1) := ((splitDupSub instr_860_sections_0 (instr_860_sections_1)).trans (appEq instr_860_dup_subs_0 instr_860_dup_subs_1))
theorem instr_860_body_gaps : bodySectionGaps instr_860 = [] := by decide +kernel

-- ACT-II-1901: Tolls (Army and Air Force) Act, 1901
def instr_861_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:authorised followers", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:carriage", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:ferry", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:horse", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Irregular Corps", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Pakistan Reserve Forces", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:landing-place", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:public authority", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:tolls", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩, ⟨"e", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"k/i", .inForce⟩, ⟨"k/ii", .inForce⟩, ⟨"k/iii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .repealed, []⟩]
def instr_861_defs : List String :=
  ["authorised followers", "carriage", "ferry", "horse", "Irregular Corps", "Pakistan Reserve Forces", "landing-place", "public authority", "tolls"]
def instr_861_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "d", 2, 5, "body"⟩, ⟨"body:3", "3", "e", 2, 9, "body"⟩, ⟨"body:3", "3", "g", 2, 13, "body"⟩, ⟨"body:3", "3", "j", 2, 16, "body"⟩, ⟨"body:5", "3", "", 2, 23, "body"⟩, ⟨"body:5", "4", "", 3, 5, "body"⟩]
def instr_861_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IX-1890", 104), ("body:2", "ACT-XLVII-1950", 406), ("body:2", "ACT-IX-1890", 104), ("body:2", "ACT-IV-1969", 87)]
def instr_861_defRefs : List (String × String × Nat) :=
  []
def instr_861 : Instr :=
  { code := "ACT-II-1901",
    title := "Tolls (Army and Air Force) Act, 1901",
    year := 1901,
    sections := instr_861_sections,
    defs := instr_861_defs,
    internalRefs := instr_861_internalRefs,
    externalRefs := instr_861_externalRefs,
    defRefs := instr_861_defRefs }
theorem instr_861_missing_sec : internalMissingSectionFaults instr_861 = [] := by decide +kernel
theorem instr_861_omitted_sec : internalOmittedSectionFaults instr_861 = [] := by decide +kernel
theorem instr_861_missing_sub : internalMissingSubFaults instr_861 = [] := by decide +kernel
theorem instr_861_omitted_sub : internalOmittedSubFaults instr_861 = [] := by decide +kernel
theorem instr_861_external : externalFaults statuteIndex statuteIndexTree instr_861 = [] := by decide +kernel
theorem instr_861_defrefs : defRefFaults instr_861 = [] := by decide +kernel
theorem instr_861_dup_secs : duplicateSectionKeys instr_861 = [] := by decide +kernel
theorem instr_861_dup_subs : duplicateSubPaths instr_861 = [] := by decide +kernel
theorem instr_861_body_gaps : bodySectionGaps instr_861 = [] := by decide +kernel

-- ACT-VIII-1851: Tolls Act, 1851
def instr_862_sections : List Section :=
  [⟨"body", "1", .repealed, []⟩,
   ⟨"body", "1B", .omitted, []⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩]
def instr_862_defs : List String :=
  []
def instr_862_internalRefs : List InternalRef :=
  []
def instr_862_externalRefs : List (String × String × Nat) :=
  [("body:9", "Devolution Act, 1920", 962)]
def instr_862_defRefs : List (String × String × Nat) :=
  []
def instr_862 : Instr :=
  { code := "ACT-VIII-1851",
    title := "Tolls Act, 1851",
    year := 1851,
    sections := instr_862_sections,
    defs := instr_862_defs,
    internalRefs := instr_862_internalRefs,
    externalRefs := instr_862_externalRefs,
    defRefs := instr_862_defRefs }
theorem instr_862_missing_sec : internalMissingSectionFaults instr_862 = [] := by decide +kernel
theorem instr_862_omitted_sec : internalOmittedSectionFaults instr_862 = [] := by decide +kernel
theorem instr_862_missing_sub : internalMissingSubFaults instr_862 = [] := by decide +kernel
theorem instr_862_omitted_sub : internalOmittedSubFaults instr_862 = [] := by decide +kernel
theorem instr_862_external : externalFaults statuteIndex statuteIndexTree instr_862 = [("body:9", "Devolution Act, 1920")] := by decide +kernel
theorem instr_862_defrefs : defRefFaults instr_862 = [] := by decide +kernel
theorem instr_862_dup_secs : duplicateSectionKeys instr_862 = [] := by decide +kernel
theorem instr_862_dup_subs : duplicateSubPaths instr_862 = [] := by decide +kernel
theorem instr_862_body_gaps : bodySectionGaps instr_862 = [] := by decide +kernel

-- ACT-XXVIII-2022: Torture and Custodial Death (Prevention and Punishment) Act, 2022
def instr_863_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Agency", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:complaint", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:complainant", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:concerned division", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:custody", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:degrading treatment", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:custodial death", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:custodial rape", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:malafide complaint", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:torture", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:aggrieved person", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩]
def instr_863_defs : List String :=
  ["Agency", "Code", "complaint", "complainant", "concerned division", "custody", "degrading treatment", "custodial death", "custodial rape", "Government", "malafide complaint", "torture", "aggrieved person"]
def instr_863_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:7", "7", "3", 6, 2, "body"⟩, ⟨"body:11", "8", "", 7, 1, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩]
def instr_863_externalRefs : List (String × String × Nat) :=
  [("body:2", "Federal Investigation Act, 1974", 962), ("body:2", "ACT-V-1898", 164), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-XLV-1860", 399), ("body:5", "ACT-VIII-1975", 248), ("body:8", "ACT-XLV-1860", 399), ("body:9", "ACT-XLV-1860", 399)]
def instr_863_defRefs : List (String × String × Nat) :=
  []
def instr_863 : Instr :=
  { code := "ACT-XXVIII-2022",
    title := "Torture and Custodial Death (Prevention and Punishment) Act, 2022",
    year := 2022,
    sections := instr_863_sections,
    defs := instr_863_defs,
    internalRefs := instr_863_internalRefs,
    externalRefs := instr_863_externalRefs,
    defRefs := instr_863_defRefs }
theorem instr_863_missing_sec : internalMissingSectionFaults instr_863 = [] := by decide +kernel
theorem instr_863_omitted_sec : internalOmittedSectionFaults instr_863 = [] := by decide +kernel
theorem instr_863_missing_sub : internalMissingSubFaults instr_863 = [] := by decide +kernel
theorem instr_863_omitted_sub : internalOmittedSubFaults instr_863 = [] := by decide +kernel
theorem instr_863_external : externalFaults statuteIndex statuteIndexTree instr_863 = [("body:2", "Federal Investigation Act, 1974")] := by decide +kernel
theorem instr_863_defrefs : defRefFaults instr_863 = [] := by decide +kernel
theorem instr_863_dup_secs : duplicateSectionKeys instr_863 = [] := by decide +kernel
theorem instr_863_dup_subs : duplicateSubPaths instr_863 = [] := by decide +kernel
theorem instr_863_body_gaps : bodySectionGaps instr_863 = [] := by decide +kernel

-- ACT-III-2024: Toshakhana (Management and Regulation) Act, 2024
def instr_864_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Toshakhana", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:public office holder", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_864_defs : List String :=
  ["Government", "Toshakhana", "public office holder", "prescribed", "rules"]
def instr_864_internalRefs : List InternalRef :=
  []
def instr_864_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-VII-1970", 764)]
def instr_864_defRefs : List (String × String × Nat) :=
  []
def instr_864 : Instr :=
  { code := "ACT-III-2024",
    title := "Toshakhana (Management and Regulation) Act, 2024",
    year := 2024,
    sections := instr_864_sections,
    defs := instr_864_defs,
    internalRefs := instr_864_internalRefs,
    externalRefs := instr_864_externalRefs,
    defRefs := instr_864_defRefs }
theorem instr_864_missing_sec : internalMissingSectionFaults instr_864 = [] := by decide +kernel
theorem instr_864_omitted_sec : internalOmittedSectionFaults instr_864 = [] := by decide +kernel
theorem instr_864_missing_sub : internalMissingSubFaults instr_864 = [] := by decide +kernel
theorem instr_864_omitted_sub : internalOmittedSubFaults instr_864 = [] := by decide +kernel
theorem instr_864_external : externalFaults statuteIndex statuteIndexTree instr_864 = [] := by decide +kernel
theorem instr_864_defrefs : defRefFaults instr_864 = [] := by decide +kernel
theorem instr_864_dup_secs : duplicateSectionKeys instr_864 = [] := by decide +kernel
theorem instr_864_dup_subs : duplicateSubPaths instr_864 = [] := by decide +kernel
theorem instr_864_body_gaps : bodySectionGaps instr_864 = [] := by decide +kernel

-- ACT-III-2013: Trade Development authority of Pakistan Act, 2013
def instr_865_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Chief Executive", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:civil servant", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Commerce and Trade Group", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Commerce and Trade Group officer", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:committee", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:critical success factors", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Directors-General", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:EMDF", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:EMDF Board", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:employee", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Executive Committee", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:exporter", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Export Promotion Bureau", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:key performance indicators", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:private sector person", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:resolution", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"y", .inForce⟩, ⟨"def:Secretary", .inForce⟩, ⟨"z", .inForce⟩, ⟨"def:sectoral", .inForce⟩, ⟨"za", .inForce⟩, ⟨"def:supply chain management", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"8/d", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/ii", .inForce⟩, ⟨"5/iii", .inForce⟩, ⟨"5/iv", .inForce⟩, ⟨"5/v", .inForce⟩, ⟨"5/vi", .inForce⟩, ⟨"5/vii", .inForce⟩, ⟨"5/viii", .inForce⟩, ⟨"5/ix", .inForce⟩, ⟨"5/x", .inForce⟩, ⟨"5/xi", .inForce⟩, ⟨"5/xii", .inForce⟩, ⟨"5/xiii", .inForce⟩, ⟨"5/xiv", .inForce⟩, ⟨"5/xv", .inForce⟩, ⟨"5/xvi", .inForce⟩, ⟨"5/xvii", .inForce⟩, ⟨"5/xviii", .inForce⟩, ⟨"5/xix", .inForce⟩, ⟨"5/xx", .inForce⟩, ⟨"5/xxi", .inForce⟩, ⟨"5/xxii", .inForce⟩, ⟨"5/xxiii", .inForce⟩, ⟨"5/xxiv", .inForce⟩, ⟨"5/xxv", .inForce⟩, ⟨"5/xxvi", .inForce⟩, ⟨"5/xxvii", .inForce⟩, ⟨"5/xxviii", .inForce⟩, ⟨"5/xxix", .inForce⟩, ⟨"5/xxix/a", .inForce⟩, ⟨"5/xxix/b", .inForce⟩, ⟨"5/xxix/c", .inForce⟩, ⟨"5/xxix/d", .inForce⟩, ⟨"5/xxix/e", .inForce⟩, ⟨"5/xxix/xxx", .inForce⟩, ⟨"5/xxxi", .inForce⟩, ⟨"5/xxxii", .inForce⟩, ⟨"5/xxxiii", .inForce⟩, ⟨"5/xxxiv", .inForce⟩, ⟨"5/xxxv", .inForce⟩, ⟨"5/xxxvi", .inForce⟩, ⟨"5/xxxvii", .inForce⟩, ⟨"5/xxxviii", .inForce⟩, ⟨"5/xxxix", .inForce⟩, ⟨"5/xl", .inForce⟩, ⟨"5/xli", .inForce⟩, ⟨"5/xlii", .inForce⟩, ⟨"5/xliii", .inForce⟩, ⟨"5/xliv", .inForce⟩, ⟨"5/xlv", .inForce⟩, ⟨"5/xlvi", .inForce⟩, ⟨"5/xlvii", .inForce⟩, ⟨"5/xlviii", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_865_sections_1 : List Section :=
  [⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩, ⟨"u", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩]
def instr_865_sections : List Section :=
  instr_865_sections_0 ++ (instr_865_sections_1)
def instr_865_defs : List String :=
  ["Authority", "Board", "Chairman", "Chief Executive", "civil servant", "Commerce and Trade Group", "Commerce and Trade Group officer", "committee", "critical success factors", "Directors-General", "EMDF", "EMDF Board", "employee", "Executive Committee", "exporter", "Export Promotion Bureau", "Fund", "key performance indicators", "member", "prescribed", "private sector person", "regulations", "resolution", "rules", "Secretary", "sectoral", "supply chain management"]
def instr_865_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 5, "body"⟩, ⟨"body:2", "12", "", 11, 24, "body"⟩, ⟨"body:2", "5", "", 4, 5, "body"⟩, ⟨"body:2", "15", "", 14, 2, "body"⟩, ⟨"body:2", "12", "8", 11, 18, "body"⟩, ⟨"body:2", "23", "", 22, 10, "body"⟩, ⟨"body:2", "6", "", 5, 5, "body"⟩, ⟨"body:8", "8", "2", 7, 6, "body"⟩, ⟨"body:9", "9", "2", 8, 1, "body"⟩, ⟨"body:15", "15", "2", 14, 1, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:16", "16", "2", 15, 1, "body"⟩, ⟨"body:16", "16", "7", 15, 8, "body"⟩, ⟨"body:16", "16", "8", 15, 9, "body"⟩, ⟨"body:16", "16", "9", 15, 12, "body"⟩, ⟨"body:16", "16", "5", 15, 6, "body"⟩, ⟨"body:16", "16", "8/a", 15, 10, "body"⟩, ⟨"body:16", "16", "8", 15, 9, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:18", "12", "6", 11, 16, "body"⟩, ⟨"body:18", "12", "7", 11, 17, "body"⟩, ⟨"body:19", "18", "", 17, 5, "body"⟩, ⟨"body:19", "18", "", 17, 5, "body"⟩, ⟨"body:19", "19", "2", 18, 1, "body"⟩, ⟨"body:21", "21", "5/xiiv", 20, 58, "body"⟩, ⟨"body:25", "25", "4", 24, 8, "body"⟩, ⟨"body:26", "26", "3", 25, 2, "body"⟩, ⟨"body:26", "26", "3", 25, 2, "body"⟩, ⟨"body:28", "28", "2", 27, 1, "body"⟩, ⟨"body:37", "8", "2", 7, 6, "body"⟩, ⟨"body:37", "8", "3", 7, 7, "body"⟩, ⟨"body:37", "8", "4", 7, 8, "body"⟩, ⟨"body:37", "8", "2", 7, 6, "body"⟩, ⟨"body:37", "8", "3", 7, 7, "body"⟩, ⟨"body:37", "8", "4", 7, 8, "body"⟩, ⟨"body:37", "37", "d", 36, 3, "body"⟩, ⟨"body:37", "37", "d", 36, 3, "body"⟩, ⟨"body:37", "37", "d", 36, 3, "body"⟩, ⟨"body:37", "37", "n", 36, 13, "body"⟩, ⟨"body:39", "39", "b", 38, 1, "body"⟩]
def instr_865_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-LXXI-1973", 151), ("body:31", "ACT-XLV-1860", 399)]
def instr_865_defRefs : List (String × String × Nat) :=
  [("body:37", "Export Promotion Bureau", 15)]
def instr_865 : Instr :=
  { code := "ACT-III-2013",
    title := "Trade Development authority of Pakistan Act, 2013",
    year := 2013,
    sections := instr_865_sections,
    defs := instr_865_defs,
    internalRefs := instr_865_internalRefs,
    externalRefs := instr_865_externalRefs,
    defRefs := instr_865_defRefs }
theorem instr_865_missing_sec : internalMissingSectionFaults instr_865 = [] := by decide +kernel
theorem instr_865_omitted_sec : internalOmittedSectionFaults instr_865 = [] := by decide +kernel
theorem instr_865_missing_sub : internalMissingSubFaults instr_865 = [("body:21", "21", "5/xiiv")] := by decide +kernel
theorem instr_865_omitted_sub : internalOmittedSubFaults instr_865 = [] := by decide +kernel
theorem instr_865_external : externalFaults statuteIndex statuteIndexTree instr_865 = [] := by decide +kernel
theorem instr_865_defrefs : defRefFaults instr_865 = [] := by decide +kernel
theorem instr_865_dup_secs : duplicateSectionKeys instr_865 = [] := by decide +kernel
def instr_865_dup_subs_expected_0 : List (String × String) := []
theorem instr_865_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_865_sections_0, [], [], [], []⟩ = instr_865_dup_subs_expected_0 := by decide +kernel
def instr_865_dup_subs_expected_1 : List (String × String) := []
theorem instr_865_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_865_sections_1, [], [], [], []⟩ = instr_865_dup_subs_expected_1 := by decide +kernel
theorem instr_865_dup_subs : duplicateSubPaths instr_865 = instr_865_dup_subs_expected_0 ++ (instr_865_dup_subs_expected_1) := ((splitDupSub instr_865_sections_0 (instr_865_sections_1)).trans (appEq instr_865_dup_subs_0 instr_865_dup_subs_1))
theorem instr_865_body_gaps : bodySectionGaps instr_865 = [] := by decide +kernel

-- ACT-LVI-2023: Trade Dispute Resolution Act, 2022
def instr_866_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:arbitration", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:arbitration agreement", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:arbitrator", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:black-listed party", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:commercial bench", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:TDRC", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:complaint", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:conciliation", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:conciliator", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:costs of arbitration", .inForce⟩, ⟨"11", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"12", .inForce⟩, ⟨"def:dispute", .inForce⟩, ⟨"13", .inForce⟩, ⟨"def:division concerned", .inForce⟩, ⟨"14", .inForce⟩, ⟨"def:e-commerce", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"def:expert", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"def:freeze", .inForce⟩, ⟨"19", .inForce⟩, ⟨"def:goods", .inForce⟩, ⟨"20", .inForce⟩, ⟨"def:guidelines", .inForce⟩, ⟨"21", .inForce⟩, ⟨"def:ICC", .inForce⟩, ⟨"22", .inForce⟩, ⟨"def:interim determination", .inForce⟩, ⟨"23", .inForce⟩, ⟨"24", .inForce⟩, ⟨"25", .inForce⟩, ⟨"def:judgment", .inForce⟩, ⟨"26", .inForce⟩, ⟨"def:list of black-listed parties", .inForce⟩, ⟨"27", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"28", .inForce⟩, ⟨"def:New York Convention", .inForce⟩, ⟨"29", .inForce⟩, ⟨"def:parties", .inForce⟩, ⟨"30", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"31", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"32", .inForce⟩, ⟨"def:property", .inForce⟩, ⟨"33", .inForce⟩, ⟨"def:regional conciliation committee", .inForce⟩, ⟨"34", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"35", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"36", .inForce⟩, ⟨"def:secretary", .inForce⟩, ⟨"37", .inForce⟩, ⟨"def:services", .inForce⟩, ⟨"38", .inForce⟩, ⟨"def:trade body", .inForce⟩, ⟨"39", .inForce⟩, ⟨"40", .inForce⟩, ⟨"def:UNCITRAL", .inForce⟩, ⟨"41", .inForce⟩, ⟨"def:UNCITRAL Conciliation Rules", .inForce⟩, ⟨"42", .inForce⟩, ⟨"def:UNCTAD", .inForce⟩, ⟨"43", .inForce⟩, ⟨"def:website", .inForce⟩, ⟨"44", .inForce⟩, ⟨"def:WIPO", .inForce⟩, ⟨"45", .inForce⟩, ⟨"def:WTO", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/b/vi", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_866_sections_1 : List Section :=
  [⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/d/i", .inForce⟩, ⟨"2/d/ii", .inForce⟩, ⟨"2/d/iii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, []⟩,
   ⟨"body", "63", .inForce, []⟩]
def instr_866_sections : List Section :=
  instr_866_sections_0 ++ (instr_866_sections_1)
def instr_866_defs : List String :=
  ["arbitration", "arbitration agreement", "arbitrator", "black-listed party", "commercial bench", "TDRC", "complaint", "conciliation", "conciliator", "costs of arbitration", "Chairman", "dispute", "division concerned", "e-commerce", "expert", "freeze", "goods", "guidelines", "ICC", "interim determination", "judgment", "list of black-listed parties", "member", "New York Convention", "parties", "person", "prescribed", "property", "regional conciliation committee", "regulations", "rules", "secretary", "services", "trade body", "UNCITRAL", "UNCITRAL Conciliation Rules", "UNCTAD", "website", "WIPO", "WTO"]
def instr_866_internalRefs : List InternalRef :=
  [⟨"body:2", "48", "", 47, 2, "body"⟩, ⟨"body:2", "48", "", 47, 2, "body"⟩, ⟨"body:2", "51", "", 50, 10, "body"⟩, ⟨"body:2", "36", "", 35, 0, "body"⟩, ⟨"body:2", "53", "", 52, 13, "body"⟩, ⟨"body:2", "43", "", 42, 6, "body"⟩, ⟨"body:2", "27", "", 26, 7, "body"⟩, ⟨"body:2", "3", "", 2, 4, "body"⟩, ⟨"body:3", "3", "2", 2, 1, "body"⟩, ⟨"body:8", "5", "1", 4, 0, "body"⟩, ⟨"body:11", "26", "", 25, 1, "body"⟩, ⟨"body:14", "10", "1", 9, 0, "body"⟩, ⟨"body:14", "14", "2", 13, 2, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:20", "20", "2", 19, 1, "body"⟩, ⟨"body:20", "20", "4", 19, 5, "body"⟩, ⟨"body:20", "20", "5", 19, 8, "body"⟩, ⟨"body:20", "20", "6", 19, 9, "body"⟩, ⟨"body:20", "20", "4/a", 19, 6, "body"⟩, ⟨"body:20", "20", "4", 19, 5, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:26", "60", "", 59, 0, "body"⟩, ⟨"body:26", "61", "", 60, 0, "body"⟩, ⟨"body:26", "62", "", 61, 0, "body"⟩, ⟨"body:28", "3", "", 2, 4, "body"⟩, ⟨"body:28", "29", "", 28, 5, "body"⟩, ⟨"body:28", "28", "1", 27, 0, "body"⟩, ⟨"body:29", "28", "", 27, 8, "body"⟩, ⟨"body:29", "29", "1", 28, 0, "body"⟩, ⟨"body:30", "28", "", 27, 8, "body"⟩, ⟨"body:30", "29", "", 28, 5, "body"⟩, ⟨"body:31", "33", "", 32, 15, "body"⟩, ⟨"body:32", "29", "", 28, 5, "body"⟩, ⟨"body:32", "33", "", 32, 15, "body"⟩, ⟨"body:32", "34", "", 33, 0, "body"⟩, ⟨"body:32", "29", "2/a", 28, 2, "body"⟩, ⟨"body:33", "52", "", 51, 0, "body"⟩, ⟨"body:33", "42", "", 41, 2, "body"⟩, ⟨"body:33", "48", "", 47, 2, "body"⟩, ⟨"body:33", "33", "1/a", 32, 1, "body"⟩, ⟨"body:33", "33", "1/c", 32, 3, "body"⟩, ⟨"body:33", "33", "1/d", 32, 7, "body"⟩, ⟨"body:33", "33", "1/d", 32, 7, "body"⟩, ⟨"body:33", "33", "1", 32, 0, "body"⟩, ⟨"body:33", "33", "2", 32, 8, "body"⟩, ⟨"body:33", "33", "3", 32, 9, "body"⟩, ⟨"body:34", "33", "1/i", 32, 15, "body"⟩, ⟨"body:34", "33", "1/ii", 32, 15, "body"⟩, ⟨"body:35", "3", "", 2, 4, "body"⟩, ⟨"body:35", "53", "", 52, 13, "body"⟩, ⟨"body:39", "29", "", 28, 5, "body"⟩, ⟨"body:42", "42", "1", 41, 0, "body"⟩, ⟨"body:43", "45", "", 44, 2, "body"⟩, ⟨"body:50", "3", "", 2, 4, "body"⟩, ⟨"body:50", "33", "", 32, 15, "body"⟩, ⟨"body:51", "3", "", 2, 4, "body"⟩, ⟨"body:52", "51", "", 50, 10, "body"⟩, ⟨"body:56", "56", "1", 55, 0, "body"⟩, ⟨"body:56", "56", "2", 55, 1, "body"⟩, ⟨"body:56", "56", "4", 55, 10, "body"⟩, ⟨"body:56", "56", "2", 55, 1, "body"⟩, ⟨"body:59", "58", "", 57, 2, "body"⟩]
def instr_866_externalRefs : List (String × String × Nat) :=
  [("body:2", "Exports (Control) Act, 1950", 962), ("body:2", "Pakistan by the Recognition and Enforcement (Arbitration Agreements and Foreign Arbitral Awards) Act, 2011", 962), ("body:2", "ACT-II-2013", 40), ("body:15", "ACT-V-2019-2", 186), ("body:22", "ACT-XLV-1860", 399), ("body:23", "ACT-X-1940", 265), ("body:25", "ACT-V-1908", 165), ("body:25", "ACT-XLV-1860", 399), ("body:25", "ACT-XLV-1860", 399), ("body:25", "ACT-V-1898", 164), ("body:47", "ACT-X-1940", 265), ("body:55", "ACT-V-1908", 165), ("body:56", "ACT-V-1908", 165), ("body:56", "ACT-V-2019-2", 186), ("body:63", "ACT-XXXIX-1950", 631), ("body:63", "ACT-XXXIX-1950", 631), ("body:63", "ACT-XXXIX-1950", 631)]
def instr_866_defRefs : List (String × String × Nat) :=
  []
def instr_866 : Instr :=
  { code := "ACT-LVI-2023",
    title := "Trade Dispute Resolution Act, 2022",
    year := 2022,
    sections := instr_866_sections,
    defs := instr_866_defs,
    internalRefs := instr_866_internalRefs,
    externalRefs := instr_866_externalRefs,
    defRefs := instr_866_defRefs }
theorem instr_866_missing_sec : internalMissingSectionFaults instr_866 = [] := by decide +kernel
theorem instr_866_omitted_sec : internalOmittedSectionFaults instr_866 = [] := by decide +kernel
theorem instr_866_missing_sub : internalMissingSubFaults instr_866 = [("body:34", "33", "1/i"), ("body:34", "33", "1/ii")] := by decide +kernel
theorem instr_866_omitted_sub : internalOmittedSubFaults instr_866 = [] := by decide +kernel
theorem instr_866_external : externalFaults statuteIndex statuteIndexTree instr_866 = [("body:2", "Exports (Control) Act, 1950"), ("body:2", "Pakistan by the Recognition and Enforcement (Arbitration Agreements and Foreign Arbitral Awards) Act, 2011")] := by decide +kernel
theorem instr_866_defrefs : defRefFaults instr_866 = [] := by decide +kernel
theorem instr_866_dup_secs : duplicateSectionKeys instr_866 = [] := by decide +kernel
def instr_866_dup_subs_expected_0 : List (String × String) := []
theorem instr_866_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_866_sections_0, [], [], [], []⟩ = instr_866_dup_subs_expected_0 := by decide +kernel
def instr_866_dup_subs_expected_1 : List (String × String) := []
theorem instr_866_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_866_sections_1, [], [], [], []⟩ = instr_866_dup_subs_expected_1 := by decide +kernel
theorem instr_866_dup_subs : duplicateSubPaths instr_866 = instr_866_dup_subs_expected_0 ++ (instr_866_dup_subs_expected_1) := ((splitDupSub instr_866_sections_0 (instr_866_sections_1)).trans (appEq instr_866_dup_subs_0 instr_866_dup_subs_1))
theorem instr_866_body_gaps : bodySectionGaps instr_866 = [] := by decide +kernel

-- ORD-XIX-2001: Trade Marks Ordinance, 2001
def instr_867_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"ia", .inForce⟩, ⟨"ib", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"x/a", .inForce⟩, ⟨"x/b", .inForce⟩, ⟨"x/c", .inForce⟩, ⟨"x/d", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .omitted⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xviii/a", .inForce⟩, ⟨"xviii/b", .inForce⟩, ⟨"xviii/c", .inForce⟩, ⟨"xviii/c/i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"ii/d", .inForce⟩, ⟨"ii/d/i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iii/e", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxa", .inForce⟩, ⟨"xxb", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiiia", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviia", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"xxxii/a", .inForce⟩, ⟨"xxxii/b", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"xxxv", .inForce⟩, ⟨"xxxvi", .inForce⟩, ⟨"xxxvii", .inForce⟩, ⟨"xxxviii", .inForce⟩, ⟨"xxxix", .inForce⟩, ⟨"xl", .inForce⟩, ⟨"xli", .inForce⟩, ⟨"xlii", .inForce⟩, ⟨"xliii", .inForce⟩, ⟨"xliv", .inForce⟩, ⟨"xlv", .inForce⟩, ⟨"xlvi", .inForce⟩, ⟨"xlvi/a", .inForce⟩, ⟨"xlvi/b", .inForce⟩, ⟨"xlvi/c", .inForce⟩, ⟨"xlvi/d", .inForce⟩, ⟨"xlvi/e", .inForce⟩, ⟨"xlvi/f", .inForce⟩, ⟨"xlvi/g", .inForce⟩, ⟨"xlvi/h", .inForce⟩, ⟨"xlvi/a", .inForce⟩, ⟨"xlvi/b", .inForce⟩, ⟨"xlvi/c", .inForce⟩, ⟨"xlvii", .inForce⟩, ⟨"xlviii", .inForce⟩, ⟨"xlix", .inForce⟩, ⟨"l", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"lii", .inForce⟩, ⟨"liii", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/c/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "10A", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/ii", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩]
def instr_867_sections_1 : List Section :=
  [⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩]
def instr_867_sections_2 : List Section :=
  [⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, []⟩,
   ⟨"body", "67", .inForce, [⟨"1", .inForce⟩, ⟨"def:unfair competition", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/d/iii", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"def:a manner contrary to honest industrial or commercial practice", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/b/i", .inForce⟩, ⟨"4/b/ii", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/a/i", .inForce⟩, ⟨"6/a/ii", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "79", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .omitted⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "81", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "82", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "85", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "86", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "87", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "88", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "89", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩]
def instr_867_sections_3 : List Section :=
  [⟨"body", "90", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, []⟩,
   ⟨"body", "92", .inForce, []⟩,
   ⟨"body", "92A", .inForce, []⟩,
   ⟨"body", "92B", .inForce, [⟨"i", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"def:real and effective industrial or commercial establishment", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:basic application", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:basic registration", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:common regulations", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:contracting organization", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:contracting party", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:contracting state", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:international application", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:international bureau", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:international registration", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:Madrid Agreement", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:Madrid Protocol", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:office of origin", .inForce⟩]⟩,
   ⟨"body", "92C", .inForce, []⟩,
   ⟨"body", "92D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "92G", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "92H", .inForce, []⟩,
   ⟨"body", "92I", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "93", .inForce, []⟩,
   ⟨"body", "94", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "95", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "96", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "97", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "98", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "99", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "100", .inForce, []⟩,
   ⟨"body", "101", .inForce, []⟩,
   ⟨"body", "102", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "103", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "104", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "105", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "106", .inForce, []⟩,
   ⟨"body", "107", .inForce, []⟩,
   ⟨"body", "108", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "109", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "110", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "111", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "112", .inForce, []⟩,
   ⟨"body", "113", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "114", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "115", .inForce, []⟩,
   ⟨"body", "116", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "117", .inForce, []⟩,
   ⟨"body", "118", .inForce, []⟩,
   ⟨"body", "119", .inForce, []⟩,
   ⟨"body", "120", .inForce, []⟩,
   ⟨"body", "121", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "122", .inForce, []⟩,
   ⟨"body", "123", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "124", .inForce, []⟩,
   ⟨"body", "125", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "126", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "127", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "128", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "129", .inForce, []⟩,
   ⟨"body", "130", .inForce, []⟩,
   ⟨"body", "131", .inForce, []⟩]
def instr_867_sections_4 : List Section :=
  [⟨"body", "132", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/xiv", .inForce⟩, ⟨"2/xv", .inForce⟩, ⟨"2/xvi", .inForce⟩, ⟨"2/xvii", .inForce⟩, ⟨"2/xviii", .inForce⟩, ⟨"2/xix", .inForce⟩, ⟨"2/xx", .inForce⟩, ⟨"2/xxi", .inForce⟩, ⟨"2/xxii", .inForce⟩, ⟨"2/xxiii", .inForce⟩, ⟨"2/xxiv", .inForce⟩, ⟨"2/xxv", .inForce⟩, ⟨"2/xxvi", .inForce⟩, ⟨"2/xxvii", .inForce⟩, ⟨"2/xxviii", .inForce⟩, ⟨"2/xxix", .inForce⟩, ⟨"2/xxx", .inForce⟩, ⟨"2/xxxi", .inForce⟩, ⟨"2/xxxii", .inForce⟩, ⟨"2/xxxiii", .inForce⟩, ⟨"2/xxxiv", .inForce⟩, ⟨"2/xxxv", .inForce⟩, ⟨"2/xxxvi", .inForce⟩, ⟨"2/xxxvii", .inForce⟩, ⟨"2/xxxviii", .inForce⟩, ⟨"2/xxxix", .inForce⟩, ⟨"2/xl", .inForce⟩, ⟨"2/xli", .inForce⟩, ⟨"2/xlii", .inForce⟩, ⟨"2/xliii", .inForce⟩, ⟨"2/xliv", .inForce⟩, ⟨"2/xlv", .inForce⟩, ⟨"2/xlvi", .inForce⟩, ⟨"2/xlvii", .inForce⟩, ⟨"2/xlviii", .inForce⟩, ⟨"2/xlix", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/li", .inForce⟩, ⟨"2/lii", .inForce⟩, ⟨"2/liii", .inForce⟩, ⟨"2/liv", .inForce⟩, ⟨"2/lv", .inForce⟩, ⟨"2/lvi", .inForce⟩, ⟨"2/lvii", .inForce⟩, ⟨"2/lviii", .inForce⟩, ⟨"2/lix", .inForce⟩, ⟨"2/lx", .inForce⟩, ⟨"2/lxi", .inForce⟩, ⟨"2/lxii", .inForce⟩]⟩,
   ⟨"body", "133", .inForce, []⟩,
   ⟨"body", "134", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "9", .inForce, []⟩,
   ⟨"sch1", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"sch1", "13", .inForce, [⟨"a", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩]⟩,
   ⟨"sch1", "14", .inForce, []⟩,
   ⟨"sch2", "1", .inForce, []⟩,
   ⟨"sch2", "2", .inForce, []⟩,
   ⟨"sch2", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch2", "4", .inForce, []⟩,
   ⟨"sch2", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch2", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch2", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch2", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch2", "9", .inForce, []⟩,
   ⟨"sch2", "10", .inForce, []⟩,
   ⟨"sch2", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch2", "12", .inForce, []⟩,
   ⟨"sch2", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch2", "14", .inForce, []⟩,
   ⟨"sch2", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/d/i", .inForce⟩, ⟨"1/d/ii", .inForce⟩, ⟨"1/e", .inForce⟩]⟩,
   ⟨"sch2", "16", .inForce, []⟩,
   ⟨"sch3", "1", .inForce, []⟩,
   ⟨"sch3", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch3", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch3", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch3", "5", .inForce, []⟩,
   ⟨"sch3", "6", .inForce, []⟩,
   ⟨"sch3", "33", .inForce, []⟩,
   ⟨"sch3", "7", .inForce, []⟩,
   ⟨"sch3", "8", .inForce, []⟩,
   ⟨"sch4", "1", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"sch4", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch4", "3", .inForce, []⟩,
   ⟨"sch4", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"sch4", "5", .inForce, []⟩,
   ⟨"sch4", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch4", "7", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch4", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch4", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch4", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch4", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch4", "12", .inForce, []⟩,
   ⟨"sch4", "13", .inForce, []⟩,
   ⟨"sch4", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch4", "15", .inForce, []⟩,
   ⟨"sch4", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩]
def instr_867_sections_5 : List Section :=
  [⟨"sch4", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"sch4", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_867_sections : List Section :=
  instr_867_sections_0 ++ (instr_867_sections_1 ++ (instr_867_sections_2 ++ (instr_867_sections_3 ++ (instr_867_sections_4 ++ (instr_867_sections_5)))))
def instr_867_defs : List String :=
  ["unfair competition", "a manner contrary to honest industrial or commercial practice", "real and effective industrial or commercial establishment", "basic application", "basic registration", "common regulations", "contracting organization", "contracting party", "contracting state", "international application", "international bureau", "international registration", "Madrid Agreement", "Madrid Protocol", "office of origin"]
def instr_867_internalRefs_0 : List InternalRef :=
  [⟨"body:1", "132", "", 139, 64, "body"⟩, ⟨"body:2", "83", "1", 83, 0, "body"⟩, ⟨"body:2", "82", "1", 82, 0, "body"⟩, ⟨"body:2", "25", "1", 25, 0, "body"⟩, ⟨"body:2", "85", "b", 85, 1, "body"⟩, ⟨"body:2", "23", "1", 23, 0, "body"⟩, ⟨"body:2", "32", "1", 32, 0, "body"⟩, ⟨"body:2", "26", "1", 26, 0, "body"⟩, ⟨"body:2", "25", "2/a", 25, 2, "body"⟩, ⟨"body:2", "33", "3", 33, 4, "body"⟩, ⟨"body:2", "32", "1", 32, 0, "body"⟩, ⟨"body:2", "84", "1", 84, 0, "body"⟩, ⟨"body:2", "18", "1", 18, 0, "body"⟩, ⟨"body:2", "92B", "", 94, 29, "body"⟩, ⟨"body:2", "28", "2", 28, 2, "body"⟩, ⟨"body:2", "85", "a", 85, 0, "body"⟩, ⟨"body:2", "10", "1", 9, 0, "body"⟩, ⟨"body:2", "7", "", 6, 2, "body"⟩, ⟨"body:2", "56", "", 56, 2, "body"⟩, ⟨"body:2", "9", "", 8, 3, "body"⟩, ⟨"body:2", "67", "", 67, 16, "body"⟩, ⟨"body:2", "2", "a", 1, 86, "body"⟩, ⟨"body:4", "7", "2", 6, 1, "body"⟩, ⟨"body:10", "10", "5", 9, 5, "body"⟩, ⟨"body:13", "12", "2", 12, 4, "body"⟩, ⟨"body:13", "13", "1", 13, 0, "body"⟩, ⟨"body:14", "2", "xlvii", 1, 79, "body"⟩, ⟨"body:14", "14", "1/b", 14, 2, "body"⟩, ⟨"body:14", "14", "1/c", 14, 3, "body"⟩, ⟨"body:14", "14", "1/d", 14, 4, "body"⟩, ⟨"body:16", "44", "", 44, 0, "body"⟩, ⟨"body:16", "98", "", 105, 7, "body"⟩, ⟨"body:17", "17", "1", 17, 0, "body"⟩, ⟨"body:17", "17", "2", 17, 1, "body"⟩, ⟨"body:17", "17", "3", 17, 4, "body"⟩, ⟨"body:18", "26", "1", 26, 0, "body"⟩, ⟨"body:18", "18", "1/a", 18, 1, "body"⟩, ⟨"body:18", "18", "1/b", 18, 2, "body"⟩, ⟨"body:18", "18", "1/a", 18, 1, "body"⟩, ⟨"body:18", "18", "1/b", 18, 2, "body"⟩, ⟨"body:19", "17", "1", 17, 0, "body"⟩, ⟨"body:19", "17", "2", 17, 1, "body"⟩, ⟨"body:19", "17", "3", 17, 4, "body"⟩, ⟨"body:19", "17", "4", 17, 7, "body"⟩, ⟨"body:19", "80", "2", 80, 1, "body"⟩, ⟨"body:22", "22", "2", 22, 1, "body"⟩, ⟨"body:22", "22", "3", 22, 8, "body"⟩, ⟨"body:23", "22", "", 22, 11, "body"⟩, ⟨"body:24", "22", "", 22, 11, "body"⟩, ⟨"body:24", "24", "2", 24, 3, "body"⟩, ⟨"body:24", "24", "6", 24, 9, "body"⟩, ⟨"body:24", "24", "7", 24, 10, "body"⟩, ⟨"body:25", "25", "2", 25, 1, "body"⟩, ⟨"body:25", "25", "5", 25, 9, "body"⟩, ⟨"body:25", "25", "2", 25, 1, "body"⟩, ⟨"body:27", "27", "1", 27, 0, "body"⟩, ⟨"body:28", "28", "2", 28, 2, "body"⟩, ⟨"body:28", "28", "4", 28, 4, "body"⟩, ⟨"body:29", "17", "2/b", 17, 3, "body"⟩, ⟨"body:32", "22", "", 22, 11, "body"⟩, ⟨"body:32", "22", "", 22, 11, "body"⟩, ⟨"body:32", "22", "", 22, 11, "body"⟩, ⟨"body:32", "22", "", 22, 11, "body"⟩, ⟨"body:32", "22", "", 22, 11, "body"⟩, ⟨"body:33", "28", "2", 28, 2, "body"⟩, ⟨"body:34", "35", "", 35, 8, "body"⟩, ⟨"body:37", "37", "2", 37, 1, "body"⟩, ⟨"body:37", "37", "2", 37, 1, "body"⟩, ⟨"body:41", "42", "", 42, 11, "body"⟩, ⟨"body:42", "39", "", 39, 7, "body"⟩, ⟨"body:44", "14", "3", 14, 10, "body"⟩, ⟨"body:45", "96", "", 103, 7, "body"⟩, ⟨"body:45", "45", "2", 45, 4, "body"⟩, ⟨"body:45", "45", "1", 45, 0, "body"⟩, ⟨"body:45", "45", "1", 45, 0, "body"⟩, ⟨"body:47", "47", "1", 47, 0, "body"⟩, ⟨"body:48", "50", "", 50, 8, "body"⟩, ⟨"body:48", "51", "", 51, 6, "body"⟩, ⟨"body:48", "51", "", 51, 6, "body"⟩, ⟨"body:49", "49", "2", 49, 4, "body"⟩, ⟨"body:49", "49", "1", 49, 0, "body"⟩, ⟨"body:50", "48", "", 48, 4, "body"⟩, ⟨"body:50", "50", "2", 50, 4, "body"⟩, ⟨"body:50", "50", "1", 50, 0, "body"⟩, ⟨"body:51", "48", "", 48, 4, "body"⟩, ⟨"body:52", "52", "2", 52, 3, "body"⟩, ⟨"body:52", "52", "3", 52, 7, "body"⟩, ⟨"body:52", "52", "2", 52, 3, "body"⟩, ⟨"body:56", "53", "", 53, 4, "body"⟩, ⟨"body:57", "56", "", 56, 2, "body"⟩, ⟨"body:62", "62", "2", 62, 1, "body"⟩, ⟨"body:63", "60", "", 60, 16, "body"⟩, ⟨"body:64", "55", "", 55, 0, "body"⟩, ⟨"body:64", "53", "", 53, 4, "body"⟩, ⟨"body:64", "61", "", 61, 0, "body"⟩, ⟨"body:67", "67", "1/d", 67, 5, "body"⟩, ⟨"body:68", "2", "xxiv", 1, 42, "body"⟩, ⟨"body:68", "68", "2", 68, 9, "body"⟩, ⟨"body:68", "68", "3", 68, 13, "body"⟩, ⟨"body:68", "68", "3", 68, 13, "body"⟩, ⟨"body:69", "69", "4", 69, 5, "body"⟩, ⟨"body:70", "69", "", 69, 9, "body"⟩, ⟨"body:70", "77", "", 77, 9, "body"⟩, ⟨"body:70", "79", "", 79, 4, "body"⟩, ⟨"body:71", "24", "2", 24, 3, "body"⟩, ⟨"body:71", "24", "3", 24, 4, "body"⟩, ⟨"body:71", "24", "4", 24, 5, "body"⟩, ⟨"body:71", "24", "5", 24, 6, "body"⟩, ⟨"body:71", "24", "6", 24, 9, "body"⟩, ⟨"body:71", "24", "7", 24, 10, "body"⟩, ⟨"body:71", "69", "", 69, 9, "body"⟩, ⟨"body:71", "70", "", 70, 18, "body"⟩, ⟨"body:71", "70", "", 70, 18, "body"⟩, ⟨"body:72", "73", "", 73, 16, "body"⟩, ⟨"body:72", "72", "1/a", 72, 1, "body"⟩, ⟨"body:72", "72", "1/a", 72, 1, "body"⟩, ⟨"body:73", "73", "1", 73, 0, "body"⟩, ⟨"body:73", "73", "1/a", 73, 1, "body"⟩, ⟨"body:73", "73", "1/b", 73, 2, "body"⟩, ⟨"body:77", "61", "", 61, 0, "body"⟩, ⟨"body:77", "78", "1", 78, 0, "body"⟩, ⟨"body:77", "77", "2", 77, 4, "body"⟩, ⟨"body:78", "48", "", 48, 4, "body"⟩, ⟨"body:78", "78", "4", 78, 3, "body"⟩, ⟨"body:78", "78", "6", 78, 6, "body"⟩, ⟨"body:78", "78", "4", 78, 3, "body"⟩, ⟨"body:78", "78", "5", 78, 5, "body"⟩, ⟨"body:78", "78", "6", 78, 6, "body"⟩, ⟨"body:78", "78", "7", 78, 12, "body"⟩, ⟨"body:78", "78", "8", 78, 13, "body"⟩, ⟨"body:80", "14", "", 14, 15, "body"⟩, ⟨"body:80", "14", "1", 14, 0, "body"⟩, ⟨"body:80", "17", "1", 17, 0, "body"⟩, ⟨"body:80", "17", "2", 17, 1, "body"⟩, ⟨"body:80", "17", "3", 17, 4, "body"⟩, ⟨"body:80", "17", "4", 17, 7, "body"⟩, ⟨"body:81", "81", "1", 81, 0, "body"⟩, ⟨"body:86", "81", "", 81, 4, "body"⟩, ⟨"body:86", "86", "3", 86, 11, "body"⟩, ⟨"body:89", "87", "", 87, 6, "body"⟩, ⟨"body:89", "88", "", 88, 6, "body"⟩, ⟨"body:90", "128", "", 135, 4, "body"⟩, ⟨"body:90", "90", "1", 90, 0, "body"⟩, ⟨"body:90", "90", "2", 90, 5, "body"⟩, ⟨"body:90", "90", "1/a", 90, 1, "body"⟩, ⟨"body:90", "90", "1/b", 90, 2, "body"⟩, ⟨"body:90", "90", "2", 90, 5, "body"⟩, ⟨"body:92B", "22", "", 22, 11, "body"⟩, ⟨"body:92B", "33", "", 33, 7, "body"⟩, ⟨"body:92D", "22", "", 22, 11, "body"⟩, ⟨"body:92D", "33", "", 33, 7, "body"⟩, ⟨"body:92D", "22", "", 22, 11, "body"⟩, ⟨"body:92D", "33", "", 33, 7, "body"⟩, ⟨"body:92D", "92D", "1", 96, 0, "body"⟩, ⟨"body:92D", "92D", "2", 96, 1, "body"⟩, ⟨"body:97", "97", "2", 104, 1, "body"⟩, ⟨"body:97", "97", "3", 104, 2, "body"⟩, ⟨"body:97", "97", "4", 104, 3, "body"⟩, ⟨"body:99", "126", "", 133, 3, "body"⟩, ⟨"body:99", "126", "", 133, 3, "body"⟩, ⟨"body:100", "99", "", 106, 4, "body"⟩, ⟨"body:102", "102", "1", 109, 0, "body"⟩, ⟨"body:102", "102", "3/a", 109, 7, "body"⟩, ⟨"body:102", "102", "1/a", 109, 1, "body"⟩, ⟨"body:102", "102", "1/b", 109, 2, "body"⟩, ⟨"body:102", "102", "1/c", 109, 3, "body"⟩, ⟨"body:102", "102", "1/d", 109, 4, "body"⟩, ⟨"body:102", "102", "2", 109, 5, "body"⟩, ⟨"body:104", "104", "1", 111, 0, "body"⟩, ⟨"body:105", "105", "1", 112, 0, "body"⟩, ⟨"body:109", "109", "1", 116, 0, "body"⟩, ⟨"body:109", "109", "4", 116, 5, "body"⟩, ⟨"body:109", "109", "1", 116, 0, "body"⟩, ⟨"body:114", "21", "", 21, 4, "body"⟩, ⟨"body:114", "22", "", 22, 11, "body"⟩, ⟨"body:114", "28", "", 28, 10, "body"⟩, ⟨"body:115", "111", "1/a", 118, 1, "body"⟩, ⟨"body:121", "121", "1", 128, 0, "body"⟩, ⟨"body:123", "123", "1", 130, 0, "body"⟩, ⟨"body:125", "125", "1", 132, 0, "body"⟩, ⟨"body:132", "10", "1", 9, 0, "body"⟩, ⟨"body:132", "10", "5", 9, 5, "body"⟩, ⟨"body:132", "12", "1", 12, 0, "body"⟩, ⟨"body:132", "12", "2", 12, 4, "body"⟩, ⟨"body:132", "16", "", 16, 2, "body"⟩, ⟨"body:132", "22", "1", 22, 0, "body"⟩, ⟨"body:132", "25", "2/b", 25, 3, "body"⟩, ⟨"body:132", "25", "7", 25, 13, "body"⟩, ⟨"body:132", "26", "4", 26, 3, "body"⟩, ⟨"body:132", "28", "2", 28, 2, "body"⟩, ⟨"body:132", "28", "1", 28, 0, "body"⟩, ⟨"body:132", "28", "2", 28, 2, "body"⟩, ⟨"body:132", "28", "4", 28, 4, "body"⟩, ⟨"body:132", "28", "5", 28, 5, "body"⟩, ⟨"body:132", "28", "6", 28, 6, "body"⟩, ⟨"body:132", "28", "7", 28, 7, "body"⟩, ⟨"body:132", "28", "9", 28, 9, "body"⟩, ⟨"body:132", "30", "b/i", 30, 2, "body"⟩, ⟨"body:132", "33", "1", 33, 0, "body"⟩, ⟨"body:132", "33", "2", 33, 3, "body"⟩]
def instr_867_internalRefs_1 : List InternalRef :=
  [⟨"body:132", "33", "4", 33, 5, "body"⟩, ⟨"body:132", "33", "5", 33, 6, "body"⟩, ⟨"body:132", "35", "2", 35, 1, "body"⟩, ⟨"body:132", "35", "3", 35, 2, "body"⟩, ⟨"body:132", "35", "6", 35, 5, "body"⟩, ⟨"body:132", "37", "3", 37, 2, "body"⟩, ⟨"body:132", "38", "2", 38, 1, "body"⟩, ⟨"body:132", "70", "1", 70, 0, "body"⟩, ⟨"body:132", "70", "3", 70, 9, "body"⟩, ⟨"body:132", "70", "4", 70, 12, "body"⟩, ⟨"body:132", "70", "5", 70, 17, "body"⟩, ⟨"body:132", "72", "4", 72, 5, "body"⟩, ⟨"body:132", "93", "", 100, 0, "body"⟩, ⟨"body:132", "94", "2", 101, 4, "body"⟩, ⟨"body:132", "95", "1", 102, 0, "body"⟩, ⟨"body:132", "96", "4", 103, 6, "body"⟩, ⟨"body:132", "97", "1", 104, 0, "body"⟩, ⟨"body:132", "97", "4/a", 104, 4, "body"⟩, ⟨"body:132", "97", "5", 104, 6, "body"⟩, ⟨"body:132", "108", "2", 115, 1, "body"⟩, ⟨"body:132", "109", "1", 116, 0, "body"⟩, ⟨"body:132", "109", "3", 116, 2, "body"⟩, ⟨"body:132", "110", "1", 117, 0, "body"⟩, ⟨"body:132", "110", "3", 117, 5, "body"⟩, ⟨"body:132", "114", "1", 121, 0, "body"⟩, ⟨"body:132", "114", "2", 121, 2, "body"⟩, ⟨"body:132", "121", "1", 128, 0, "body"⟩, ⟨"body:132", "121", "2", 128, 4, "body"⟩, ⟨"body:132", "123", "1", 130, 0, "body"⟩, ⟨"body:132", "127", "1", 134, 0, "body"⟩, ⟨"body:132", "127", "2", 134, 1, "body"⟩, ⟨"body:132", "128", "1", 135, 0, "body"⟩, ⟨"body:132", "128", "2", 135, 1, "body"⟩, ⟨"sch1:2", "2", "xlvii", 1, 79, "body"⟩, ⟨"sch1:3", "14", "1/c", 14, 3, "body"⟩, ⟨"sch1:4", "27", "7", 27, 6, "body"⟩, ⟨"sch1:7", "28", "", 28, 10, "body"⟩, ⟨"sch1:11", "40", "7", 40, 14, "body"⟩, ⟨"sch1:11", "51", "2", 51, 3, "body"⟩, ⟨"sch1:11", "53", "", 53, 4, "body"⟩, ⟨"sch1:13", "73", "", 73, 16, "body"⟩, ⟨"sch1:14", "80", "", 80, 12, "body"⟩, ⟨"sch2:2", "2", "xlvii", 1, 79, "body"⟩, ⟨"sch2:3", "14", "1/c", 14, 3, "body"⟩, ⟨"sch2:5", "27", "7", 27, 6, "body"⟩, ⟨"sch2:8", "28", "", 28, 10, "body"⟩, ⟨"sch2:13", "40", "7", 40, 14, "body"⟩, ⟨"sch2:13", "51", "2", 51, 3, "body"⟩, ⟨"sch2:13", "53", "", 53, 4, "body"⟩, ⟨"sch2:15", "73", "", 73, 16, "body"⟩, ⟨"sch2:16", "80", "", 80, 12, "body"⟩, ⟨"sch3:3", "14", "1/c", 14, 3, "body"⟩, ⟨"sch3:4", "27", "7", 27, 6, "body"⟩, ⟨"sch3:6", "32", "", 32, 6, "body"⟩, ⟨"sch3:7", "73", "", 73, 16, "body"⟩, ⟨"sch3:7", "73", "", 73, 16, "body"⟩, ⟨"sch4:3", "15", "", 15, 2, "body"⟩, ⟨"sch4:4", "39", "", 39, 7, "body"⟩, ⟨"sch4:4", "42", "", 42, 11, "body"⟩, ⟨"sch4:4", "46", "", 46, 3, "body"⟩, ⟨"sch4:5", "48", "", 48, 4, "body"⟩, ⟨"sch4:6", "75", "", 75, 7, "body"⟩, ⟨"sch4:7", "24", "", 24, 13, "body"⟩, ⟨"sch4:7", "24", "2", 24, 3, "body"⟩, ⟨"sch4:7", "24", "3", 24, 4, "body"⟩, ⟨"sch4:8", "67", "", 67, 16, "body"⟩, ⟨"sch4:8", "70", "", 70, 18, "body"⟩, ⟨"sch4:8", "70", "", 70, 18, "body"⟩, ⟨"sch4:8", "70", "", 70, 18, "body"⟩, ⟨"sch4:8", "68", "3", 68, 13, "body"⟩, ⟨"sch4:9", "73", "", 73, 16, "body"⟩, ⟨"sch4:9", "74", "2", 74, 1, "body"⟩, ⟨"sch4:9", "70", "", 70, 18, "body"⟩, ⟨"sch4:9", "70", "1", 70, 0, "body"⟩, ⟨"sch4:10", "15", "1", 15, 0, "body"⟩, ⟨"sch4:11", "15", "1", 15, 0, "body"⟩, ⟨"sch4:12", "12", "", 12, 5, "body"⟩, ⟨"sch4:13", "25", "", 25, 16, "body"⟩, ⟨"sch4:14", "32", "1", 32, 0, "body"⟩, ⟨"sch4:14", "32", "2", 32, 3, "body"⟩, ⟨"sch4:14", "33", "", 33, 7, "body"⟩, ⟨"sch4:16", "73", "1/a", 73, 1, "body"⟩, ⟨"sch4:16", "73", "1/b", 73, 2, "body"⟩, ⟨"sch4:17", "80", "", 80, 12, "body"⟩, ⟨"sch4:17", "17", "3", 17, 4, "body"⟩]
def instr_867_internalRefs : List InternalRef :=
  instr_867_internalRefs_0 ++ (instr_867_internalRefs_1)
def instr_867_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXII-2012", 514), ("body:2", "ACT-XVIII-2020", 478), ("body:2", "Trade Marks Act, 1940", 962), ("body:19", "Trade Marks Act, 1940", 962), ("body:39", "Trade Marks Act, 1940", 962), ("body:43", "Trade Marks Act, 1940", 962), ("body:50", "ACT-IX-1908", 106), ("body:53", "ACT-IV-1969", 87), ("body:53", "ACT-IV-1969", 87), ("body:53", "ACT-IV-1969", 87), ("body:54", "ACT-IV-1969", 87), ("body:55", "ACT-IV-1969", 87), ("body:56", "ACT-IV-1969", 87), ("body:56", "ACT-IV-1969", 87), ("body:56", "ACT-IV-1969", 87), ("body:57", "ACT-IV-1969", 87), ("body:57", "ACT-IV-1969", 87), ("body:57", "ACT-IV-1969", 87), ("body:57", "ACT-IV-1969", 87), ("body:58", "ACT-IV-1969", 87), ("body:58", "ACT-IV-1969", 87), ("body:59", "ACT-IV-1969", 87), ("body:59", "ACT-IV-1969", 87), ("body:59", "ACT-IV-1969", 87), ("body:59", "ACT-IV-1969", 87), ("body:59", "ACT-IV-1969", 87), ("body:60", "ACT-IV-1969", 87), ("body:60", "ACT-IV-1969", 87), ("body:60", "ACT-IV-1969", 87), ("body:60", "ACT-IV-1969", 87), ("body:60", "ACT-IV-1969", 87), ("body:60", "ACT-IV-1969", 87), ("body:60", "ACT-IV-1969", 87), ("body:62", "ACT-IV-1969", 87), ("body:62", "ACT-IV-1969", 87), ("body:62", "ACT-IV-1969", 87), ("body:63", "ACT-IV-1969", 87), ("body:63", "ACT-IV-1969", 87), ("body:64", "ACT-IV-1969", 87), ("body:64", "ACT-IV-1969", 87), ("body:65", "ACT-IV-1969", 87), ("body:72", "Companies Ordinance, 1984", 962), ("body:114", "ACT-V-1908", 165), ("body:120", "ACT-XLV-1860", 399), ("body:125", "ACT-X-1897", 260), ("body:125", "ACT-IV-1969", 87), ("body:132", "ACT-IV-1969", 87), ("body:133", "Trade Marks Act, 1940", 962), ("body:134", "Trade Marks Act, 1940", 962), ("body:134", "Trade Marks Act, 1940", 962), ("sch4:1", "Marks Act, 1940", 962), ("sch4:1", "Trade Marks Act, 1940", 962)]
def instr_867_defRefs : List (String × String × Nat) :=
  []
def instr_867 : Instr :=
  { code := "ORD-XIX-2001",
    title := "Trade Marks Ordinance, 2001",
    year := 2001,
    sections := instr_867_sections,
    defs := instr_867_defs,
    internalRefs := instr_867_internalRefs,
    externalRefs := instr_867_externalRefs,
    defRefs := instr_867_defRefs }
def instr_867_missing_sec_expected_0 : List (String × String) :=
  []
theorem instr_867_missing_sec_0 : internalMissingSectionFaults ⟨"", "", 0, instr_867_sections, [], instr_867_internalRefs_0, [], []⟩ = instr_867_missing_sec_expected_0 := by decide +kernel
def instr_867_missing_sec_expected_1 : List (String × String) :=
  []
theorem instr_867_missing_sec_1 : internalMissingSectionFaults ⟨"", "", 0, instr_867_sections, [], instr_867_internalRefs_1, [], []⟩ = instr_867_missing_sec_expected_1 := by decide +kernel
theorem instr_867_missing_sec : internalMissingSectionFaults instr_867 = instr_867_missing_sec_expected_0 ++ (instr_867_missing_sec_expected_1) :=
  ((splitMissingSection instr_867 instr_867_sections instr_867_internalRefs_0 (instr_867_internalRefs_1) rfl rfl).trans
    (appEq instr_867_missing_sec_0 instr_867_missing_sec_1))
def instr_867_omitted_sec_expected_0 : List (String × String) :=
  []
theorem instr_867_omitted_sec_0 : internalOmittedSectionFaults ⟨"", "", 0, instr_867_sections, [], instr_867_internalRefs_0, [], []⟩ = instr_867_omitted_sec_expected_0 := by decide +kernel
def instr_867_omitted_sec_expected_1 : List (String × String) :=
  []
theorem instr_867_omitted_sec_1 : internalOmittedSectionFaults ⟨"", "", 0, instr_867_sections, [], instr_867_internalRefs_1, [], []⟩ = instr_867_omitted_sec_expected_1 := by decide +kernel
theorem instr_867_omitted_sec : internalOmittedSectionFaults instr_867 = instr_867_omitted_sec_expected_0 ++ (instr_867_omitted_sec_expected_1) :=
  ((splitOmittedSection instr_867 instr_867_sections instr_867_internalRefs_0 (instr_867_internalRefs_1) rfl rfl).trans
    (appEq instr_867_omitted_sec_0 instr_867_omitted_sec_1))
def instr_867_missing_sub_expected_0 : List (String × String × String) :=
  [("body:2", "2", "a")]
theorem instr_867_missing_sub_0 : internalMissingSubFaults ⟨"", "", 0, instr_867_sections, [], instr_867_internalRefs_0, [], []⟩ = instr_867_missing_sub_expected_0 := by decide +kernel
def instr_867_missing_sub_expected_1 : List (String × String × String) :=
  []
theorem instr_867_missing_sub_1 : internalMissingSubFaults ⟨"", "", 0, instr_867_sections, [], instr_867_internalRefs_1, [], []⟩ = instr_867_missing_sub_expected_1 := by decide +kernel
theorem instr_867_missing_sub : internalMissingSubFaults instr_867 = instr_867_missing_sub_expected_0 ++ (instr_867_missing_sub_expected_1) :=
  ((splitMissingSub instr_867 instr_867_sections instr_867_internalRefs_0 (instr_867_internalRefs_1) rfl rfl).trans
    (appEq instr_867_missing_sub_0 instr_867_missing_sub_1))
def instr_867_omitted_sub_expected_0 : List (String × String × String) :=
  []
theorem instr_867_omitted_sub_0 : internalOmittedSubFaults ⟨"", "", 0, instr_867_sections, [], instr_867_internalRefs_0, [], []⟩ = instr_867_omitted_sub_expected_0 := by decide +kernel
def instr_867_omitted_sub_expected_1 : List (String × String × String) :=
  []
theorem instr_867_omitted_sub_1 : internalOmittedSubFaults ⟨"", "", 0, instr_867_sections, [], instr_867_internalRefs_1, [], []⟩ = instr_867_omitted_sub_expected_1 := by decide +kernel
theorem instr_867_omitted_sub : internalOmittedSubFaults instr_867 = instr_867_omitted_sub_expected_0 ++ (instr_867_omitted_sub_expected_1) :=
  ((splitOmittedSub instr_867 instr_867_sections instr_867_internalRefs_0 (instr_867_internalRefs_1) rfl rfl).trans
    (appEq instr_867_omitted_sub_0 instr_867_omitted_sub_1))
theorem instr_867_external : externalFaults statuteIndex statuteIndexTree instr_867 = [("body:2", "Trade Marks Act, 1940"), ("body:19", "Trade Marks Act, 1940"), ("body:39", "Trade Marks Act, 1940"), ("body:43", "Trade Marks Act, 1940"), ("body:72", "Companies Ordinance, 1984"), ("body:133", "Trade Marks Act, 1940"), ("body:134", "Trade Marks Act, 1940"), ("body:134", "Trade Marks Act, 1940"), ("sch4:1", "Marks Act, 1940"), ("sch4:1", "Trade Marks Act, 1940")] := by decide +kernel
theorem instr_867_defrefs : defRefFaults instr_867 = [] := by decide +kernel
theorem instr_867_dup_secs : duplicateSectionKeys instr_867 = [] := by decide +kernel
def instr_867_dup_subs_expected_0 : List (String × String) := [("body:2", "ii"), ("body:2", "ii"), ("body:2", "iii"), ("body:2", "xlvi/a"), ("body:2", "xlvi/b"), ("body:2", "xlvi/c"), ("body:2", "ii")]
theorem instr_867_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_867_sections_0, [], [], [], []⟩ = instr_867_dup_subs_expected_0 := by decide +kernel
def instr_867_dup_subs_expected_1 : List (String × String) := []
theorem instr_867_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_867_sections_1, [], [], [], []⟩ = instr_867_dup_subs_expected_1 := by decide +kernel
def instr_867_dup_subs_expected_2 : List (String × String) := []
theorem instr_867_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_867_sections_2, [], [], [], []⟩ = instr_867_dup_subs_expected_2 := by decide +kernel
def instr_867_dup_subs_expected_3 : List (String × String) := []
theorem instr_867_dup_subs_3 : duplicateSubPaths ⟨"", "", 0, instr_867_sections_3, [], [], [], []⟩ = instr_867_dup_subs_expected_3 := by decide +kernel
def instr_867_dup_subs_expected_4 : List (String × String) := []
theorem instr_867_dup_subs_4 : duplicateSubPaths ⟨"", "", 0, instr_867_sections_4, [], [], [], []⟩ = instr_867_dup_subs_expected_4 := by decide +kernel
def instr_867_dup_subs_expected_5 : List (String × String) := []
theorem instr_867_dup_subs_5 : duplicateSubPaths ⟨"", "", 0, instr_867_sections_5, [], [], [], []⟩ = instr_867_dup_subs_expected_5 := by decide +kernel
theorem instr_867_dup_subs : duplicateSubPaths instr_867 = instr_867_dup_subs_expected_0 ++ (instr_867_dup_subs_expected_1 ++ (instr_867_dup_subs_expected_2 ++ (instr_867_dup_subs_expected_3 ++ (instr_867_dup_subs_expected_4 ++ (instr_867_dup_subs_expected_5))))) := ((splitDupSub instr_867_sections_0 (instr_867_sections_1 ++ (instr_867_sections_2 ++ (instr_867_sections_3 ++ (instr_867_sections_4 ++ (instr_867_sections_5)))))).trans (appEq instr_867_dup_subs_0 ((splitDupSub instr_867_sections_1 (instr_867_sections_2 ++ (instr_867_sections_3 ++ (instr_867_sections_4 ++ (instr_867_sections_5))))).trans (appEq instr_867_dup_subs_1 ((splitDupSub instr_867_sections_2 (instr_867_sections_3 ++ (instr_867_sections_4 ++ (instr_867_sections_5)))).trans (appEq instr_867_dup_subs_2 ((splitDupSub instr_867_sections_3 (instr_867_sections_4 ++ (instr_867_sections_5))).trans (appEq instr_867_dup_subs_3 ((splitDupSub instr_867_sections_4 (instr_867_sections_5)).trans (appEq instr_867_dup_subs_4 instr_867_dup_subs_5))))))))))
theorem instr_867_body_gaps : bodySectionGaps instr_867 = [] := by decide +kernel

-- ACT-II-2013: Trade Organizations Act, 2013
def instr_868_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Administrator", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:articles", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:district", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:division", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Executive Committee", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:existing trade organisation", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:licence", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:member of the Executive Committee", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:member of a trade organisation", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:memorandum", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:office bearers", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Ordinance", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:register", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:registered trade organisation", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Regulator", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:repealed ordinance", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:trade organisation", .inForce⟩, ⟨"r/i", .inForce⟩, ⟨"r/ii", .inForce⟩, ⟨"r/iii", .inForce⟩, ⟨"r/iv", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:small traders and small business", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:small industry", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/m/i", .inForce⟩, ⟨"1/m/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/k", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/f/i", .inForce⟩, ⟨"3/f/ii", .inForce⟩, ⟨"3/f/iii", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩]
def instr_868_defs : List String :=
  ["Administrator", "articles", "district", "division", "Executive Committee", "existing trade organisation", "licence", "member of the Executive Committee", "member of a trade organisation", "memorandum", "office bearers", "Ordinance", "prescribed", "register", "registered trade organisation", "Regulator", "repealed ordinance", "trade organisation", "small traders and small business", "small industry"]
def instr_868_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 20, "body"⟩, ⟨"body:3", "3", "2/b", 2, 4, "body"⟩, ⟨"body:3", "3", "2/c", 2, 5, "body"⟩, ⟨"body:3", "3", "2/d", 2, 6, "body"⟩, ⟨"body:3", "3", "2/f", 2, 8, "body"⟩, ⟨"body:3", "3", "2/e", 2, 7, "body"⟩, ⟨"body:3", "3", "2/b", 2, 4, "body"⟩, ⟨"body:3", "3", "2/b", 2, 4, "body"⟩, ⟨"body:3", "3", "2/b", 2, 4, "body"⟩, ⟨"body:3", "3", "2/d", 2, 6, "body"⟩, ⟨"body:3", "3", "3", 2, 9, "body"⟩, ⟨"body:4", "11", "", 10, 4, "body"⟩, ⟨"body:5", "5", "3", 4, 2, "body"⟩, ⟨"body:7", "3", "", 2, 20, "body"⟩, ⟨"body:7", "3", "9", 2, 18, "body"⟩, ⟨"body:7", "3", "", 2, 20, "body"⟩, ⟨"body:7", "24", "", 23, 0, "body"⟩, ⟨"body:7", "7", "1/d", 6, 4, "body"⟩, ⟨"body:7", "7", "1/e", 6, 5, "body"⟩, ⟨"body:7", "7", "1/f", 6, 6, "body"⟩, ⟨"body:7", "7", "1/g", 6, 7, "body"⟩, ⟨"body:7", "7", "1/h", 6, 8, "body"⟩, ⟨"body:7", "7", "1/i", 6, 9, "body"⟩, ⟨"body:7", "7", "1/k", 6, 11, "body"⟩, ⟨"body:7", "7", "1/l", 6, 12, "body"⟩, ⟨"body:7", "7", "1/m", 6, 13, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:8", "7", "", 6, 21, "body"⟩, ⟨"body:8", "3", "", 2, 20, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:9", "7", "", 6, 21, "body"⟩, ⟨"body:9", "7", "1/a", 6, 1, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:14", "25", "", 24, 0, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:16", "16", "2/a", 15, 3, "body"⟩, ⟨"body:16", "16", "2/b", 15, 4, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:21", "21", "4", 20, 3, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:21", "21", "2", 20, 1, "body"⟩]
def instr_868_externalRefs : List (String × String × Nat) :=
  [("body:2", "Trade Organisations Ordinance, 1961", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "Trade Organizations Ordinance 1961", 962), ("body:14", "ACT-V-1908", 165), ("body:15", "ACT-V-1898", 164), ("body:35", "Trade Organisations Ordinance, 1961", 962)]
def instr_868_defRefs : List (String × String × Nat) :=
  []
def instr_868 : Instr :=
  { code := "ACT-II-2013",
    title := "Trade Organizations Act, 2013",
    year := 2013,
    sections := instr_868_sections,
    defs := instr_868_defs,
    internalRefs := instr_868_internalRefs,
    externalRefs := instr_868_externalRefs,
    defRefs := instr_868_defRefs }
theorem instr_868_missing_sec : internalMissingSectionFaults instr_868 = [] := by decide +kernel
theorem instr_868_omitted_sec : internalOmittedSectionFaults instr_868 = [] := by decide +kernel
theorem instr_868_missing_sub : internalMissingSubFaults instr_868 = [] := by decide +kernel
theorem instr_868_omitted_sub : internalOmittedSubFaults instr_868 = [] := by decide +kernel
theorem instr_868_external : externalFaults statuteIndex statuteIndexTree instr_868 = [("body:2", "Trade Organisations Ordinance, 1961"), ("body:2", "Companies Ordinance, 1984"), ("body:2", "Trade Organizations Ordinance 1961"), ("body:35", "Trade Organisations Ordinance, 1961")] := by decide +kernel
theorem instr_868_defrefs : defRefFaults instr_868 = [] := by decide +kernel
theorem instr_868_dup_secs : duplicateSectionKeys instr_868 = [] := by decide +kernel
theorem instr_868_dup_subs : duplicateSubPaths instr_868 = [] := by decide +kernel
theorem instr_868_body_gaps : bodySectionGaps instr_868 = [] := by decide +kernel

-- ORD-XXXIX-1981: Traffic Offences (Special Courts) Ordinance, 1981
def instr_869_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Special Court", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:traffic offence", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5A", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩]
def instr_869_defs : List String :=
  ["Special Court", "traffic offence"]
def instr_869_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 11, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩]
def instr_869_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XIX-1965", 807), ("body:3", "ACT-V-1898", 164), ("body:3", "ACT-V-1898", 164), ("body:3", "ACT-V-1898", 164), ("body:3", "ACT-V-1898", 164), ("body:3", "ACT-XLV-1860", 399), ("body:3", "ACT-XLV-1860", 399), ("body:3", "ACT-V-1898", 164), ("body:3", "ACT-V-1898", 164), ("body:4", "ACT-V-1898", 164), ("body:4", "ORD-XIX-1965", 807)]
def instr_869_defRefs : List (String × String × Nat) :=
  []
def instr_869 : Instr :=
  { code := "ORD-XXXIX-1981",
    title := "Traffic Offences (Special Courts) Ordinance, 1981",
    year := 1981,
    sections := instr_869_sections,
    defs := instr_869_defs,
    internalRefs := instr_869_internalRefs,
    externalRefs := instr_869_externalRefs,
    defRefs := instr_869_defRefs }
theorem instr_869_missing_sec : internalMissingSectionFaults instr_869 = [] := by decide +kernel
theorem instr_869_omitted_sec : internalOmittedSectionFaults instr_869 = [] := by decide +kernel
theorem instr_869_missing_sub : internalMissingSubFaults instr_869 = [] := by decide +kernel
theorem instr_869_omitted_sub : internalOmittedSubFaults instr_869 = [] := by decide +kernel
theorem instr_869_external : externalFaults statuteIndex statuteIndexTree instr_869 = [] := by decide +kernel
theorem instr_869_defrefs : defRefFaults instr_869 = [] := by decide +kernel
theorem instr_869_dup_secs : duplicateSectionKeys instr_869 = [] := by decide +kernel
theorem instr_869_dup_subs : duplicateSubPaths instr_869 = [] := by decide +kernel
theorem instr_869_body_gaps : bodySectionGaps instr_869 = [] := by decide +kernel

-- ACT-XXX-2023: Trained Paramedical Staff Facility Act, 2023
def instr_870_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:paramedical staff", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:educational institution", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩]
def instr_870_defs : List String :=
  ["Code", "paramedical staff", "educational institution"]
def instr_870_internalRefs : List InternalRef :=
  []
def instr_870_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164)]
def instr_870_defRefs : List (String × String × Nat) :=
  []
def instr_870 : Instr :=
  { code := "ACT-XXX-2023",
    title := "Trained Paramedical Staff Facility Act, 2023",
    year := 2023,
    sections := instr_870_sections,
    defs := instr_870_defs,
    internalRefs := instr_870_internalRefs,
    externalRefs := instr_870_externalRefs,
    defRefs := instr_870_defRefs }
theorem instr_870_missing_sec : internalMissingSectionFaults instr_870 = [] := by decide +kernel
theorem instr_870_omitted_sec : internalOmittedSectionFaults instr_870 = [] := by decide +kernel
theorem instr_870_missing_sub : internalMissingSubFaults instr_870 = [] := by decide +kernel
theorem instr_870_omitted_sub : internalOmittedSubFaults instr_870 = [] := by decide +kernel
theorem instr_870_external : externalFaults statuteIndex statuteIndexTree instr_870 = [] := by decide +kernel
theorem instr_870_defrefs : defRefFaults instr_870 = [] := by decide +kernel
theorem instr_870_dup_secs : duplicateSectionKeys instr_870 = [] := by decide +kernel
theorem instr_870_dup_subs : duplicateSubPaths instr_870 = [] := by decide +kernel
theorem instr_870_body_gaps : bodySectionGaps instr_870 = [] := by decide +kernel

-- ACT-XI-1886: Tramways Act, 1886
def instr_871_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"def:local authority", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:road", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:tramway", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:order", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:promoter", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:undertaking", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:toll", .inForce⟩, ⟨"11", .inForce⟩, ⟨"def:lessee", .inForce⟩, ⟨"12", .inForce⟩, ⟨"def:District Magistrate", .inForce⟩, ⟨"13", .inForce⟩, ⟨"def:District Court", .inForce⟩, ⟨"14", .inForce⟩, ⟨"def:Col1ector", .inForce⟩, ⟨"15", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"16", .inForce⟩, ⟨"def:Government", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/e/i", .inForce⟩, ⟨"2/e/ii", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .repealed, []⟩,
   ⟨"body", "50", .inForce, []⟩]
def instr_871_defs : List String :=
  ["local authority", "road", "tramway", "order", "promoter", "undertaking", "toll", "lessee", "District Magistrate", "District Court", "Col1ector", "prescribed", "Government"]
def instr_871_internalRefs : List InternalRef :=
  [⟨"body:7", "6", "", 5, 4, "body"⟩, ⟨"body:13", "7", "2/g", 6, 10, "body"⟩, ⟨"body:14", "14", "2", 13, 2, "body"⟩, ⟨"body:16", "16", "4", 15, 3, "body"⟩, ⟨"body:20", "19", "", 18, 0, "body"⟩, ⟨"body:21", "20", "", 19, 4, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:22", "19", "", 18, 0, "body"⟩, ⟨"body:22", "21", "", 20, 2, "body"⟩, ⟨"body:22", "22", "1", 21, 0, "body"⟩, ⟨"body:24", "6", "4", 5, 3, "body"⟩, ⟨"body:24", "8", "", 7, 4, "body"⟩, ⟨"body:24", "7", "2/c", 6, 4, "body"⟩, ⟨"body:24", "7", "2/d", 6, 5, "body"⟩, ⟨"body:24", "7", "2/e", 6, 6, "body"⟩, ⟨"body:24", "7", "2/j", 6, 13, "body"⟩, ⟨"body:24", "7", "2/k", 6, 14, "body"⟩, ⟨"body:25", "24", "", 23, 25, "body"⟩, ⟨"body:27", "12", "", 11, 0, "body"⟩, ⟨"body:30", "14", "", 13, 5, "body"⟩, ⟨"body:32", "16", "", 15, 5, "body"⟩, ⟨"body:35", "22", "", 21, 7, "body"⟩, ⟨"body:35", "22", "", 21, 7, "body"⟩, ⟨"body:37", "37", "1", 36, 0, "body"⟩, ⟨"body:40", "40", "1", 39, 0, "body"⟩, ⟨"body:45", "45", "1", 44, 0, "body"⟩, ⟨"body:47", "27", "", 26, 3, "body"⟩, ⟨"body:47", "47", "1", 46, 0, "body"⟩]
def instr_871_externalRefs : List (String × String × Nat) :=
  [("body:29", "ACT-XLV-1860", 399), ("body:35", "ACT-X-1940", 265)]
def instr_871_defRefs : List (String × String × Nat) :=
  []
def instr_871 : Instr :=
  { code := "ACT-XI-1886",
    title := "Tramways Act, 1886",
    year := 1886,
    sections := instr_871_sections,
    defs := instr_871_defs,
    internalRefs := instr_871_internalRefs,
    externalRefs := instr_871_externalRefs,
    defRefs := instr_871_defRefs }
theorem instr_871_missing_sec : internalMissingSectionFaults instr_871 = [] := by decide +kernel
theorem instr_871_omitted_sec : internalOmittedSectionFaults instr_871 = [] := by decide +kernel
theorem instr_871_missing_sub : internalMissingSubFaults instr_871 = [] := by decide +kernel
theorem instr_871_omitted_sub : internalOmittedSubFaults instr_871 = [] := by decide +kernel
theorem instr_871_external : externalFaults statuteIndex statuteIndexTree instr_871 = [] := by decide +kernel
theorem instr_871_defrefs : defRefFaults instr_871 = [] := by decide +kernel
theorem instr_871_dup_secs : duplicateSectionKeys instr_871 = [] := by decide +kernel
theorem instr_871_dup_subs : duplicateSubPaths instr_871 = [] := by decide +kernel
theorem instr_871_body_gaps : bodySectionGaps instr_871 = [] := by decide +kernel

-- ACT-XLV-1956: Transfer of Evacuee Deposits Act, 1956
def instr_872_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Custodian", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:deposit", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"def:Securities", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:refugee", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:evacuee", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Manager", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:transferable deposit", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "14", .omitted, []⟩]
def instr_872_defs : List String :=
  ["Custodian", "deposit", "Securities", "refugee", "evacuee", "Manager", "transferable deposit", "prescribed"]
def instr_872_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:2", "13", "", 12, 9, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "4", "", 3, 6, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "5", "", 4, 3, "body"⟩, ⟨"body:6", "5", "", 4, 3, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:8", "4", "", 3, 6, "body"⟩, ⟨"body:8", "5", "", 4, 3, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:9", "9", "2", 8, 1, "body"⟩, ⟨"body:9", "9", "3", 8, 4, "body"⟩, ⟨"body:13", "7", "", 6, 0, "body"⟩]
def instr_872_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-VIII-1890", 240), ("body:4", "ACT-VIII-1890", 240), ("body:9", "ACT-V-1908", 165), ("body:9", "ACT-VII-1870", 214), ("body:10", "ACT-V-1908", 165), ("body:10", "ACT-V-1898", 164), ("body:10", "ACT-V-1898", 164)]
def instr_872_defRefs : List (String × String × Nat) :=
  []
def instr_872 : Instr :=
  { code := "ACT-XLV-1956",
    title := "Transfer of Evacuee Deposits Act, 1956",
    year := 1956,
    sections := instr_872_sections,
    defs := instr_872_defs,
    internalRefs := instr_872_internalRefs,
    externalRefs := instr_872_externalRefs,
    defRefs := instr_872_defRefs }
theorem instr_872_missing_sec : internalMissingSectionFaults instr_872 = [] := by decide +kernel
theorem instr_872_omitted_sec : internalOmittedSectionFaults instr_872 = [] := by decide +kernel
theorem instr_872_missing_sub : internalMissingSubFaults instr_872 = [] := by decide +kernel
theorem instr_872_omitted_sub : internalOmittedSubFaults instr_872 = [] := by decide +kernel
theorem instr_872_external : externalFaults statuteIndex statuteIndexTree instr_872 = [] := by decide +kernel
theorem instr_872_defrefs : defRefFaults instr_872 = [] := by decide +kernel
theorem instr_872_dup_secs : duplicateSectionKeys instr_872 = [] := by decide +kernel
theorem instr_872_dup_subs : duplicateSubPaths instr_872 = [] := by decide +kernel
theorem instr_872_body_gaps : bodySectionGaps instr_872 = [] := by decide +kernel

-- ACT-XIII-1972: Transfer of Evacuee Land (Katchi Abadi) Act, 1972
def instr_873_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Acts", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:appointed day", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Chief Settlement Commissioner", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:evacuee land", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:Katchi Abadi", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩]
def instr_873_defs : List String :=
  ["Acts", "appointed day", "Chief Settlement Commissioner", "evacuee land", "Government", "Katchi Abadi"]
def instr_873_internalRefs : List InternalRef :=
  [⟨"body:2", "2", "1", 1, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "4", "2", 3, 1, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "5", "", 4, 6, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩]
def instr_873_externalRefs : List (String × String × Nat) :=
  [("body:2", "Displaced Persons (Compensation and Rehabilitation) Act, 1958", 962), ("body:2", "Displaced Persons (Land Settlement) Act, 1958", 962), ("body:2", "Pakistan (Administration of Evacuee Property) Act, 1957", 962), ("body:5", "Displaced Persons (Land Settlement) Act, 1958", 962), ("body:5", "Displaced Persons (Compensation and Rehabilitation) Act, 1958", 962), ("body:14", "Transfer of Evacuee Land (Katchi Abadi) Ordinance, 1972", 962)]
def instr_873_defRefs : List (String × String × Nat) :=
  []
def instr_873 : Instr :=
  { code := "ACT-XIII-1972",
    title := "Transfer of Evacuee Land (Katchi Abadi) Act, 1972",
    year := 1972,
    sections := instr_873_sections,
    defs := instr_873_defs,
    internalRefs := instr_873_internalRefs,
    externalRefs := instr_873_externalRefs,
    defRefs := instr_873_defRefs }
theorem instr_873_missing_sec : internalMissingSectionFaults instr_873 = [] := by decide +kernel
theorem instr_873_omitted_sec : internalOmittedSectionFaults instr_873 = [] := by decide +kernel
theorem instr_873_missing_sub : internalMissingSubFaults instr_873 = [] := by decide +kernel
theorem instr_873_omitted_sub : internalOmittedSubFaults instr_873 = [] := by decide +kernel
theorem instr_873_external : externalFaults statuteIndex statuteIndexTree instr_873 = [("body:2", "Displaced Persons (Compensation and Rehabilitation) Act, 1958"), ("body:2", "Displaced Persons (Land Settlement) Act, 1958"), ("body:2", "Pakistan (Administration of Evacuee Property) Act, 1957"), ("body:5", "Displaced Persons (Land Settlement) Act, 1958"), ("body:5", "Displaced Persons (Compensation and Rehabilitation) Act, 1958"), ("body:14", "Transfer of Evacuee Land (Katchi Abadi) Ordinance, 1972")] := by decide +kernel
theorem instr_873_defrefs : defRefFaults instr_873 = [] := by decide +kernel
theorem instr_873_dup_secs : duplicateSectionKeys instr_873 = [] := by decide +kernel
theorem instr_873_dup_subs : duplicateSubPaths instr_873 = [] := by decide +kernel
theorem instr_873_body_gaps : bodySectionGaps instr_873 = [] := by decide +kernel

end PkLaw.Gen
