-- shard-weight: 71147 heavy=false
-- Generated shard pk-acts-26 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-XLIII-1973, ACT-XV-1908, ACT-VI-1898, ORD-XLII-1944, ORD-LIX-1959, ACT-VII-1882, ACT-VII-2004, ACT-IX-1975, ACT-LVIII-1975, ORD-XCVII-2002, ORD-XCVIII-2002, ACT-VII-1974, ACT-II-1947, ACT-XI-1890, ACT-XL-2016, ACT-XXVIII-1977, ACT-X-1911, ACT-XXII-1977, ACT-XXVIII-2018, ACT-XXXIV-2018, ACT-XXIX-1977, ACT-LIX-1975, ACT-III-1900, ACT-IX-1894, ACT-IV-1974, ACT-VI-2012, ORD-VI-2001, ORD-LII-2000, ACT-IX-1968, ORD-XLV-1960, ACT-XX-1941, ORD-LXXIV-2002, PO-4-1979, ACT-IV-2010, ORD-XCIII-2002, ORD-V-2002, ACT-XII-1992, ACT-XXIII-2021, ACT-X-2014, ACT-XVII-1948, ACT-XIX-1925, ORD-X-1965, ORD-XXXVIII-1962, ACT-V-1920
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

-- ACT-XLIII-1973: Port Qasim Authority (PQA) Act, 1973
def instr_695_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:agency", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:building", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Deputy Commissioner", .inForce⟩, ⟨"fa", .inForce⟩, ⟨"def:division concerned", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:goods", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:high-water mark", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:land", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:local body", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:market value", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:port area", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:scheme", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩, ⟨"3/b/iii", .inForce⟩, ⟨"3/b/iv", .inForce⟩, ⟨"3/b/v", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/d/i", .inForce⟩, ⟨"3/d/ii", .inForce⟩, ⟨"3/d/iii", .inForce⟩, ⟨"3/d/iv", .inForce⟩, ⟨"4", .inForce⟩]⟩,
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
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, []⟩]
def instr_695_sections_1 : List Section :=
  [⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "56A", .inForce, []⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "60A", .inForce, []⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, []⟩,
   ⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, []⟩,
   ⟨"body", "69", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "71A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "71B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "71C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩]
def instr_695_sections : List Section :=
  instr_695_sections_0 ++ (instr_695_sections_1)
def instr_695_defs : List String :=
  ["agency", "Authority", "building", "Board", "Chairman", "Deputy Commissioner", "division concerned", "goods", "high-water mark", "land", "local body", "market value", "member", "port area", "regulations", "rules", "scheme"]
def instr_695_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 2, "body"⟩, ⟨"body:2", "6", "", 5, 6, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩, ⟨"body:12", "11", "", 10, 16, "body"⟩, ⟨"body:13", "11", "6", 10, 15, "body"⟩, ⟨"body:13", "13", "1", 12, 0, "body"⟩, ⟨"body:13", "13", "3", 12, 15, "body"⟩, ⟨"body:14", "13", "", 12, 31, "body"⟩, ⟨"body:19", "15", "", 14, 3, "body"⟩, ⟨"body:20", "19", "2", 18, 1, "body"⟩, ⟨"body:20", "19", "3", 18, 2, "body"⟩, ⟨"body:23", "15", "", 14, 3, "body"⟩, ⟨"body:23", "16", "", 15, 2, "body"⟩, ⟨"body:23", "17", "", 16, 0, "body"⟩, ⟨"body:23", "18", "", 17, 3, "body"⟩, ⟨"body:23", "19", "", 18, 4, "body"⟩, ⟨"body:23", "20", "", 19, 5, "body"⟩, ⟨"body:23", "21", "", 20, 2, "body"⟩, ⟨"body:23", "22", "", 21, 0, "body"⟩, ⟨"body:25", "26", "", 25, 0, "body"⟩, ⟨"body:30", "11", "", 10, 16, "body"⟩, ⟨"body:36", "35", "", 34, 8, "body"⟩, ⟨"body:37", "37", "1", 36, 0, "body"⟩, ⟨"body:38", "37", "", 36, 2, "body"⟩, ⟨"body:39", "35", "", 34, 8, "body"⟩, ⟨"body:40", "39", "", 38, 2, "body"⟩, ⟨"body:41", "42", "", 41, 5, "body"⟩, ⟨"body:41", "43", "", 42, 5, "body"⟩, ⟨"body:44", "40", "", 39, 3, "body"⟩, ⟨"body:45", "39", "1", 38, 0, "body"⟩, ⟨"body:48", "48", "2", 47, 1, "body"⟩, ⟨"body:49", "48", "", 47, 3, "body"⟩, ⟨"body:49", "48", "", 47, 3, "body"⟩, ⟨"body:57", "57", "2", 57, 1, "body"⟩, ⟨"body:60", "25", "", 24, 6, "body"⟩, ⟨"body:71", "71", "2", 72, 1, "body"⟩, ⟨"body:71", "71", "1", 72, 0, "body"⟩, ⟨"body:71", "71", "1", 72, 0, "body"⟩, ⟨"body:71B", "71B", "2", 74, 1, "body"⟩, ⟨"body:72", "72", "2/a", 76, 2, "body"⟩, ⟨"body:72", "72", "2/b", 76, 5, "body"⟩, ⟨"body:72", "72", "2/a", 76, 2, "body"⟩, ⟨"body:72", "72", "2/b", 76, 5, "body"⟩, ⟨"body:72", "72", "2/b", 76, 5, "body"⟩, ⟨"body:72", "72", "2/b", 76, 5, "body"⟩, ⟨"body:72", "72", "2/c", 76, 6, "body"⟩, ⟨"body:72", "72", "2/d", 76, 7, "body"⟩]
def instr_695_externalRefs : List (String × String × Nat) :=
  [("body:13", "Companies Ordinance, 1984", 962), ("body:13", "ACT-XV-1908", 414), ("body:24", "ACT-XV-1908", 414), ("body:25", "ACT-XV-1908", 414), ("body:49", "ACT-V-1908", 165), ("body:49", "ACT-V-1898", 164), ("body:49", "ACT-V-1898", 164), ("body:49", "ACT-XLV-1860", 399), ("body:49", "ACT-XLV-1860", 399), ("body:52", "ACT-XLV-1860", 399), ("body:55", "ACT-XV-1908", 414), ("body:57", "ORD-X-1961", 775), ("body:59", "ACT-XLV-1860", 399)]
def instr_695_defRefs : List (String × String × Nat) :=
  []
def instr_695 : Instr :=
  { code := "ACT-XLIII-1973",
    title := "Port Qasim Authority (PQA) Act, 1973",
    year := 1973,
    sections := instr_695_sections,
    defs := instr_695_defs,
    internalRefs := instr_695_internalRefs,
    externalRefs := instr_695_externalRefs,
    defRefs := instr_695_defRefs }
theorem instr_695_missing_sec : internalMissingSectionFaults instr_695 = [] := by decide +kernel
theorem instr_695_omitted_sec : internalOmittedSectionFaults instr_695 = [] := by decide +kernel
theorem instr_695_missing_sub : internalMissingSubFaults instr_695 = [] := by decide +kernel
theorem instr_695_omitted_sub : internalOmittedSubFaults instr_695 = [] := by decide +kernel
theorem instr_695_external : externalFaults statuteIndex statuteIndexTree instr_695 = [("body:13", "Companies Ordinance, 1984")] := by decide +kernel
theorem instr_695_defrefs : defRefFaults instr_695 = [] := by decide +kernel
theorem instr_695_dup_secs : duplicateSectionKeys instr_695 = [] := by decide +kernel
def instr_695_dup_subs_expected_0 : List (String × String) := [("body:20", "3")]
theorem instr_695_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_695_sections_0, [], [], [], []⟩ = instr_695_dup_subs_expected_0 := by decide +kernel
def instr_695_dup_subs_expected_1 : List (String × String) := []
theorem instr_695_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_695_sections_1, [], [], [], []⟩ = instr_695_dup_subs_expected_1 := by decide +kernel
theorem instr_695_dup_subs : duplicateSubPaths instr_695 = instr_695_dup_subs_expected_0 ++ (instr_695_dup_subs_expected_1) := ((splitDupSub instr_695_sections_0 (instr_695_sections_1)).trans (appEq instr_695_dup_subs_0 instr_695_dup_subs_1))
theorem instr_695_body_gaps : bodySectionGaps instr_695 = [] := by decide +kernel

-- ACT-XV-1908: Ports Act, 1908
def instr_696_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"def:Magistrate", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:pilot", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:port", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:ton", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:vessel", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:major port", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/ee", .inForce⟩, ⟨"1/eee", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/jj", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/p/i", .inForce⟩, ⟨"1/p/ii", .inForce⟩, ⟨"1/p/iii", .inForce⟩, ⟨"1/p/iv", .inForce⟩, ⟨"1/p/v", .inForce⟩, ⟨"1/p/vi", .inForce⟩, ⟨"1/p/vii", .inForce⟩, ⟨"1/p/viii", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/q/i", .inForce⟩, ⟨"1/q/ii", .inForce⟩, ⟨"1/q/iii", .inForce⟩, ⟨"1/q/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_696_sections_1 : List Section :=
  [⟨"body", "63", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, []⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, []⟩,
   ⟨"body", "68A", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "68B", .inForce, []⟩,
   ⟨"body", "69", .repealed, []⟩,
   ⟨"sch1", "partII", .omitted, []⟩,
   ⟨"sch1", "partIII", .inForce, []⟩,
   ⟨"sch1", "partV", .omitted, []⟩]
def instr_696_sections : List Section :=
  instr_696_sections_0 ++ (instr_696_sections_1)
def instr_696_defs : List String :=
  ["Magistrate", "pilot", "port", "ton", "vessel", "major port"]
def instr_696_internalRefs : List InternalRef :=
  [⟨"body:1", "31", "", 30, 5, "body"⟩, ⟨"body:1", "32", "", 31, 2, "body"⟩, ⟨"body:3", "17", "", 16, 7, "body"⟩, ⟨"body:4", "31", "", 30, 5, "body"⟩, ⟨"body:4", "32", "", 31, 2, "body"⟩, ⟨"body:4", "31", "", 30, 5, "body"⟩, ⟨"body:4", "32", "", 31, 2, "body"⟩, ⟨"body:4", "4", "1/a", 3, 1, "body"⟩, ⟨"body:4", "4", "1/b", 3, 2, "body"⟩, ⟨"body:4", "4", "2", 3, 4, "body"⟩, ⟨"body:4", "4", "3", 3, 5, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "1/p", 5, 19, "body"⟩, ⟨"body:8", "6", "", 5, 37, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:15", "15", "1", 14, 0, "body"⟩, ⟨"body:21", "6", "1/ee", 5, 6, "body"⟩, ⟨"body:25", "25", "1", 24, 0, "body"⟩, ⟨"body:26", "26", "1", 25, 0, "body"⟩, ⟨"body:29", "29", "1", 28, 0, "body"⟩, ⟨"body:30", "30", "1", 29, 0, "body"⟩, ⟨"body:31", "31", "1", 30, 0, "body"⟩, ⟨"body:31", "31", "1", 30, 0, "body"⟩, ⟨"body:32", "32", "1", 31, 0, "body"⟩, ⟨"body:33", "33", "2", 32, 1, "body"⟩, ⟨"body:34", "36", "", 35, 13, "body"⟩, ⟨"body:35", "35", "1", 34, 0, "body"⟩, ⟨"body:36", "14", "", 13, 4, "body"⟩, ⟨"body:37", "34", "", 33, 1, "body"⟩, ⟨"body:41", "41", "1", 40, 0, "body"⟩, ⟨"body:41", "41", "2", 40, 3, "body"⟩, ⟨"body:44", "42", "", 41, 0, "body"⟩, ⟨"body:44", "42", "", 41, 0, "body"⟩, ⟨"body:44", "59", "", 58, 0, "body"⟩, ⟨"body:45", "43", "", 42, 2, "body"⟩, ⟨"body:45", "44", "2", 43, 1, "body"⟩, ⟨"body:45", "45", "1", 44, 0, "body"⟩, ⟨"body:49", "36", "5/d", 35, 10, "body"⟩, ⟨"body:49", "49", "1", 48, 0, "body"⟩, ⟨"body:50", "36", "2", 35, 1, "body"⟩, ⟨"body:51", "51", "1", 50, 0, "body"⟩, ⟨"body:64", "10", "", 9, 3, "body"⟩, ⟨"body:64", "21", "", 20, 4, "body"⟩, ⟨"body:64", "55", "", 54, 0, "body"⟩, ⟨"body:64", "57", "", 56, 2, "body"⟩, ⟨"body:64", "21", "4", 20, 3, "body"⟩, ⟨"body:68B", "68A", "", 68, 1, "body"⟩]
def instr_696_externalRefs : List (String × String × Nat) :=
  [("body:1", "(for the Regulation of Ports and Port-dues) or to the Indian Ports Act, 1875", 962), ("body:1", "Indian Ports Act, 1889", 962), ("body:3", "ACT-V-1898", 164), ("body:6", "Indian Ports Act, 1889", 962), ("body:17", "Merchant Shipping Act, 1923", 962), ("body:41", "Registration of Ships Act, 1841", 962), ("body:41", "Registration of Ships Act, 1841", 962), ("body:43", "Merchant Shipping Act, 1894", 962), ("body:62", "Merchant Shipping Act, 1894", 962), ("body:63", "Merchant Shipping Act, 1894", 962)]
def instr_696_defRefs : List (String × String × Nat) :=
  []
def instr_696 : Instr :=
  { code := "ACT-XV-1908",
    title := "Ports Act, 1908",
    year := 1908,
    sections := instr_696_sections,
    defs := instr_696_defs,
    internalRefs := instr_696_internalRefs,
    externalRefs := instr_696_externalRefs,
    defRefs := instr_696_defRefs }
theorem instr_696_missing_sec : internalMissingSectionFaults instr_696 = [] := by decide +kernel
theorem instr_696_omitted_sec : internalOmittedSectionFaults instr_696 = [] := by decide +kernel
theorem instr_696_missing_sub : internalMissingSubFaults instr_696 = [] := by decide +kernel
theorem instr_696_omitted_sub : internalOmittedSubFaults instr_696 = [] := by decide +kernel
theorem instr_696_external : externalFaults statuteIndex statuteIndexTree instr_696 = [("body:1", "(for the Regulation of Ports and Port-dues) or to the Indian Ports Act, 1875"), ("body:1", "Indian Ports Act, 1889"), ("body:6", "Indian Ports Act, 1889"), ("body:17", "Merchant Shipping Act, 1923"), ("body:41", "Registration of Ships Act, 1841"), ("body:41", "Registration of Ships Act, 1841"), ("body:43", "Merchant Shipping Act, 1894"), ("body:62", "Merchant Shipping Act, 1894"), ("body:63", "Merchant Shipping Act, 1894")] := by decide +kernel
theorem instr_696_defrefs : defRefFaults instr_696 = [] := by decide +kernel
theorem instr_696_dup_secs : duplicateSectionKeys instr_696 = [] := by decide +kernel
def instr_696_dup_subs_expected_0 : List (String × String) := []
theorem instr_696_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_696_sections_0, [], [], [], []⟩ = instr_696_dup_subs_expected_0 := by decide +kernel
def instr_696_dup_subs_expected_1 : List (String × String) := []
theorem instr_696_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_696_sections_1, [], [], [], []⟩ = instr_696_dup_subs_expected_1 := by decide +kernel
theorem instr_696_dup_subs : duplicateSubPaths instr_696 = instr_696_dup_subs_expected_0 ++ (instr_696_dup_subs_expected_1) := ((splitDupSub instr_696_sections_0 (instr_696_sections_1)).trans (appEq instr_696_dup_subs_0 instr_696_dup_subs_1))
theorem instr_696_body_gaps : bodySectionGaps instr_696 = [] := by decide +kernel

-- ACT-VI-1898: Post Office Act, 1898
def instr_697_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Director General", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:mail bag", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:mail ship", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:officer of the Post Office", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:postage", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:postage stamp", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:post office", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:postal article", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Post Master General", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Post Office", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "24A", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "27A", .inForce, []⟩,
   ⟨"body", "27B", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "27C", .inForce, []⟩,
   ⟨"body", "27D", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_697_sections_1 : List Section :=
  [⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, []⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, []⟩,
   ⟨"body", "69", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, []⟩,
   ⟨"body", "72", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, []⟩,
   ⟨"body", "76", .repealed, []⟩,
   ⟨"body", "77", .omitted, []⟩]
def instr_697_sections : List Section :=
  instr_697_sections_0 ++ (instr_697_sections_1)
def instr_697_defs : List String :=
  ["Director General", "mail bag", "mail ship", "officer of the Post Office", "postage", "postage stamp", "post office", "postal article", "Post Master General", "Post Office"]
def instr_697_internalRefs : List InternalRef :=
  [⟨"body:4", "5", "", 4, 3, "body"⟩, ⟨"body:16", "16", "", 15, 11, "body"⟩, ⟨"body:18", "18", "1", 16, 0, "body"⟩, ⟨"body:21", "21", "2/a", 19, 2, "body"⟩, ⟨"body:21", "21", "2/b", 19, 3, "body"⟩, ⟨"body:23", "20", "a", 18, 0, "body"⟩, ⟨"body:23", "21", "", 19, 8, "body"⟩, ⟨"body:23", "19", "", 17, 2, "body"⟩, ⟨"body:23", "20", "", 18, 2, "body"⟩, ⟨"body:23", "23", "1", 21, 0, "body"⟩, ⟨"body:26", "26", "1", 25, 0, "body"⟩, ⟨"body:27", "27", "2", 26, 3, "body"⟩, ⟨"body:27B", "27B", "1", 28, 0, "body"⟩, ⟨"body:27B", "27B", "1", 28, 0, "body"⟩, ⟨"body:27B", "27B", "1/a", 28, 2, "body"⟩, ⟨"body:27B", "27B", "1/b", 28, 5, "body"⟩, ⟨"body:27C", "27B", "3", 28, 7, "body"⟩, ⟨"body:27D", "27B", "", 28, 10, "body"⟩, ⟨"body:32", "30", "", 33, 2, "body"⟩, ⟨"body:35", "35", "2/e", 38, 9, "body"⟩, ⟨"body:38", "37", "3", 40, 4, "body"⟩, ⟨"body:41", "4", "", 3, 6, "body"⟩, ⟨"body:44", "43", "", 46, 5, "body"⟩, ⟨"body:58", "4", "", 3, 6, "body"⟩, ⟨"body:59", "5", "", 4, 3, "body"⟩, ⟨"body:60", "16", "3/a", 15, 3, "body"⟩, ⟨"body:60", "16", "", 15, 11, "body"⟩, ⟨"body:61", "19", "", 17, 2, "body"⟩, ⟨"body:61", "20", "", 18, 2, "body"⟩, ⟨"body:61", "19", "", 17, 2, "body"⟩, ⟨"body:61", "20", "", 18, 2, "body"⟩, ⟨"body:65", "40", "", 43, 0, "body"⟩, ⟨"body:65", "41", "", 44, 2, "body"⟩, ⟨"body:66", "4", "", 3, 6, "body"⟩, ⟨"body:72", "51", "", 54, 0, "body"⟩, ⟨"body:72", "53", "", 56, 1, "body"⟩, ⟨"body:72", "54", "a", 57, 0, "body"⟩, ⟨"body:72", "54", "b", 57, 1, "body"⟩]
def instr_697_externalRefs : List (String × String × Nat) :=
  [("body:16", "ACT-XLV-1860", 399), ("body:16", "ACT-XLV-1860", 399), ("body:24A", "ACT-IV-1969", 87), ("body:25", "ACT-IV-1969", 87), ("body:27A", "West Pakistan Press and Publications Ordinance, 1963", 962), ("body:27B", "West Pakistan Press and Publications Ordinance, 1963", 962), ("body:27B", "ACT-XLV-1860", 399), ("body:27B", "West Pakistan Press and Publications Ordinance, 1963", 962), ("body:27C", "ACT-V-1898", 164), ("body:27C", "ACT-V-1898", 164), ("body:57", "ACT-V-1898", 164), ("body:67", "ACT-V-1898", 164)]
def instr_697_defRefs : List (String × String × Nat) :=
  []
def instr_697 : Instr :=
  { code := "ACT-VI-1898",
    title := "Post Office Act, 1898",
    year := 1898,
    sections := instr_697_sections,
    defs := instr_697_defs,
    internalRefs := instr_697_internalRefs,
    externalRefs := instr_697_externalRefs,
    defRefs := instr_697_defRefs }
theorem instr_697_missing_sec : internalMissingSectionFaults instr_697 = [] := by decide +kernel
theorem instr_697_omitted_sec : internalOmittedSectionFaults instr_697 = [] := by decide +kernel
theorem instr_697_missing_sub : internalMissingSubFaults instr_697 = [("body:35", "35", "2/e")] := by decide +kernel
theorem instr_697_omitted_sub : internalOmittedSubFaults instr_697 = [] := by decide +kernel
theorem instr_697_external : externalFaults statuteIndex statuteIndexTree instr_697 = [("body:27A", "West Pakistan Press and Publications Ordinance, 1963"), ("body:27B", "West Pakistan Press and Publications Ordinance, 1963"), ("body:27B", "West Pakistan Press and Publications Ordinance, 1963")] := by decide +kernel
theorem instr_697_defrefs : defRefFaults instr_697 = [] := by decide +kernel
theorem instr_697_dup_secs : duplicateSectionKeys instr_697 = [] := by decide +kernel
def instr_697_dup_subs_expected_0 : List (String × String) := [("body:16", "1"), ("body:16", "2")]
theorem instr_697_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_697_sections_0, [], [], [], []⟩ = instr_697_dup_subs_expected_0 := by decide +kernel
def instr_697_dup_subs_expected_1 : List (String × String) := []
theorem instr_697_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_697_sections_1, [], [], [], []⟩ = instr_697_dup_subs_expected_1 := by decide +kernel
theorem instr_697_dup_subs : duplicateSubPaths instr_697 = instr_697_dup_subs_expected_0 ++ (instr_697_dup_subs_expected_1) := ((splitDupSub instr_697_sections_0 (instr_697_sections_1)).trans (appEq instr_697_dup_subs_0 instr_697_dup_subs_1))
theorem instr_697_body_gaps : bodySectionGaps instr_697 = [17] := by decide +kernel

-- ORD-XLII-1944: Post Office National Savings Certificates Ordinance, 1944
def instr_698_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:minor", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:savings certificate", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:transfer", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩]
def instr_698_defs : List String :=
  ["minor", "savings certificate", "transfer"]
def instr_698_internalRefs : List InternalRef :=
  [⟨"body:2", "1", "2/a", 0, 2, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "1", "2/b", 0, 3, "body"⟩, ⟨"body:6", "1", "2/b", 0, 3, "body"⟩]
def instr_698_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IX-1875", 103), ("body:4", "ACT-V-1873", 162)]
def instr_698_defRefs : List (String × String × Nat) :=
  []
def instr_698 : Instr :=
  { code := "ORD-XLII-1944",
    title := "Post Office National Savings Certificates Ordinance, 1944",
    year := 1944,
    sections := instr_698_sections,
    defs := instr_698_defs,
    internalRefs := instr_698_internalRefs,
    externalRefs := instr_698_externalRefs,
    defRefs := instr_698_defRefs }
theorem instr_698_missing_sec : internalMissingSectionFaults instr_698 = [] := by decide +kernel
theorem instr_698_omitted_sec : internalOmittedSectionFaults instr_698 = [] := by decide +kernel
theorem instr_698_missing_sub : internalMissingSubFaults instr_698 = [] := by decide +kernel
theorem instr_698_omitted_sub : internalOmittedSubFaults instr_698 = [] := by decide +kernel
theorem instr_698_external : externalFaults statuteIndex statuteIndexTree instr_698 = [] := by decide +kernel
theorem instr_698_defrefs : defRefFaults instr_698 = [] := by decide +kernel
theorem instr_698_dup_secs : duplicateSectionKeys instr_698 = [] := by decide +kernel
theorem instr_698_dup_subs : duplicateSubPaths instr_698 = [] := by decide +kernel
theorem instr_698_body_gaps : bodySectionGaps instr_698 = [] := by decide +kernel

-- ORD-LIX-1959: Power Alcohol Ordinance, 1959
def instr_699_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:molasses", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:petrol", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:power alcohol", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩]
def instr_699_defs : List String :=
  ["molasses", "petrol", "power alcohol"]
def instr_699_internalRefs : List InternalRef :=
  [⟨"body:1", "2", "", 1, 6, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:6", "3", "", 2, 2, "body"⟩, ⟨"body:6", "5", "", 4, 3, "body"⟩]
def instr_699_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XXX-1934", 586)]
def instr_699_defRefs : List (String × String × Nat) :=
  []
def instr_699 : Instr :=
  { code := "ORD-LIX-1959",
    title := "Power Alcohol Ordinance, 1959",
    year := 1959,
    sections := instr_699_sections,
    defs := instr_699_defs,
    internalRefs := instr_699_internalRefs,
    externalRefs := instr_699_externalRefs,
    defRefs := instr_699_defRefs }
theorem instr_699_missing_sec : internalMissingSectionFaults instr_699 = [] := by decide +kernel
theorem instr_699_omitted_sec : internalOmittedSectionFaults instr_699 = [] := by decide +kernel
theorem instr_699_missing_sub : internalMissingSubFaults instr_699 = [] := by decide +kernel
theorem instr_699_omitted_sub : internalOmittedSubFaults instr_699 = [] := by decide +kernel
theorem instr_699_external : externalFaults statuteIndex statuteIndexTree instr_699 = [] := by decide +kernel
theorem instr_699_defrefs : defRefFaults instr_699 = [] := by decide +kernel
theorem instr_699_dup_secs : duplicateSectionKeys instr_699 = [] := by decide +kernel
theorem instr_699_dup_subs : duplicateSubPaths instr_699 = [] := by decide +kernel
theorem instr_699_body_gaps : bodySectionGaps instr_699 = [] := by decide +kernel

-- ACT-VII-1882: Powers-of-Attorney Act, 1882
def instr_700_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .omitted⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .repealed, []⟩]
def instr_700_defs : List String :=
  []
def instr_700_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "a", 3, 0, "body"⟩, ⟨"body:4", "4", "b", 3, 1, "body"⟩, ⟨"body:4", "4", "c", 3, 2, "body"⟩]
def instr_700_externalRefs : List (String × String × Nat) :=
  []
def instr_700_defRefs : List (String × String × Nat) :=
  []
def instr_700 : Instr :=
  { code := "ACT-VII-1882",
    title := "Powers-of-Attorney Act, 1882",
    year := 1882,
    sections := instr_700_sections,
    defs := instr_700_defs,
    internalRefs := instr_700_internalRefs,
    externalRefs := instr_700_externalRefs,
    defRefs := instr_700_defRefs }
theorem instr_700_missing_sec : internalMissingSectionFaults instr_700 = [] := by decide +kernel
theorem instr_700_omitted_sec : internalOmittedSectionFaults instr_700 = [] := by decide +kernel
theorem instr_700_missing_sub : internalMissingSubFaults instr_700 = [] := by decide +kernel
theorem instr_700_omitted_sub : internalOmittedSubFaults instr_700 = [] := by decide +kernel
theorem instr_700_external : externalFaults statuteIndex statuteIndexTree instr_700 = [] := by decide +kernel
theorem instr_700_defrefs : defRefFaults instr_700 = [] := by decide +kernel
theorem instr_700_dup_secs : duplicateSectionKeys instr_700 = [] := by decide +kernel
theorem instr_700_dup_subs : duplicateSubPaths instr_700 = [] := by decide +kernel
theorem instr_700_body_gaps : bodySectionGaps instr_700 = [] := by decide +kernel

-- ACT-VII-2004: President to hold Another Office Act, 2004
def instr_701_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"prov", .inForce⟩]⟩]
def instr_701_defs : List String :=
  []
def instr_701_internalRefs : List InternalRef :=
  []
def instr_701_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_701_defRefs : List (String × String × Nat) :=
  []
def instr_701 : Instr :=
  { code := "ACT-VII-2004",
    title := "President to hold Another Office Act, 2004",
    year := 2004,
    sections := instr_701_sections,
    defs := instr_701_defs,
    internalRefs := instr_701_internalRefs,
    externalRefs := instr_701_externalRefs,
    defRefs := instr_701_defRefs }
theorem instr_701_missing_sec : internalMissingSectionFaults instr_701 = [] := by decide +kernel
theorem instr_701_omitted_sec : internalOmittedSectionFaults instr_701 = [] := by decide +kernel
theorem instr_701_missing_sub : internalMissingSubFaults instr_701 = [] := by decide +kernel
theorem instr_701_omitted_sub : internalOmittedSubFaults instr_701 = [] := by decide +kernel
theorem instr_701_external : externalFaults statuteIndex statuteIndexTree instr_701 = [("body:2", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_701_defrefs : defRefFaults instr_701 = [] := by decide +kernel
theorem instr_701_dup_secs : duplicateSectionKeys instr_701 = [] := by decide +kernel
theorem instr_701_dup_subs : duplicateSubPaths instr_701 = [] := by decide +kernel
theorem instr_701_body_gaps : bodySectionGaps instr_701 = [] := by decide +kernel

-- ACT-IX-1975: President's Pension Act, 1974
def instr_702_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .omitted⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .omitted, []⟩]
def instr_702_defs : List String :=
  []
def instr_702_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩]
def instr_702_externalRefs : List (String × String × Nat) :=
  []
def instr_702_defRefs : List (String × String × Nat) :=
  []
def instr_702 : Instr :=
  { code := "ACT-IX-1975",
    title := "President's Pension Act, 1974",
    year := 1974,
    sections := instr_702_sections,
    defs := instr_702_defs,
    internalRefs := instr_702_internalRefs,
    externalRefs := instr_702_externalRefs,
    defRefs := instr_702_defRefs }
theorem instr_702_missing_sec : internalMissingSectionFaults instr_702 = [] := by decide +kernel
theorem instr_702_omitted_sec : internalOmittedSectionFaults instr_702 = [] := by decide +kernel
theorem instr_702_missing_sub : internalMissingSubFaults instr_702 = [] := by decide +kernel
theorem instr_702_omitted_sub : internalOmittedSubFaults instr_702 = [] := by decide +kernel
theorem instr_702_external : externalFaults statuteIndex statuteIndexTree instr_702 = [] := by decide +kernel
theorem instr_702_defrefs : defRefFaults instr_702 = [] := by decide +kernel
theorem instr_702_dup_secs : duplicateSectionKeys instr_702 = [] := by decide +kernel
theorem instr_702_dup_subs : duplicateSubPaths instr_702 = [] := by decide +kernel
theorem instr_702_body_gaps : bodySectionGaps instr_702 = [] := by decide +kernel

-- ACT-LVIII-1975: President's Salary, Allowances and Privileges Act, 1975
def instr_703_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:family of the President", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:furniture", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"e", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"e/iii", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:aircraft", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:official residence", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:year", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .omitted⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "16A", .omitted, []⟩,
   ⟨"body", "17", .omitted, []⟩]
def instr_703_defs : List String :=
  ["family of the President", "furniture", "Government", "aircraft", "official residence", "prescribed", "year"]
def instr_703_internalRefs : List InternalRef :=
  [⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩, ⟨"body:14", "14", "1/c", 13, 3, "body"⟩, ⟨"body:14", "14", "1/e", 13, 5, "body"⟩]
def instr_703_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962)]
def instr_703_defRefs : List (String × String × Nat) :=
  []
def instr_703 : Instr :=
  { code := "ACT-LVIII-1975",
    title := "President's Salary, Allowances and Privileges Act, 1975",
    year := 1975,
    sections := instr_703_sections,
    defs := instr_703_defs,
    internalRefs := instr_703_internalRefs,
    externalRefs := instr_703_externalRefs,
    defRefs := instr_703_defRefs }
theorem instr_703_missing_sec : internalMissingSectionFaults instr_703 = [] := by decide +kernel
theorem instr_703_omitted_sec : internalOmittedSectionFaults instr_703 = [] := by decide +kernel
theorem instr_703_missing_sub : internalMissingSubFaults instr_703 = [] := by decide +kernel
theorem instr_703_omitted_sub : internalOmittedSubFaults instr_703 = [] := by decide +kernel
theorem instr_703_external : externalFaults statuteIndex statuteIndexTree instr_703 = [("body:2", "the Constitution of the Islamic Republic of Pakistan")] := by decide +kernel
theorem instr_703_defrefs : defRefFaults instr_703 = [] := by decide +kernel
theorem instr_703_dup_secs : duplicateSectionKeys instr_703 = [] := by decide +kernel
theorem instr_703_dup_subs : duplicateSubPaths instr_703 = [] := by decide +kernel
theorem instr_703_body_gaps : bodySectionGaps instr_703 = [] := by decide +kernel

-- ORD-XCVII-2002: Press Council of Pakistan Ordinance, 2002
def instr_704_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Council", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:document", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:editor", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:journalist", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:newspaper", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:news agency", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:publisher", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Registrar", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"1/xii", .inForce⟩, ⟨"1/xiii", .inForce⟩, ⟨"1/xiv", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/a", .inForce⟩, ⟨"10/b", .inForce⟩, ⟨"10/c", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩]
def instr_704_defs : List String :=
  ["Chairman", "Commission", "Council", "document", "editor", "Government", "journalist", "member", "newspaper", "news agency", "prescribed", "publisher", "Registrar"]
def instr_704_internalRefs : List InternalRef :=
  [⟨"body:2", "9", "", 8, 6, "body"⟩, ⟨"body:2", "3", "", 2, 5, "body"⟩, ⟨"body:4", "4", "5", 3, 4, "body"⟩, ⟨"body:7", "6", "", 5, 12, "body"⟩, ⟨"body:7", "6", "", 5, 12, "body"⟩, ⟨"body:7", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "7", "5", 6, 4, "body"⟩, ⟨"body:7", "7", "6", 6, 5, "body"⟩, ⟨"body:7", "7", "7", 6, 6, "body"⟩, ⟨"body:10", "10", "2", 9, 2, "body"⟩, ⟨"body:10", "10", "9", 9, 9, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:20", "5", "", 4, 3, "body"⟩]
def instr_704_externalRefs : List (String × String × Nat) :=
  [("body:5", "ORD-X-1961", 775), ("body:21", "ACT-XLV-1860", 399)]
def instr_704_defRefs : List (String × String × Nat) :=
  []
def instr_704 : Instr :=
  { code := "ORD-XCVII-2002",
    title := "Press Council of Pakistan Ordinance, 2002",
    year := 2002,
    sections := instr_704_sections,
    defs := instr_704_defs,
    internalRefs := instr_704_internalRefs,
    externalRefs := instr_704_externalRefs,
    defRefs := instr_704_defRefs }
theorem instr_704_missing_sec : internalMissingSectionFaults instr_704 = [] := by decide +kernel
theorem instr_704_omitted_sec : internalOmittedSectionFaults instr_704 = [] := by decide +kernel
theorem instr_704_missing_sub : internalMissingSubFaults instr_704 = [] := by decide +kernel
theorem instr_704_omitted_sub : internalOmittedSubFaults instr_704 = [] := by decide +kernel
theorem instr_704_external : externalFaults statuteIndex statuteIndexTree instr_704 = [] := by decide +kernel
theorem instr_704_defrefs : defRefFaults instr_704 = [] := by decide +kernel
theorem instr_704_dup_secs : duplicateSectionKeys instr_704 = [] := by decide +kernel
theorem instr_704_dup_subs : duplicateSubPaths instr_704 = [] := by decide +kernel
theorem instr_704_body_gaps : bodySectionGaps instr_704 = [] := by decide +kernel

-- ORD-XCVIII-2002: Press Newspapers, News Agencies and Books Registration Ordinance, 2002
def instr_705_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:authenticated declaration", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:book", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:editor", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:form", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Federal Government", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:newspaper", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:news-sheet", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:paper", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:printer", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:printing press", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:Press Registrar", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:printed", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Province", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:publisher", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Page In-charge", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:Register", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:unauthorised newspaper", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:unauthorised news-sheet", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:unauthorised press", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:unauthorised news agency", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"3", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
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
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩]
def instr_705_defs : List String :=
  ["authenticated declaration", "book", "editor", "form", "Federal Government", "Government", "newspaper", "news-sheet", "paper", "prescribed", "printer", "printing press", "Press Registrar", "printed", "Province", "publisher", "Page In-charge", "Register", "rules", "unauthorised newspaper", "unauthorised news-sheet", "unauthorised press", "unauthorised news agency"]
def instr_705_internalRefs : List InternalRef :=
  [⟨"body:2", "6", "", 5, 6, "body"⟩, ⟨"body:2", "10", "", 9, 9, "body"⟩, ⟨"body:2", "6", "", 5, 6, "body"⟩, ⟨"body:2", "6", "", 5, 6, "body"⟩, ⟨"body:2", "39", "", 38, 0, "body"⟩, ⟨"body:2", "6", "", 5, 6, "body"⟩, ⟨"body:2", "40", "", 39, 11, "body"⟩, ⟨"body:2", "6", "", 5, 6, "body"⟩, ⟨"body:2", "4", "", 3, 9, "body"⟩, ⟨"body:2", "6", "", 5, 6, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:4", "4", "3", 3, 2, "body"⟩, ⟨"body:4", "4", "2", 3, 1, "body"⟩, ⟨"body:4", "4", "3", 3, 2, "body"⟩, ⟨"body:5", "3", "", 2, 0, "body"⟩, ⟨"body:6", "6", "5", 5, 4, "body"⟩, ⟨"body:7", "6", "", 5, 6, "body"⟩, ⟨"body:8", "6", "", 5, 6, "body"⟩, ⟨"body:8", "6", "", 5, 6, "body"⟩, ⟨"body:8", "8", "1", 7, 0, "body"⟩, ⟨"body:9", "6", "", 5, 6, "body"⟩, ⟨"body:10", "6", "", 5, 6, "body"⟩, ⟨"body:10", "10", "2", 9, 2, "body"⟩, ⟨"body:10", "10", "3", 9, 1, "body"⟩, ⟨"body:10", "10", "2", 9, 2, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "2", 9, 2, "body"⟩, ⟨"body:11", "6", "", 5, 6, "body"⟩, ⟨"body:11", "10", "", 9, 9, "body"⟩, ⟨"body:11", "6", "", 5, 6, "body"⟩, ⟨"body:11", "6", "", 5, 6, "body"⟩, ⟨"body:11", "6", "", 5, 6, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "3", 10, 2, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩, ⟨"body:11", "11", "3", 10, 2, "body"⟩, ⟨"body:13", "10", "", 9, 9, "body"⟩, ⟨"body:13", "10", "", 9, 9, "body"⟩, ⟨"body:16", "6", "", 5, 6, "body"⟩, ⟨"body:17", "6", "", 5, 6, "body"⟩, ⟨"body:17", "14", "", 13, 2, "body"⟩, ⟨"body:18", "15", "", 14, 0, "body"⟩, ⟨"body:22", "21", "", 20, 4, "body"⟩, ⟨"body:23", "21", "", 20, 4, "body"⟩, ⟨"body:25", "3", "", 2, 0, "body"⟩, ⟨"body:26", "4", "", 3, 9, "body"⟩, ⟨"body:29", "16", "", 15, 0, "body"⟩, ⟨"body:31", "21", "", 20, 4, "body"⟩, ⟨"body:32", "24", "", 23, 0, "body"⟩, ⟨"body:33", "31", "", 30, 0, "body"⟩, ⟨"body:33", "32", "", 31, 0, "body"⟩, ⟨"body:37", "21", "", 20, 4, "body"⟩, ⟨"body:43", "6", "", 5, 6, "body"⟩]
def instr_705_externalRefs : List (String × String × Nat) :=
  [("body:6", "ORD-XCVII-2002", 782), ("body:33", "ACT-V-1898", 164), ("body:33", "ACT-XLV-1860", 399), ("body:43", "ACT-V-1898", 164), ("body:45", "West Pakistan Press and Publications Ordinance, 1963", 962), ("body:45", "West Pakistan Press and Publications Ordinance, 1963", 962)]
def instr_705_defRefs : List (String × String × Nat) :=
  []
def instr_705 : Instr :=
  { code := "ORD-XCVIII-2002",
    title := "Press Newspapers, News Agencies and Books Registration Ordinance, 2002",
    year := 2002,
    sections := instr_705_sections,
    defs := instr_705_defs,
    internalRefs := instr_705_internalRefs,
    externalRefs := instr_705_externalRefs,
    defRefs := instr_705_defRefs }
theorem instr_705_missing_sec : internalMissingSectionFaults instr_705 = [] := by decide +kernel
theorem instr_705_omitted_sec : internalOmittedSectionFaults instr_705 = [] := by decide +kernel
theorem instr_705_missing_sub : internalMissingSubFaults instr_705 = [] := by decide +kernel
theorem instr_705_omitted_sub : internalOmittedSubFaults instr_705 = [] := by decide +kernel
theorem instr_705_external : externalFaults statuteIndex statuteIndexTree instr_705 = [("body:45", "West Pakistan Press and Publications Ordinance, 1963"), ("body:45", "West Pakistan Press and Publications Ordinance, 1963")] := by decide +kernel
theorem instr_705_defrefs : defRefFaults instr_705 = [] := by decide +kernel
theorem instr_705_dup_secs : duplicateSectionKeys instr_705 = [] := by decide +kernel
theorem instr_705_dup_subs : duplicateSubPaths instr_705 = [("body:10", "3")] := by decide +kernel
theorem instr_705_body_gaps : bodySectionGaps instr_705 = [] := by decide +kernel

-- ACT-VII-1974: Prevention of Anti-National Activities Act, 1974
def instr_706_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:association", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:secession of a part of the territory of Pakistan from the Federation", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Tribunal", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:anti-national association", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_706_defs : List String :=
  ["association", "prescribed", "secession of a part of the territory of Pakistan from the Federation", "Tribunal", "anti-national association"]
def instr_706_internalRefs : List InternalRef :=
  [⟨"body:2", "5", "", 4, 11, "body"⟩, ⟨"body:4", "3", "", 2, 8, "body"⟩, ⟨"body:4", "9", "", 8, 0, "body"⟩, ⟨"body:4", "3", "", 2, 8, "body"⟩, ⟨"body:4", "4", "3", 3, 2, "body"⟩, ⟨"body:5", "9", "", 8, 0, "body"⟩, ⟨"body:6", "3", "", 2, 8, "body"⟩, ⟨"body:6", "4", "", 3, 4, "body"⟩, ⟨"body:6", "3", "", 2, 8, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:7", "3", "", 2, 8, "body"⟩, ⟨"body:7", "7", "3", 6, 2, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "2", 6, 1, "body"⟩, ⟨"body:8", "3", "", 2, 8, "body"⟩, ⟨"body:8", "8", "4", 7, 4, "body"⟩, ⟨"body:8", "8", "4", 7, 4, "body"⟩, ⟨"body:8", "8", "3", 7, 3, "body"⟩, ⟨"body:8", "8", "4", 7, 4, "body"⟩, ⟨"body:8", "8", "3", 7, 3, "body"⟩, ⟨"body:8", "8", "4", 7, 4, "body"⟩, ⟨"body:9", "4", "3", 3, 2, "body"⟩, ⟨"body:9", "7", "4", 6, 3, "body"⟩, ⟨"body:9", "8", "8", 7, 10, "body"⟩, ⟨"body:10", "3", "", 2, 8, "body"⟩, ⟨"body:11", "7", "1", 6, 0, "body"⟩, ⟨"body:12", "8", "4", 7, 4, "body"⟩, ⟨"body:12", "8", "3", 7, 3, "body"⟩, ⟨"body:13", "3", "", 2, 8, "body"⟩, ⟨"body:15", "3", "", 2, 8, "body"⟩, ⟨"body:15", "7", "", 6, 6, "body"⟩, ⟨"body:15", "8", "", 7, 13, "body"⟩, ⟨"body:18", "7", "", 6, 6, "body"⟩, ⟨"body:18", "8", "", 7, 13, "body"⟩]
def instr_706_externalRefs : List (String × String × Nat) :=
  [("body:5", "ACT-V-1908", 165), ("body:5", "ACT-XLV-1860", 399), ("body:5", "ACT-XLV-1860", 399), ("body:5", "ACT-V-1898", 164), ("body:7", "ACT-V-1898", 164), ("body:9", "ACT-V-1908", 165), ("body:11", "ACT-V-1898", 164), ("body:21", "Prevention of Anti-National Activities Ordinance, 1973", 962), ("body:21", "Prevention of Anti-National Activities Ordinance, 1973", 962)]
def instr_706_defRefs : List (String × String × Nat) :=
  []
def instr_706 : Instr :=
  { code := "ACT-VII-1974",
    title := "Prevention of Anti-National Activities Act, 1974",
    year := 1974,
    sections := instr_706_sections,
    defs := instr_706_defs,
    internalRefs := instr_706_internalRefs,
    externalRefs := instr_706_externalRefs,
    defRefs := instr_706_defRefs }
theorem instr_706_missing_sec : internalMissingSectionFaults instr_706 = [] := by decide +kernel
theorem instr_706_omitted_sec : internalOmittedSectionFaults instr_706 = [] := by decide +kernel
theorem instr_706_missing_sub : internalMissingSubFaults instr_706 = [] := by decide +kernel
theorem instr_706_omitted_sub : internalOmittedSubFaults instr_706 = [] := by decide +kernel
theorem instr_706_external : externalFaults statuteIndex statuteIndexTree instr_706 = [("body:21", "Prevention of Anti-National Activities Ordinance, 1973"), ("body:21", "Prevention of Anti-National Activities Ordinance, 1973")] := by decide +kernel
theorem instr_706_defrefs : defRefFaults instr_706 = [] := by decide +kernel
theorem instr_706_dup_secs : duplicateSectionKeys instr_706 = [] := by decide +kernel
theorem instr_706_dup_subs : duplicateSubPaths instr_706 = [] := by decide +kernel
theorem instr_706_body_gaps : bodySectionGaps instr_706 = [] := by decide +kernel

-- ACT-II-1947: Prevention of Corruption Act, 1947
def instr_707_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:public servant", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "5C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .omitted, []⟩,
   ⟨"body", "7", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩]⟩]
def instr_707_defs : List String :=
  ["public servant"]
def instr_707_internalRefs : List InternalRef :=
  [⟨"body:5", "5", "2", 4, 7, "body"⟩, ⟨"body:5B", "5B", "1", 5, 0, "body"⟩, ⟨"body:5B", "5B", "1", 5, 0, "body"⟩, ⟨"body:5C", "5C", "1", 6, 0, "body"⟩, ⟨"body:7", "5", "2", 4, 7, "body"⟩]
def instr_707_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XLV-1860", 399), ("body:3", "ACT-XLV-1860", 399), ("body:3", "ACT-XLV-1860", 399), ("body:3", "ACT-XLV-1860", 399), ("body:3", "ACT-V-1898", 164), ("body:4", "ACT-XLV-1860", 399), ("body:4", "ACT-XLV-1860", 399), ("body:4", "ACT-XLV-1860", 399), ("body:5", "ACT-XLV-1860", 399), ("body:5", "ACT-V-1898", 164), ("body:5", "ACT-XLV-1860", 399), ("body:5C", "ACT-IX-1872", 102), ("body:7", "ACT-XLV-1860", 399), ("body:7", "ACT-XLV-1860", 399)]
def instr_707_defRefs : List (String × String × Nat) :=
  []
def instr_707 : Instr :=
  { code := "ACT-II-1947",
    title := "Prevention of Corruption Act, 1947",
    year := 1947,
    sections := instr_707_sections,
    defs := instr_707_defs,
    internalRefs := instr_707_internalRefs,
    externalRefs := instr_707_externalRefs,
    defRefs := instr_707_defRefs }
theorem instr_707_missing_sec : internalMissingSectionFaults instr_707 = [] := by decide +kernel
theorem instr_707_omitted_sec : internalOmittedSectionFaults instr_707 = [] := by decide +kernel
theorem instr_707_missing_sub : internalMissingSubFaults instr_707 = [] := by decide +kernel
theorem instr_707_omitted_sub : internalOmittedSubFaults instr_707 = [] := by decide +kernel
theorem instr_707_external : externalFaults statuteIndex statuteIndexTree instr_707 = [] := by decide +kernel
theorem instr_707_defrefs : defRefFaults instr_707 = [] := by decide +kernel
theorem instr_707_dup_secs : duplicateSectionKeys instr_707 = [] := by decide +kernel
theorem instr_707_dup_subs : duplicateSubPaths instr_707 = [] := by decide +kernel
theorem instr_707_body_gaps : bodySectionGaps instr_707 = [] := by decide +kernel

-- ACT-XI-1890: Prevention of Cruelty to Animals Act, 1890
def instr_708_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:animal", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:Street", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "3A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "5A", .inForce, []⟩,
   ⟨"body", "5B", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "6A", .inForce, []⟩,
   ⟨"body", "6B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6C", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "7A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩]
def instr_708_defs : List String :=
  ["animal", "Street"]
def instr_708_internalRefs : List InternalRef :=
  [⟨"body:1", "1", "2", 0, 1, "body"⟩, ⟨"body:1", "1", "2", 0, 1, "body"⟩, ⟨"body:1", "1", "3", 0, 2, "body"⟩, ⟨"body:5B", "5", "", 5, 0, "body"⟩, ⟨"body:5B", "5A", "", 6, 0, "body"⟩, ⟨"body:6A", "3A", "", 3, 2, "body"⟩, ⟨"body:6A", "6", "", 8, 0, "body"⟩, ⟨"body:6A", "4", "", 4, 3, "body"⟩, ⟨"body:6B", "15", "", 21, 10, "body"⟩, ⟨"body:6B", "15", "", 21, 10, "body"⟩, ⟨"body:7A", "5", "", 5, 0, "body"⟩, ⟨"body:12", "1", "", 0, 4, "body"⟩, ⟨"body:12", "9", "", 15, 0, "body"⟩, ⟨"body:12", "10", "", 16, 2, "body"⟩, ⟨"body:12", "6A", "", 9, 0, "body"⟩, ⟨"body:12", "7A", "", 13, 2, "body"⟩, ⟨"body:12", "8", "", 14, 2, "body"⟩, ⟨"body:12", "15", "", 21, 10, "body"⟩, ⟨"body:12", "4", "", 4, 3, "body"⟩, ⟨"body:14", "15", "", 21, 10, "body"⟩, ⟨"body:15", "4", "", 4, 3, "body"⟩, ⟨"body:15", "4", "", 4, 3, "body"⟩, ⟨"body:16", "14", "", 20, 0, "body"⟩]
def instr_708_externalRefs : List (String × String × Nat) :=
  [("body:8", "ACT-V-1898", 164), ("body:13", "ACT-V-1898", 164), ("body:16", "ACT-XLV-1860", 399), ("body:17", "ACT-XLV-1860", 399)]
def instr_708_defRefs : List (String × String × Nat) :=
  []
def instr_708 : Instr :=
  { code := "ACT-XI-1890",
    title := "Prevention of Cruelty to Animals Act, 1890",
    year := 1890,
    sections := instr_708_sections,
    defs := instr_708_defs,
    internalRefs := instr_708_internalRefs,
    externalRefs := instr_708_externalRefs,
    defRefs := instr_708_defRefs }
theorem instr_708_missing_sec : internalMissingSectionFaults instr_708 = [] := by decide +kernel
theorem instr_708_omitted_sec : internalOmittedSectionFaults instr_708 = [] := by decide +kernel
theorem instr_708_missing_sub : internalMissingSubFaults instr_708 = [] := by decide +kernel
theorem instr_708_omitted_sub : internalOmittedSubFaults instr_708 = [] := by decide +kernel
theorem instr_708_external : externalFaults statuteIndex statuteIndexTree instr_708 = [] := by decide +kernel
theorem instr_708_defrefs : defRefFaults instr_708 = [] := by decide +kernel
theorem instr_708_dup_secs : duplicateSectionKeys instr_708 = [] := by decide +kernel
theorem instr_708_dup_subs : duplicateSubPaths instr_708 = [] := by decide +kernel
theorem instr_708_body_gaps : bodySectionGaps instr_708 = [] := by decide +kernel

-- ACT-XL-2016: Prevention of Electronic Crimes Act, 2016
def instr_709_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:act", .inForce⟩, ⟨"1/i/a", .inForce⟩, ⟨"1/i/b", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"def:access to data", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"def:access to information system", .inForce⟩, ⟨"1/iiia", .inForce⟩, ⟨"def:aspersion", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"def:authorization", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"def:authorized officer", .inForce⟩, ⟨"1/via", .inForce⟩, ⟨"def:complainant", .inForce⟩, ⟨"1/vib", .inForce⟩, ⟨"def:inquiry", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"1/viia", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"def:content data", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"1/x", .inForce⟩, ⟨"def:critical infrastructure", .inForce⟩, ⟨"1/x/a", .inForce⟩, ⟨"1/x/b", .inForce⟩, ⟨"1/xi", .inForce⟩, ⟨"def:critical infrastructure information system or data", .inForce⟩, ⟨"1/xii", .inForce⟩, ⟨"def:damage to an information system", .inForce⟩, ⟨"1/xiii", .inForce⟩, ⟨"def:data", .inForce⟩, ⟨"1/xiv", .inForce⟩, ⟨"def:data damage", .inForce⟩, ⟨"1/xv", .inForce⟩, ⟨"def:device", .inForce⟩, ⟨"1/xv/a", .inForce⟩, ⟨"1/xv/b", .inForce⟩, ⟨"1/xv/c", .inForce⟩, ⟨"1/xv/d", .inForce⟩, ⟨"1/xvi", .inForce⟩, ⟨"def:dishonest intention", .inForce⟩, ⟨"1/xvii", .inForce⟩, ⟨"def:electronic", .inForce⟩, ⟨"1/xviii", .inForce⟩, ⟨"def:identity information", .inForce⟩, ⟨"1/xix", .inForce⟩, ⟨"def:information", .inForce⟩, ⟨"1/xx", .inForce⟩, ⟨"def:information system", .inForce⟩, ⟨"1/xxi", .inForce⟩, ⟨"def:integrity", .inForce⟩, ⟨"1/xxii", .inForce⟩, ⟨"def:interference with information system or data", .inForce⟩, ⟨"1/xxiii", .inForce⟩, ⟨"def:investigation agency", .inForce⟩, ⟨"1/xxiv", .inForce⟩, ⟨"def:minor", .inForce⟩, ⟨"1/xxv", .inForce⟩, ⟨"def:offence", .inForce⟩, ⟨"1/xxva", .inForce⟩, ⟨"def:Unlawful or offensive content", .inForce⟩, ⟨"1/xxvb", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"1/xxvb", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/xxvi", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"1/xxvii", .inForce⟩, ⟨"1/xxviia", .inForce⟩, ⟨"def:sexually explicit conduct", .inForce⟩, ⟨"1/xxviia/a", .inForce⟩, ⟨"1/xxviia/b", .inForce⟩, ⟨"1/xxviia/c", .inForce⟩, ⟨"1/xxviia/d", .inForce⟩, ⟨"1/xxviii", .inForce⟩, ⟨"def:service provider", .inForce⟩, ⟨"1/xxviii/a", .inForce⟩, ⟨"1/xxviii/b", .inForce⟩, ⟨"1/xxviii/c", .inForce⟩, ⟨"1/xxviiia", .inForce⟩, ⟨"1/xxviiib", .inForce⟩, ⟨"def:social media platform", .inForce⟩, ⟨"1/xxviiib/a", .inForce⟩, ⟨"1/xxviiib/b", .inForce⟩, ⟨"1/xxix", .inForce⟩, ⟨"def:subscriber information", .inForce⟩, ⟨"1/xxx", .inForce⟩, ⟨"def:traffic data", .inForce⟩, ⟨"1/xxxa", .inForce⟩, ⟨"def:Tribunal", .inForce⟩, ⟨"1/xxxa", .inForce⟩, ⟨"1/xxxi", .inForce⟩, ⟨"def:unauthorized access", .inForce⟩, ⟨"1/xxxii", .inForce⟩, ⟨"def:unauthorized interception", .inForce⟩, ⟨"1/xxxiii", .inForce⟩, ⟨"def:unsolicited information", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2B", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"1/v", .inForce⟩]⟩,
   ⟨"body", "2C", .inForce, []⟩,
   ⟨"body", "2D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "2E", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2F", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "2G", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "2H", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2I", .inForce, []⟩,
   ⟨"body", "2J", .inForce, []⟩,
   ⟨"body", "2K", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2L", .inForce, []⟩,
   ⟨"body", "2M", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2N", .inForce, []⟩,
   ⟨"body", "2O", .inForce, []⟩,
   ⟨"body", "2P", .inForce, []⟩,
   ⟨"body", "2Q", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2R", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2S", .inForce, []⟩,
   ⟨"body", "2T", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/expl", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "2U", .inForce, []⟩,
   ⟨"body", "2V", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/expl", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "2W", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2X", .inForce, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩]⟩]
def instr_709_sections_1 : List Section :=
  [⟨"body", "10", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22A", .inForce, []⟩,
   ⟨"body", "22B", .inForce, []⟩,
   ⟨"body", "22C", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26A", .inForce, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "30A", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30B", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/l/i", .inForce⟩, ⟨"1/l/ii", .inForce⟩, ⟨"1/l/iii", .inForce⟩, ⟨"1/l/iv", .inForce⟩, ⟨"1/l/v", .inForce⟩, ⟨"1/l/vi", .inForce⟩, ⟨"1/l/vii", .inForce⟩, ⟨"1/l/viii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30C", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30D", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"5/g", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"5/g", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43A", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩]⟩,
   ⟨"body", "45A", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "50A", .inForce, []⟩]
def instr_709_sections_2 : List Section :=
  [⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/q", .inForce⟩]⟩,
   ⟨"body", "51A", .inForce, []⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_709_sections : List Section :=
  instr_709_sections_0 ++ (instr_709_sections_1 ++ (instr_709_sections_2))
def instr_709_defs : List String :=
  ["act", "access to data", "access to information system", "aspersion", "Authority", "authorization", "authorized officer", "complainant", "inquiry", "Code", "content data", "Court", "critical infrastructure", "critical infrastructure information system or data", "damage to an information system", "data", "data damage", "device", "dishonest intention", "electronic", "identity information", "information", "information system", "integrity", "interference with information system or data", "investigation agency", "minor", "offence", "Unlawful or offensive content", "person", "prescribed", "rules", "sexually explicit conduct", "service provider", "social media platform", "subscriber information", "traffic data", "Tribunal", "unauthorized access", "unauthorized interception", "unsolicited information"]
def instr_709_internalRefs : List InternalRef :=
  [⟨"body:2", "2A", "", 2, 3, "body"⟩, ⟨"body:2", "2R", "", 19, 12, "body"⟩, ⟨"body:10", "6", "", 29, 0, "body"⟩, ⟨"body:10", "7", "", 30, 0, "body"⟩, ⟨"body:10", "8", "", 31, 0, "body"⟩, ⟨"body:10", "9", "", 32, 2, "body"⟩, ⟨"body:13", "13", "1", 36, 0, "body"⟩, ⟨"body:16", "16", "1", 39, 0, "body"⟩, ⟨"body:21", "21", "1", 44, 0, "body"⟩, ⟨"body:21", "21", "1", 44, 0, "body"⟩, ⟨"body:21", "21", "1", 44, 0, "body"⟩, ⟨"body:22", "22", "1", 45, 0, "body"⟩, ⟨"body:22B", "8", "", 31, 0, "body"⟩, ⟨"body:24", "24", "1", 50, 0, "body"⟩, ⟨"body:24", "24", "1", 50, 0, "body"⟩, ⟨"body:24", "24", "1", 50, 0, "body"⟩, ⟨"body:24A", "24A", "1", 51, 0, "body"⟩, ⟨"body:24A", "24A", "2", 51, 1, "body"⟩, ⟨"body:24A", "24A", "3", 51, 2, "body"⟩, ⟨"body:24A", "24A", "1", 51, 0, "body"⟩, ⟨"body:25", "25", "1", 52, 0, "body"⟩, ⟨"body:25", "25", "1", 52, 0, "body"⟩, ⟨"body:25", "25", "2", 52, 1, "body"⟩, ⟨"body:30A", "30A", "2", 59, 2, "body"⟩, ⟨"body:30B", "30B", "1", 60, 0, "body"⟩, ⟨"body:30C", "30C", "1", 61, 0, "body"⟩, ⟨"body:30C", "30C", "1", 61, 0, "body"⟩, ⟨"body:31", "31", "1", 63, 0, "body"⟩, ⟨"body:32", "32", "1", 64, 0, "body"⟩, ⟨"body:33", "10", "", 33, 3, "body"⟩, ⟨"body:34", "34", "1", 66, 0, "body"⟩, ⟨"body:36", "36", "2", 68, 6, "body"⟩, ⟨"body:36", "36", "2", 68, 6, "body"⟩, ⟨"body:36", "36", "3", 68, 7, "body"⟩, ⟨"body:37", "37", "1", 69, 0, "body"⟩, ⟨"body:37", "37", "2", 69, 1, "body"⟩, ⟨"body:37", "37", "1", 69, 0, "body"⟩, ⟨"body:39", "39", "1", 71, 0, "body"⟩, ⟨"body:39", "39", "1", 71, 0, "body"⟩, ⟨"body:39", "39", "2", 71, 2, "body"⟩, ⟨"body:43", "17", "", 40, 0, "body"⟩, ⟨"body:43", "10", "", 33, 3, "body"⟩, ⟨"body:43", "21", "", 44, 8, "body"⟩, ⟨"body:43A", "10", "", 33, 3, "body"⟩, ⟨"body:43A", "21", "", 44, 8, "body"⟩, ⟨"body:43A", "21A", "", 92, 0, "body"⟩, ⟨"body:43A", "21B", "", 92, 0, "body"⟩, ⟨"body:43A", "21C", "", 92, 0, "body"⟩, ⟨"body:43A", "21D", "", 92, 0, "body"⟩, ⟨"body:43A", "21E", "", 92, 0, "body"⟩, ⟨"body:43A", "21F", "", 92, 0, "body"⟩, ⟨"body:43A", "2", "1/viia", 1, 24, "body"⟩, ⟨"body:48", "48", "1", 82, 0, "body"⟩, ⟨"body:49", "49", "1", 83, 0, "body"⟩, ⟨"body:55", "55", "2", 91, 1, "body"⟩]
def instr_709_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:2", "ACT-XVII-1996", 454), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-XVII-1996", 454), ("body:2", "Establishment of Telecommunication Appellate Tribunal Act, 2024", 962), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-V-1898", 164), ("body:2", "PO-X-1984", 961), ("body:2A", "Prevention of Electronic Crimes (Amendment) Act, 2025", 962), ("body:2I", "the Constitution", 962), ("body:2J", "ACT-XLV-1860", 399), ("body:2M", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2M", "Chartered Accountants Act, 1961", 962), ("body:20", "ORD-XIII-2002", 798), ("body:28", "ACT-XLV-1860", 399), ("body:29", "PO-22-2002", 956), ("body:29", "ACT-LXXI-1973", 151), ("body:29", "Prevention of Electronic Crimes (Amendment) Act, 2025", 962), ("body:32", "ORD-LI-2002", 712), ("body:32", "ORD-LI-2002", 712), ("body:32", "ACT-XVII-1996", 454), ("body:39", "ACT-I-2013", 15), ("body:42", "the Constitution", 962), ("body:44", "Juvenile Justice System Ordinance, 2000", 962), ("body:44", "PO-X-1984", 961), ("body:48", "ACT-XVII-1996", 454), ("body:50", "ACT-XLV-1860", 399), ("body:50", "ACT-V-1898", 164), ("body:50", "PO-X-1984", 961), ("body:50", "ACT-X-2014", 274), ("body:50", "ACT-I-2013", 15), ("body:50A", "Prevention of Electronic Crimes (Amendment) Act, 2025", 962), ("body:54", "ORD-LI-2002", 712), ("body:54", "ORD-LI-2002", 712), ("body:54", "ORD-LI-2002", 712), ("body:55", "Prevention of Electronic Crimes (Amendment) Act, 2025", 962), ("body:55", "(Amendment) Act, 2025", 962)]
def instr_709_defRefs : List (String × String × Nat) :=
  []
def instr_709 : Instr :=
  { code := "ACT-XL-2016",
    title := "Prevention of Electronic Crimes Act, 2016",
    year := 2016,
    sections := instr_709_sections,
    defs := instr_709_defs,
    internalRefs := instr_709_internalRefs,
    externalRefs := instr_709_externalRefs,
    defRefs := instr_709_defRefs }
theorem instr_709_missing_sec : internalMissingSectionFaults instr_709 = [("body:43A", "21A"), ("body:43A", "21B"), ("body:43A", "21C"), ("body:43A", "21D"), ("body:43A", "21E"), ("body:43A", "21F")] := by decide +kernel
theorem instr_709_omitted_sec : internalOmittedSectionFaults instr_709 = [] := by decide +kernel
theorem instr_709_missing_sub : internalMissingSubFaults instr_709 = [] := by decide +kernel
theorem instr_709_omitted_sub : internalOmittedSubFaults instr_709 = [] := by decide +kernel
theorem instr_709_external : externalFaults statuteIndex statuteIndexTree instr_709 = [("body:2", "Establishment of Telecommunication Appellate Tribunal Act, 2024"), ("body:2A", "Prevention of Electronic Crimes (Amendment) Act, 2025"), ("body:2I", "the Constitution"), ("body:2M", "the Constitution of the Islamic Republic of Pakistan"), ("body:2M", "Chartered Accountants Act, 1961"), ("body:29", "Prevention of Electronic Crimes (Amendment) Act, 2025"), ("body:42", "the Constitution"), ("body:44", "Juvenile Justice System Ordinance, 2000"), ("body:50A", "Prevention of Electronic Crimes (Amendment) Act, 2025"), ("body:55", "Prevention of Electronic Crimes (Amendment) Act, 2025"), ("body:55", "(Amendment) Act, 2025")] := by decide +kernel
theorem instr_709_defrefs : defRefFaults instr_709 = [] := by decide +kernel
theorem instr_709_dup_secs : duplicateSectionKeys instr_709 = [] := by decide +kernel
def instr_709_dup_subs_expected_0 : List (String × String) := [("body:2", "1/xxvb"), ("body:2", "1/xxxa")]
theorem instr_709_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_709_sections_0, [], [], [], []⟩ = instr_709_dup_subs_expected_0 := by decide +kernel
def instr_709_dup_subs_expected_1 : List (String × String) := []
theorem instr_709_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_709_sections_1, [], [], [], []⟩ = instr_709_dup_subs_expected_1 := by decide +kernel
def instr_709_dup_subs_expected_2 : List (String × String) := [("body:51", "2/q")]
theorem instr_709_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_709_sections_2, [], [], [], []⟩ = instr_709_dup_subs_expected_2 := by decide +kernel
theorem instr_709_dup_subs : duplicateSubPaths instr_709 = instr_709_dup_subs_expected_0 ++ (instr_709_dup_subs_expected_1 ++ (instr_709_dup_subs_expected_2)) := ((splitDupSub instr_709_sections_0 (instr_709_sections_1 ++ (instr_709_sections_2))).trans (appEq instr_709_dup_subs_0 ((splitDupSub instr_709_sections_1 (instr_709_sections_2)).trans (appEq instr_709_dup_subs_1 instr_709_dup_subs_2))))
theorem instr_709_body_gaps : bodySectionGaps instr_709 = [] := by decide +kernel

-- ACT-XXVIII-1977: Prevention of Gambling Act, 1977
def instr_710_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:common gaming-house", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:gaming", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:instruments of gaming", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩]⟩]
def instr_710_defs : List String :=
  ["common gaming-house", "gaming", "instruments of gaming", "prescribed"]
def instr_710_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:8", "6", "", 5, 0, "body"⟩, ⟨"body:9", "8", "", 7, 5, "body"⟩]
def instr_710_externalRefs : List (String × String × Nat) :=
  []
def instr_710_defRefs : List (String × String × Nat) :=
  []
def instr_710 : Instr :=
  { code := "ACT-XXVIII-1977",
    title := "Prevention of Gambling Act, 1977",
    year := 1977,
    sections := instr_710_sections,
    defs := instr_710_defs,
    internalRefs := instr_710_internalRefs,
    externalRefs := instr_710_externalRefs,
    defRefs := instr_710_defRefs }
theorem instr_710_missing_sec : internalMissingSectionFaults instr_710 = [] := by decide +kernel
theorem instr_710_omitted_sec : internalOmittedSectionFaults instr_710 = [] := by decide +kernel
theorem instr_710_missing_sub : internalMissingSubFaults instr_710 = [] := by decide +kernel
theorem instr_710_omitted_sub : internalOmittedSubFaults instr_710 = [] := by decide +kernel
theorem instr_710_external : externalFaults statuteIndex statuteIndexTree instr_710 = [] := by decide +kernel
theorem instr_710_defrefs : defRefFaults instr_710 = [] := by decide +kernel
theorem instr_710_dup_secs : duplicateSectionKeys instr_710 = [] := by decide +kernel
theorem instr_710_dup_subs : duplicateSubPaths instr_710 = [] := by decide +kernel
theorem instr_710_body_gaps : bodySectionGaps instr_710 = [] := by decide +kernel

-- ACT-X-1911: Prevention of Seditious Meetings Act, 1911
def instr_711_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"def:public meeting", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .repealed, []⟩]
def instr_711_defs : List String :=
  ["public meeting"]
def instr_711_internalRefs : List InternalRef :=
  [⟨"body:2", "2", "1", 1, 0, "body"⟩, ⟨"body:6", "4", "", 3, 4, "body"⟩, ⟨"body:6", "5", "", 4, 0, "body"⟩, ⟨"body:7", "4", "", 3, 4, "body"⟩]
def instr_711_externalRefs : List (String × String × Nat) :=
  [("body:6", "ACT-XLV-1860", 399), ("body:6", "ACT-V-1898", 164)]
def instr_711_defRefs : List (String × String × Nat) :=
  []
def instr_711 : Instr :=
  { code := "ACT-X-1911",
    title := "Prevention of Seditious Meetings Act, 1911",
    year := 1911,
    sections := instr_711_sections,
    defs := instr_711_defs,
    internalRefs := instr_711_internalRefs,
    externalRefs := instr_711_externalRefs,
    defRefs := instr_711_defRefs }
theorem instr_711_missing_sec : internalMissingSectionFaults instr_711 = [] := by decide +kernel
theorem instr_711_omitted_sec : internalOmittedSectionFaults instr_711 = [] := by decide +kernel
theorem instr_711_missing_sub : internalMissingSubFaults instr_711 = [] := by decide +kernel
theorem instr_711_omitted_sub : internalOmittedSubFaults instr_711 = [] := by decide +kernel
theorem instr_711_external : externalFaults statuteIndex statuteIndexTree instr_711 = [] := by decide +kernel
theorem instr_711_defrefs : defRefFaults instr_711 = [] := by decide +kernel
theorem instr_711_dup_secs : duplicateSectionKeys instr_711 = [] := by decide +kernel
theorem instr_711_dup_subs : duplicateSubPaths instr_711 = [] := by decide +kernel
theorem instr_711_body_gaps : bodySectionGaps instr_711 = [] := by decide +kernel

-- ACT-XXII-1977: Prevention of Smuggling Act, 1977
def instr_712_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/a/v", .inForce⟩, ⟨"1/a/vi", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:property", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:property acquired by smuggling", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"def:value", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/e/i", .inForce⟩, ⟨"1/e/ii", .inForce⟩, ⟨"1/e/iii", .inForce⟩, ⟨"1/e/iv", .inForce⟩, ⟨"1/e/v", .inForce⟩, ⟨"1/e/vi", .inForce⟩, ⟨"1/e/vii", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:Special Appellate Court", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:Special Judge", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "51", .omitted, []⟩,
   ⟨"body", "52", .omitted, []⟩]
def instr_712_defs : List String :=
  ["prescribed", "property", "property acquired by smuggling", "value", "Special Appellate Court", "Special Judge"]
def instr_712_internalRefs : List InternalRef :=
  [⟨"body:2", "46", "", 45, 6, "body"⟩, ⟨"body:2", "44", "", 43, 2, "body"⟩, ⟨"body:2", "2", "1/a/iii", 1, 4, "body"⟩, ⟨"body:2", "2", "1/e/ii", 1, 18, "body"⟩, ⟨"body:2", "2", "1/e/iii", 1, 19, "body"⟩, ⟨"body:2", "2", "1/e/iv", 1, 20, "body"⟩, ⟨"body:2", "2", "1/e/v", 1, 21, "body"⟩, ⟨"body:2", "2", "1/e/ii", 1, 18, "body"⟩, ⟨"body:2", "2", "1/e/iii", 1, 19, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "5", 2, 4, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "6", 2, 5, "body"⟩, ⟨"body:4", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "3", "5", 2, 4, "body"⟩, ⟨"body:5", "3", "", 2, 8, "body"⟩, ⟨"body:5", "3", "4", 2, 3, "body"⟩, ⟨"body:5", "5", "3", 4, 2, "body"⟩, ⟨"body:5", "5", "3", 4, 2, "body"⟩, ⟨"body:5", "5", "5", 4, 4, "body"⟩, ⟨"body:6", "5", "", 4, 10, "body"⟩, ⟨"body:9", "8", "", 7, 0, "body"⟩, ⟨"body:9", "8", "", 7, 0, "body"⟩, ⟨"body:10", "8", "", 7, 0, "body"⟩, ⟨"body:11", "10", "3", 9, 2, "body"⟩, ⟨"body:12", "10", "3", 9, 2, "body"⟩, ⟨"body:13", "10", "", 9, 7, "body"⟩, ⟨"body:14", "14", "1", 13, 0, "body"⟩, ⟨"body:16", "15", "", 14, 4, "body"⟩, ⟨"body:17", "15", "", 14, 4, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "1", 16, 0, "body"⟩, ⟨"body:17", "17", "3", 16, 8, "body"⟩, ⟨"body:18", "15", "", 14, 4, "body"⟩, ⟨"body:18", "17", "", 16, 10, "body"⟩, ⟨"body:19", "15", "", 14, 4, "body"⟩, ⟨"body:20", "20", "1", 19, 0, "body"⟩, ⟨"body:21", "15", "", 14, 4, "body"⟩, ⟨"body:21", "15", "", 14, 4, "body"⟩, ⟨"body:21", "21", "4", 20, 4, "body"⟩, ⟨"body:21", "21", "6", 20, 7, "body"⟩, ⟨"body:23", "20", "3", 19, 3, "body"⟩, ⟨"body:23", "22", "", 21, 0, "body"⟩, ⟨"body:23", "20", "", 19, 5, "body"⟩, ⟨"body:23", "21", "", 20, 9, "body"⟩, ⟨"body:23", "22", "", 21, 0, "body"⟩, ⟨"body:23", "17", "", 16, 10, "body"⟩, ⟨"body:26", "25", "", 24, 6, "body"⟩, ⟨"body:27", "25", "", 24, 6, "body"⟩, ⟨"body:28", "15", "", 14, 4, "body"⟩, ⟨"body:28", "17", "", 16, 10, "body"⟩, ⟨"body:29", "14", "4", 13, 5, "body"⟩, ⟨"body:29", "15", "", 14, 4, "body"⟩, ⟨"body:29", "20", "3", 19, 3, "body"⟩, ⟨"body:29", "21", "", 20, 9, "body"⟩, ⟨"body:29", "25", "2", 24, 1, "body"⟩, ⟨"body:30", "30", "1", 29, 0, "body"⟩, ⟨"body:31", "31", "1", 30, 0, "body"⟩, ⟨"body:31", "31", "1", 30, 0, "body"⟩, ⟨"body:32", "31", "", 30, 4, "body"⟩, ⟨"body:32", "31", "", 30, 4, "body"⟩, ⟨"body:32", "32", "1", 31, 0, "body"⟩, ⟨"body:32", "32", "1", 31, 0, "body"⟩, ⟨"body:32", "32", "3", 31, 2, "body"⟩, ⟨"body:33", "31", "", 30, 4, "body"⟩, ⟨"body:34", "32", "", 31, 4, "body"⟩, ⟨"body:34", "32", "", 31, 4, "body"⟩, ⟨"body:35", "31", "", 30, 4, "body"⟩, ⟨"body:35", "32", "", 31, 4, "body"⟩, ⟨"body:35", "35", "1", 34, 0, "body"⟩, ⟨"body:38", "38", "1", 37, 0, "body"⟩, ⟨"body:38", "38", "1", 37, 0, "body"⟩, ⟨"body:39", "34", "", 33, 2, "body"⟩, ⟨"body:39", "32", "", 31, 4, "body"⟩, ⟨"body:39", "39", "1", 38, 0, "body"⟩, ⟨"body:39", "39", "2", 38, 1, "body"⟩, ⟨"body:39", "39", "1", 38, 0, "body"⟩, ⟨"body:43", "31", "", 30, 4, "body"⟩, ⟨"body:43", "32", "", 31, 4, "body"⟩, ⟨"body:43", "34", "", 33, 2, "body"⟩, ⟨"body:45", "45", "1", 44, 0, "body"⟩, ⟨"body:46", "46", "1", 45, 0, "body"⟩, ⟨"body:46", "46", "1", 45, 0, "body"⟩, ⟨"body:47", "47", "1", 46, 0, "body"⟩, ⟨"body:47", "47", "2", 46, 1, "body"⟩]
def instr_712_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-IV-1969", 87), ("body:2", "ACT-V-1898", 164), ("body:2", "ACT-IV-1969", 87), ("body:4", "ACT-V-1898", 164), ("body:4", "ACT-V-1898", 164), ("body:4", "ACT-V-1898", 164), ("body:4", "ACT-V-1898", 164), ("body:5", "the Constitution", 962), ("body:6", "ACT-X-1897", 260), ("body:11", "ACT-V-1898", 164), ("body:11", "ACT-V-1898", 164), ("body:11", "ACT-V-1898", 164), ("body:14", "ACT-V-1898", 164), ("body:25", "ACT-V-1898", 164), ("body:29", "ACT-IX-1908", 106), ("body:32", "Companies Act, 1913", 962), ("body:37", "ACT-V-1908", 165), ("body:38", "Income-Tax Ordinance, 1979", 962), ("body:43", "ACT-IX-1908", 106), ("body:46", "ACT-IV-1969", 87), ("body:47", "ORD-VII-1970", 764)]
def instr_712_defRefs : List (String × String × Nat) :=
  []
def instr_712 : Instr :=
  { code := "ACT-XXII-1977",
    title := "Prevention of Smuggling Act, 1977",
    year := 1977,
    sections := instr_712_sections,
    defs := instr_712_defs,
    internalRefs := instr_712_internalRefs,
    externalRefs := instr_712_externalRefs,
    defRefs := instr_712_defRefs }
theorem instr_712_missing_sec : internalMissingSectionFaults instr_712 = [] := by decide +kernel
theorem instr_712_omitted_sec : internalOmittedSectionFaults instr_712 = [] := by decide +kernel
theorem instr_712_missing_sub : internalMissingSubFaults instr_712 = [] := by decide +kernel
theorem instr_712_omitted_sub : internalOmittedSubFaults instr_712 = [] := by decide +kernel
theorem instr_712_external : externalFaults statuteIndex statuteIndexTree instr_712 = [("body:5", "the Constitution"), ("body:32", "Companies Act, 1913"), ("body:38", "Income-Tax Ordinance, 1979")] := by decide +kernel
theorem instr_712_defrefs : defRefFaults instr_712 = [] := by decide +kernel
theorem instr_712_dup_secs : duplicateSectionKeys instr_712 = [] := by decide +kernel
theorem instr_712_dup_subs : duplicateSubPaths instr_712 = [] := by decide +kernel
theorem instr_712_body_gaps : bodySectionGaps instr_712 = [] := by decide +kernel

-- ACT-XXVIII-2018: Prevention Of Smuggling Of Migrants Act, 2018
def instr_713_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:benefit", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:illegal entry", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:migrant", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:organized criminal group", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Penal Code", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:smuggling of migrants", .inForce⟩, ⟨"i/i", .inForce⟩, ⟨"i/ii", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:smuggled migrant", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩]
def instr_713_defs : List String :=
  ["benefit", "Code", "Government", "illegal entry", "migrant", "organized criminal group", "Penal Code", "smuggling of migrants", "smuggled migrant"]
def instr_713_internalRefs : List InternalRef :=
  [⟨"body:1", "3", "", 2, 0, "body"⟩, ⟨"body:1", "4", "", 3, 4, "body"⟩, ⟨"body:1", "5", "", 4, 0, "body"⟩, ⟨"body:1", "6", "", 5, 3, "body"⟩, ⟨"body:1", "7", "", 6, 2, "body"⟩, ⟨"body:2", "3", "", 2, 0, "body"⟩, ⟨"body:2", "4", "", 3, 4, "body"⟩, ⟨"body:2", "5", "", 4, 0, "body"⟩, ⟨"body:2", "6", "", 5, 3, "body"⟩, ⟨"body:2", "7", "", 6, 2, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:6", "3", "", 2, 0, "body"⟩, ⟨"body:6", "4", "", 3, 4, "body"⟩, ⟨"body:6", "5", "", 4, 0, "body"⟩, ⟨"body:7", "3", "", 2, 0, "body"⟩, ⟨"body:7", "4", "", 3, 4, "body"⟩, ⟨"body:7", "5", "", 4, 0, "body"⟩, ⟨"body:7", "6", "", 5, 3, "body"⟩, ⟨"body:8", "3", "", 2, 0, "body"⟩, ⟨"body:8", "4", "", 3, 4, "body"⟩, ⟨"body:8", "5", "", 4, 0, "body"⟩, ⟨"body:8", "6", "", 5, 3, "body"⟩, ⟨"body:8", "7", "", 6, 2, "body"⟩, ⟨"body:12", "11", "", 10, 0, "body"⟩]
def instr_713_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-XXXI-1946", 598), ("body:2", "ACT-II-1951", 33), ("body:7", "ACT-XLV-1860", 399), ("body:7", "ACT-XLV-1860", 399), ("body:17", "Prevention of Smuggling of Migrants Ordinance, 2018", 962)]
def instr_713_defRefs : List (String × String × Nat) :=
  []
def instr_713 : Instr :=
  { code := "ACT-XXVIII-2018",
    title := "Prevention Of Smuggling Of Migrants Act, 2018",
    year := 2018,
    sections := instr_713_sections,
    defs := instr_713_defs,
    internalRefs := instr_713_internalRefs,
    externalRefs := instr_713_externalRefs,
    defRefs := instr_713_defRefs }
theorem instr_713_missing_sec : internalMissingSectionFaults instr_713 = [] := by decide +kernel
theorem instr_713_omitted_sec : internalOmittedSectionFaults instr_713 = [] := by decide +kernel
theorem instr_713_missing_sub : internalMissingSubFaults instr_713 = [] := by decide +kernel
theorem instr_713_omitted_sub : internalOmittedSubFaults instr_713 = [] := by decide +kernel
theorem instr_713_external : externalFaults statuteIndex statuteIndexTree instr_713 = [("body:17", "Prevention of Smuggling of Migrants Ordinance, 2018")] := by decide +kernel
theorem instr_713_defrefs : defRefFaults instr_713 = [] := by decide +kernel
theorem instr_713_dup_secs : duplicateSectionKeys instr_713 = [] := by decide +kernel
theorem instr_713_dup_subs : duplicateSubPaths instr_713 = [] := by decide +kernel
theorem instr_713_body_gaps : bodySectionGaps instr_713 = [] := by decide +kernel

-- ACT-XXXIV-2018: Prevention of Trafficking In Persons Act, 2018
def instr_714_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:child", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Penal Code", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Provincial Government", .inForce⟩, ⟨"fa", .inForce⟩, ⟨"def:sexual exploitation", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:victim", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/a/i", .inForce⟩, ⟨"3/a/ii", .inForce⟩, ⟨"3/a/iii", .inForce⟩, ⟨"3/a/iv", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/c/i", .inForce⟩, ⟨"3/c/ii", .inForce⟩, ⟨"3/c/iii", .inForce⟩, ⟨"3/c/iv", .inForce⟩, ⟨"3/c/v", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_714_defs : List String :=
  ["child", "Code", "Government", "Penal Code", "prescribed", "Provincial Government", "sexual exploitation", "victim"]
def instr_714_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:4", "3", "", 2, 16, "body"⟩, ⟨"body:5", "3", "", 2, 16, "body"⟩, ⟨"body:5", "4", "", 3, 5, "body"⟩, ⟨"body:8", "8", "2", 7, 1, "body"⟩, ⟨"body:10", "3", "", 2, 16, "body"⟩, ⟨"body:10", "4", "", 3, 5, "body"⟩, ⟨"body:10", "5", "", 4, 3, "body"⟩]
def instr_714_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-XLV-1860", 399), ("body:5", "ACT-XLV-1860", 399), ("body:5", "ACT-XLV-1860", 399), ("body:16", "Prevention and Control of Human Trafficking Ordinance, 2002", 962), ("body:16", "Prevention and Control of Human Trafficking Ordinance, 2002", 962), ("body:16", "ACT-XLV-1860", 399)]
def instr_714_defRefs : List (String × String × Nat) :=
  []
def instr_714 : Instr :=
  { code := "ACT-XXXIV-2018",
    title := "Prevention of Trafficking In Persons Act, 2018",
    year := 2018,
    sections := instr_714_sections,
    defs := instr_714_defs,
    internalRefs := instr_714_internalRefs,
    externalRefs := instr_714_externalRefs,
    defRefs := instr_714_defRefs }
theorem instr_714_missing_sec : internalMissingSectionFaults instr_714 = [] := by decide +kernel
theorem instr_714_omitted_sec : internalOmittedSectionFaults instr_714 = [] := by decide +kernel
theorem instr_714_missing_sub : internalMissingSubFaults instr_714 = [] := by decide +kernel
theorem instr_714_omitted_sub : internalOmittedSubFaults instr_714 = [] := by decide +kernel
theorem instr_714_external : externalFaults statuteIndex statuteIndexTree instr_714 = [("body:16", "Prevention and Control of Human Trafficking Ordinance, 2002"), ("body:16", "Prevention and Control of Human Trafficking Ordinance, 2002")] := by decide +kernel
theorem instr_714_defrefs : defRefFaults instr_714 = [] := by decide +kernel
theorem instr_714_dup_secs : duplicateSectionKeys instr_714 = [] := by decide +kernel
theorem instr_714_dup_subs : duplicateSubPaths instr_714 = [] := by decide +kernel
theorem instr_714_body_gaps : bodySectionGaps instr_714 = [] := by decide +kernel

-- ACT-XXIX-1977: Price Control and Prevention of Profiteering and Hoarding Act, 1977
def instr_715_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Controller-General", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:dealer", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:essential commodity", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:importer", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:notified order", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:producer", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2A/a", .inForce⟩, ⟨"2A/b", .inForce⟩, ⟨"2B", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .omitted, []⟩,
   ⟨"sch1", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩]⟩,
   ⟨"sch1", "partI/1", .inForce, []⟩,
   ⟨"sch1", "partI/2", .inForce, []⟩,
   ⟨"sch1", "partI/3", .inForce, []⟩,
   ⟨"sch1", "partI/4", .inForce, []⟩,
   ⟨"sch1", "partI/5", .inForce, []⟩,
   ⟨"sch1", "partI/6", .inForce, []⟩,
   ⟨"sch1", "partI/7", .inForce, []⟩,
   ⟨"sch1", "partI/8", .inForce, []⟩,
   ⟨"sch1", "partI/9", .inForce, []⟩,
   ⟨"sch1", "partI/10", .inForce, []⟩,
   ⟨"sch1", "partI/11", .inForce, []⟩,
   ⟨"sch1", "partI/12", .inForce, []⟩,
   ⟨"sch1", "partI/13", .inForce, []⟩,
   ⟨"sch1", "partI/14", .inForce, []⟩,
   ⟨"sch1", "partI/15", .inForce, []⟩,
   ⟨"sch1", "partII", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partII/1", .inForce, []⟩,
   ⟨"sch1", "partII/2", .inForce, []⟩,
   ⟨"sch1", "partIII", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩, ⟨"21", .inForce⟩, ⟨"22", .inForce⟩, ⟨"23", .inForce⟩, ⟨"24", .inForce⟩, ⟨"25", .inForce⟩, ⟨"26", .inForce⟩, ⟨"27", .inForce⟩, ⟨"28", .inForce⟩, ⟨"29", .inForce⟩, ⟨"30", .inForce⟩, ⟨"31", .inForce⟩, ⟨"32", .inForce⟩, ⟨"33", .inForce⟩]⟩,
   ⟨"sch1", "partIII/1", .inForce, []⟩,
   ⟨"sch1", "partIII/2", .inForce, []⟩,
   ⟨"sch1", "partIII/3", .inForce, []⟩,
   ⟨"sch1", "partIII/4", .inForce, []⟩,
   ⟨"sch1", "partIII/5", .inForce, []⟩,
   ⟨"sch1", "partIII/6", .inForce, []⟩,
   ⟨"sch1", "partIII/7", .inForce, []⟩,
   ⟨"sch1", "partIII/8", .inForce, []⟩,
   ⟨"sch1", "partIII/9", .inForce, []⟩,
   ⟨"sch1", "partIII/10", .inForce, []⟩,
   ⟨"sch1", "partIII/11", .inForce, []⟩,
   ⟨"sch1", "partIII/12", .inForce, []⟩,
   ⟨"sch1", "partIII/13", .inForce, []⟩,
   ⟨"sch1", "partIII/14", .inForce, []⟩,
   ⟨"sch1", "partIII/15", .inForce, []⟩,
   ⟨"sch1", "partIII/16", .inForce, []⟩,
   ⟨"sch1", "partIII/17", .inForce, []⟩,
   ⟨"sch1", "partIII/18", .inForce, []⟩,
   ⟨"sch1", "partIII/19", .inForce, []⟩,
   ⟨"sch1", "partIII/20", .inForce, []⟩,
   ⟨"sch1", "partIII/21", .inForce, []⟩,
   ⟨"sch1", "partIII/22", .inForce, []⟩,
   ⟨"sch1", "partIII/23", .inForce, []⟩,
   ⟨"sch1", "partIII/24", .inForce, []⟩,
   ⟨"sch1", "partIII/25", .inForce, []⟩,
   ⟨"sch1", "partIII/26", .inForce, []⟩,
   ⟨"sch1", "partIII/27", .inForce, []⟩,
   ⟨"sch1", "partIII/28", .inForce, []⟩,
   ⟨"sch1", "partIII/29", .inForce, []⟩,
   ⟨"sch1", "partIII/30", .inForce, []⟩,
   ⟨"sch1", "partIII/31", .inForce, []⟩,
   ⟨"sch1", "partIII/32", .inForce, []⟩,
   ⟨"sch1", "partIII/33", .inForce, []⟩]
def instr_715_defs : List String :=
  ["Controller-General", "dealer", "essential commodity", "importer", "notified order", "producer"]
def instr_715_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:5", "3", "", 2, 12, "body"⟩, ⟨"body:6", "3", "", 2, 12, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "2A", 5, 2, "body"⟩, ⟨"body:7", "3", "", 2, 12, "body"⟩, ⟨"body:7", "6", "", 5, 7, "body"⟩, ⟨"body:7", "3", "", 2, 12, "body"⟩, ⟨"body:8", "3", "", 2, 12, "body"⟩, ⟨"body:9", "3", "", 2, 12, "body"⟩, ⟨"body:10", "3", "", 2, 12, "body"⟩, ⟨"body:14", "3", "", 2, 12, "body"⟩, ⟨"body:15", "3", "", 2, 12, "body"⟩, ⟨"body:15", "3", "", 2, 12, "body"⟩]
def instr_715_externalRefs : List (String × String × Nat) :=
  [("body:11", "ACT-V-1898", 164), ("body:13", "Evidence Act, 1872", 962)]
def instr_715_defRefs : List (String × String × Nat) :=
  []
def instr_715 : Instr :=
  { code := "ACT-XXIX-1977",
    title := "Price Control and Prevention of Profiteering and Hoarding Act, 1977",
    year := 1977,
    sections := instr_715_sections,
    defs := instr_715_defs,
    internalRefs := instr_715_internalRefs,
    externalRefs := instr_715_externalRefs,
    defRefs := instr_715_defRefs }
theorem instr_715_missing_sec : internalMissingSectionFaults instr_715 = [] := by decide +kernel
theorem instr_715_omitted_sec : internalOmittedSectionFaults instr_715 = [] := by decide +kernel
theorem instr_715_missing_sub : internalMissingSubFaults instr_715 = [] := by decide +kernel
theorem instr_715_omitted_sub : internalOmittedSubFaults instr_715 = [] := by decide +kernel
theorem instr_715_external : externalFaults statuteIndex statuteIndexTree instr_715 = [("body:13", "Evidence Act, 1872")] := by decide +kernel
theorem instr_715_defrefs : defRefFaults instr_715 = [] := by decide +kernel
theorem instr_715_dup_secs : duplicateSectionKeys instr_715 = [] := by decide +kernel
theorem instr_715_dup_subs : duplicateSubPaths instr_715 = [] := by decide +kernel
theorem instr_715_body_gaps : bodySectionGaps instr_715 = [] := by decide +kernel

-- ACT-LIX-1975: Prime Minister's Salary, Allowances and Privileges Act,1975
def instr_716_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:family", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:furnishings", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:furniture", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"e", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"e/iii", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:aircraft", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:official residence", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:year", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "16A", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩]
def instr_716_defs : List String :=
  ["family", "furnishings", "furniture", "Government", "aircraft", "official residence", "prescribed", "year"]
def instr_716_internalRefs : List InternalRef :=
  [⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩, ⟨"body:14", "14", "1/c", 13, 2, "body"⟩]
def instr_716_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:17", "the Constitution", 962)]
def instr_716_defRefs : List (String × String × Nat) :=
  []
def instr_716 : Instr :=
  { code := "ACT-LIX-1975",
    title := "Prime Minister's Salary, Allowances and Privileges Act,1975",
    year := 1975,
    sections := instr_716_sections,
    defs := instr_716_defs,
    internalRefs := instr_716_internalRefs,
    externalRefs := instr_716_externalRefs,
    defRefs := instr_716_defRefs }
theorem instr_716_missing_sec : internalMissingSectionFaults instr_716 = [] := by decide +kernel
theorem instr_716_omitted_sec : internalOmittedSectionFaults instr_716 = [] := by decide +kernel
theorem instr_716_missing_sub : internalMissingSubFaults instr_716 = [] := by decide +kernel
theorem instr_716_omitted_sub : internalOmittedSubFaults instr_716 = [] := by decide +kernel
theorem instr_716_external : externalFaults statuteIndex statuteIndexTree instr_716 = [("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:17", "the Constitution")] := by decide +kernel
theorem instr_716_defrefs : defRefFaults instr_716 = [] := by decide +kernel
theorem instr_716_dup_secs : duplicateSectionKeys instr_716 = [] := by decide +kernel
theorem instr_716_dup_subs : duplicateSubPaths instr_716 = [] := by decide +kernel
theorem instr_716_body_gaps : bodySectionGaps instr_716 = [] := by decide +kernel

-- ACT-III-1900: Prisoners Act, 1900
def instr_717_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:prison", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "31", .repealed, []⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "49", .omitted, []⟩,
   ⟨"body", "50", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .repealed, []⟩]
def instr_717_defs : List String :=
  ["Court", "prison"]
def instr_717_internalRefs : List InternalRef :=
  [⟨"body:16", "15", "", 5, 0, "body"⟩, ⟨"body:17", "17", "1", 7, 0, "body"⟩, ⟨"body:30", "30", "1", 11, 0, "body"⟩, ⟨"body:30", "30", "1", 11, 0, "body"⟩, ⟨"body:35", "39", "", 19, 2, "body"⟩, ⟨"body:36", "35", "", 15, 0, "body"⟩, ⟨"body:36", "36", "1", 16, 0, "body"⟩, ⟨"body:37", "39", "", 19, 2, "body"⟩, ⟨"body:39", "39", "1", 19, 0, "body"⟩, ⟨"body:42", "44", "", 24, 3, "body"⟩, ⟨"body:42", "46", "", 26, 0, "body"⟩, ⟨"body:43", "35", "", 15, 0, "body"⟩, ⟨"body:43", "37", "", 17, 1, "body"⟩, ⟨"body:43", "39", "", 19, 2, "body"⟩, ⟨"body:43", "37", "", 17, 1, "body"⟩, ⟨"body:44", "42", "", 22, 0, "body"⟩, ⟨"body:44", "43", "", 23, 8, "body"⟩, ⟨"body:44", "36", "", 16, 6, "body"⟩, ⟨"body:46", "44", "", 24, 3, "body"⟩, ⟨"body:46", "45", "", 25, 0, "body"⟩, ⟨"body:48", "47", "", 27, 0, "body"⟩, ⟨"body:51", "51", "1", 31, 0, "body"⟩]
def instr_717_externalRefs : List (String × String × Nat) :=
  [("body:18", "ACT-V-1898", 164), ("body:18", "Discriminatory Privileges Act, 1949", 962), ("body:30", "Lunancy Act, 1912", 962), ("body:44", "ACT-V-1908", 165), ("body:45", "ACT-V-1908", 165), ("body:50", "ACT-V-1908", 165)]
def instr_717_defRefs : List (String × String × Nat) :=
  []
def instr_717 : Instr :=
  { code := "ACT-III-1900",
    title := "Prisoners Act, 1900",
    year := 1900,
    sections := instr_717_sections,
    defs := instr_717_defs,
    internalRefs := instr_717_internalRefs,
    externalRefs := instr_717_externalRefs,
    defRefs := instr_717_defRefs }
theorem instr_717_missing_sec : internalMissingSectionFaults instr_717 = [] := by decide +kernel
theorem instr_717_omitted_sec : internalOmittedSectionFaults instr_717 = [] := by decide +kernel
theorem instr_717_missing_sub : internalMissingSubFaults instr_717 = [] := by decide +kernel
theorem instr_717_omitted_sub : internalOmittedSubFaults instr_717 = [] := by decide +kernel
theorem instr_717_external : externalFaults statuteIndex statuteIndexTree instr_717 = [("body:18", "Discriminatory Privileges Act, 1949"), ("body:30", "Lunancy Act, 1912")] := by decide +kernel
theorem instr_717_defrefs : defRefFaults instr_717 = [] := by decide +kernel
theorem instr_717_dup_secs : duplicateSectionKeys instr_717 = [] := by decide +kernel
theorem instr_717_dup_subs : duplicateSubPaths instr_717 = [] := by decide +kernel
theorem instr_717_body_gaps : bodySectionGaps instr_717 = [5, 6, 7, 8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 24, 25, 26, 27, 32] := by decide +kernel

-- ACT-IX-1894: Prisons Act, 1894
def instr_718_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"def:prison", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:criminal prisoner", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:convicted criminal prisoner", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:civil prisoner", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:remission system", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:history-ticket", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:Inspector-General", .inForce⟩, ⟨"def:Deputy Inspector-General", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:Medical Subordinate", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:prohibited article", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/expl", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/prov", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/prov", .inForce⟩, ⟨"10/expl", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"12/prov", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩, ⟨"21", .inForce⟩, ⟨"22", .inForce⟩, ⟨"23", .inForce⟩, ⟨"24", .inForce⟩, ⟨"25", .inForce⟩, ⟨"26", .inForce⟩, ⟨"27", .inForce⟩, ⟨"28", .inForce⟩]⟩,
   ⟨"body", "60", .repealed, []⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, []⟩]
def instr_718_defs : List String :=
  ["prison", "criminal prisoner", "convicted criminal prisoner", "civil prisoner", "remission system", "history-ticket", "Inspector-General", "Deputy Inspector-General", "Medical Subordinate", "prohibited article"]
def instr_718_internalRefs : List InternalRef :=
  [⟨"body:12", "59", "", 58, 28, "body"⟩, ⟨"body:18", "12", "", 11, 5, "body"⟩, ⟨"body:44", "42", "", 41, 0, "body"⟩, ⟨"body:45", "59", "", 58, 28, "body"⟩, ⟨"body:46", "46", "9", 45, 10, "body"⟩, ⟨"body:50", "46", "2", 45, 2, "body"⟩, ⟨"body:50", "12", "", 11, 5, "body"⟩, ⟨"body:51", "12", "", 11, 5, "body"⟩, ⟨"body:52", "46", "", 45, 18, "body"⟩, ⟨"body:59", "28", "", 27, 0, "body"⟩, ⟨"body:61", "59", "", 58, 28, "body"⟩]
def instr_718_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-V-1898", 164), ("body:3", "ACT-V-1898", 164), ("body:3", "ACT-III-1900", 50), ("body:23", "ACT-XLV-1860", 399), ("body:59", "ACT-XLV-1860", 399), ("body:59", "ACT-V-1898", 164)]
def instr_718_defRefs : List (String × String × Nat) :=
  []
def instr_718 : Instr :=
  { code := "ACT-IX-1894",
    title := "Prisons Act, 1894",
    year := 1894,
    sections := instr_718_sections,
    defs := instr_718_defs,
    internalRefs := instr_718_internalRefs,
    externalRefs := instr_718_externalRefs,
    defRefs := instr_718_defRefs }
theorem instr_718_missing_sec : internalMissingSectionFaults instr_718 = [] := by decide +kernel
theorem instr_718_omitted_sec : internalOmittedSectionFaults instr_718 = [] := by decide +kernel
theorem instr_718_missing_sub : internalMissingSubFaults instr_718 = [] := by decide +kernel
theorem instr_718_omitted_sub : internalOmittedSubFaults instr_718 = [] := by decide +kernel
theorem instr_718_external : externalFaults statuteIndex statuteIndexTree instr_718 = [] := by decide +kernel
theorem instr_718_defrefs : defRefFaults instr_718 = [] := by decide +kernel
theorem instr_718_dup_secs : duplicateSectionKeys instr_718 = [] := by decide +kernel
theorem instr_718_dup_subs : duplicateSubPaths instr_718 = [("body:47", "1"), ("body:47", "2")] := by decide +kernel
theorem instr_718_body_gaps : bodySectionGaps instr_718 = [] := by decide +kernel

-- ACT-IV-1974: Private Military Organizations (Abolition and Prohibition) Act, 1973
def instr_719_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .omitted, []⟩]
def instr_719_defs : List String :=
  []
def instr_719_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 2, "body"⟩, ⟨"body:3", "2", "", 1, 4, "body"⟩]
def instr_719_externalRefs : List (String × String × Nat) :=
  [("body:2", "the Constitution", 962)]
def instr_719_defRefs : List (String × String × Nat) :=
  []
def instr_719 : Instr :=
  { code := "ACT-IV-1974",
    title := "Private Military Organizations (Abolition and Prohibition) Act, 1973",
    year := 1973,
    sections := instr_719_sections,
    defs := instr_719_defs,
    internalRefs := instr_719_internalRefs,
    externalRefs := instr_719_externalRefs,
    defRefs := instr_719_defRefs }
theorem instr_719_missing_sec : internalMissingSectionFaults instr_719 = [] := by decide +kernel
theorem instr_719_omitted_sec : internalOmittedSectionFaults instr_719 = [] := by decide +kernel
theorem instr_719_missing_sub : internalMissingSubFaults instr_719 = [] := by decide +kernel
theorem instr_719_omitted_sub : internalOmittedSubFaults instr_719 = [] := by decide +kernel
theorem instr_719_external : externalFaults statuteIndex statuteIndexTree instr_719 = [("body:2", "the Constitution")] := by decide +kernel
theorem instr_719_defrefs : defRefFaults instr_719 = [] := by decide +kernel
theorem instr_719_dup_secs : duplicateSectionKeys instr_719 = [] := by decide +kernel
theorem instr_719_dup_subs : duplicateSubPaths instr_719 = [] := by decide +kernel
theorem instr_719_body_gaps : bodySectionGaps instr_719 = [] := by decide +kernel

-- ACT-VI-2012: Private Power and Infrastructure Board Act, 2012
def instr_720_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Alternative or renewable energy", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"ca", .inForce⟩, ⟨"def:institute", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Managing Director", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"ea", .inForce⟩, ⟨"def:organization", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"ga", .inForce⟩, ⟨"def:Prime Minister", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:private power", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:property", .inForce⟩, ⟨"def:Public Sector Power Projects", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:sponsor", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:staff", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/ba", .inForce⟩, ⟨"2/bb", .inForce⟩, ⟨"2/bc", .inForce⟩, ⟨"2/bd", .inForce⟩, ⟨"2/be", .inForce⟩, ⟨"2/bf", .inForce⟩, ⟨"2/bg", .inForce⟩, ⟨"2/bh", .inForce⟩, ⟨"2/bi", .inForce⟩, ⟨"2/bj", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩]⟩,
   ⟨"body", "5A", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .omitted⟩, ⟨"1/c", .inForce⟩, ⟨"1/ca", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/c/iv", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, []⟩]
def instr_720_defs : List String :=
  ["Alternative or renewable energy", "Board", "Chairman", "Fund", "institute", "Managing Director", "member", "organization", "person", "prescribed", "Prime Minister", "private power", "property", "Public Sector Power Projects", "regulations", "rules", "sponsor", "staff"]
def instr_720_internalRefs : List InternalRef :=
  [⟨"body:2", "14", "", 15, 12, "body"⟩, ⟨"body:2", "7", "", 8, 14, "body"⟩, ⟨"body:2", "6", "", 7, 16, "body"⟩, ⟨"body:2", "7", "", 8, 14, "body"⟩, ⟨"body:2", "24", "", 25, 0, "body"⟩, ⟨"body:2", "23", "", 24, 0, "body"⟩, ⟨"body:5", "11", "", 12, 2, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩, ⟨"body:5B", "5B", "1", 6, 0, "body"⟩, ⟨"body:7", "9", "", 10, 8, "body"⟩, ⟨"body:11", "11", "2", 12, 1, "body"⟩, ⟨"body:21", "21", "1", 22, 0, "body"⟩, ⟨"body:29", "7", "", 8, 14, "body"⟩, ⟨"body:29", "7", "", 8, 14, "body"⟩, ⟨"body:29", "29", "1/b", 30, 2, "body"⟩]
def instr_720_externalRefs : List (String × String × Nat) :=
  [("body:12", "ACT-XLV-1860", 399), ("body:29", "ACT-LXXI-1973", 151), ("body:30", "Private Power and Infrastructure Board (Amendment) Act, 2021", 962), ("body:30", "Alternative Energy Development Board Act, 2010", 962), ("body:30", "Alternative Energy Development Board Act, 2010", 962), ("body:30", "Private Power and Infrastructure Board (Amendment) Act, 2021", 962), ("body:30", "Alternative Energy Development Board Act, 2010", 962), ("body:30", "ACT-LXXI-1973", 151), ("body:30", "Private Power and Infrastructure Board (Amendment) Act, 2021", 962), ("body:30", "Private Power and Infrastructure Board (Amendment) Act, 2021", 962), ("body:30", "Private Power Infrastructure Board (Amendment) Act, 2021", 962), ("body:31", "ORD-XLIX-2001", 824), ("body:33", "Energy Development Board Act, 2010", 962)]
def instr_720_defRefs : List (String × String × Nat) :=
  []
def instr_720 : Instr :=
  { code := "ACT-VI-2012",
    title := "Private Power and Infrastructure Board Act, 2012",
    year := 2012,
    sections := instr_720_sections,
    defs := instr_720_defs,
    internalRefs := instr_720_internalRefs,
    externalRefs := instr_720_externalRefs,
    defRefs := instr_720_defRefs }
theorem instr_720_missing_sec : internalMissingSectionFaults instr_720 = [] := by decide +kernel
theorem instr_720_omitted_sec : internalOmittedSectionFaults instr_720 = [] := by decide +kernel
theorem instr_720_missing_sub : internalMissingSubFaults instr_720 = [] := by decide +kernel
theorem instr_720_omitted_sub : internalOmittedSubFaults instr_720 = [] := by decide +kernel
theorem instr_720_external : externalFaults statuteIndex statuteIndexTree instr_720 = [("body:30", "Private Power and Infrastructure Board (Amendment) Act, 2021"), ("body:30", "Alternative Energy Development Board Act, 2010"), ("body:30", "Alternative Energy Development Board Act, 2010"), ("body:30", "Private Power and Infrastructure Board (Amendment) Act, 2021"), ("body:30", "Alternative Energy Development Board Act, 2010"), ("body:30", "Private Power and Infrastructure Board (Amendment) Act, 2021"), ("body:30", "Private Power and Infrastructure Board (Amendment) Act, 2021"), ("body:30", "Private Power Infrastructure Board (Amendment) Act, 2021"), ("body:33", "Energy Development Board Act, 2010")] := by decide +kernel
theorem instr_720_defrefs : defRefFaults instr_720 = [] := by decide +kernel
theorem instr_720_dup_secs : duplicateSectionKeys instr_720 = [] := by decide +kernel
theorem instr_720_dup_subs : duplicateSubPaths instr_720 = [] := by decide +kernel
theorem instr_720_body_gaps : bodySectionGaps instr_720 = [] := by decide +kernel

-- ORD-VI-2001: Private Security Companies Ordinance, 2001
def instr_721_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:company", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Competent Authority", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:licence", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:licensee", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:Licensing Officer", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:private security company", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:security guard", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩]
def instr_721_defs : List String :=
  ["company", "Competent Authority", "licence", "licensee", "Licensing Officer", "private security company", "prescribed", "security guard"]
def instr_721_internalRefs : List InternalRef :=
  [⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:6", "6", "5", 5, 11, "body"⟩, ⟨"body:7", "6", "", 5, 13, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "3", 9, 10, "body"⟩, ⟨"body:11", "10", "", 9, 12, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:15", "14", "1", 13, 0, "body"⟩, ⟨"body:15", "14", "1", 13, 0, "body"⟩]
def instr_721_externalRefs : List (String × String × Nat) :=
  [("body:2", "Companies Ordinance, 1984", 962), ("body:6", "Companies Ordinance 1984", 962), ("body:17", "ACT-V-1898", 164), ("body:21", "ACT-IV-1974", 88)]
def instr_721_defRefs : List (String × String × Nat) :=
  []
def instr_721 : Instr :=
  { code := "ORD-VI-2001",
    title := "Private Security Companies Ordinance, 2001",
    year := 2001,
    sections := instr_721_sections,
    defs := instr_721_defs,
    internalRefs := instr_721_internalRefs,
    externalRefs := instr_721_externalRefs,
    defRefs := instr_721_defRefs }
theorem instr_721_missing_sec : internalMissingSectionFaults instr_721 = [] := by decide +kernel
theorem instr_721_omitted_sec : internalOmittedSectionFaults instr_721 = [] := by decide +kernel
theorem instr_721_missing_sub : internalMissingSubFaults instr_721 = [] := by decide +kernel
theorem instr_721_omitted_sub : internalOmittedSubFaults instr_721 = [] := by decide +kernel
theorem instr_721_external : externalFaults statuteIndex statuteIndexTree instr_721 = [("body:2", "Companies Ordinance, 1984"), ("body:6", "Companies Ordinance 1984")] := by decide +kernel
theorem instr_721_defrefs : defRefFaults instr_721 = [] := by decide +kernel
theorem instr_721_dup_secs : duplicateSectionKeys instr_721 = [] := by decide +kernel
theorem instr_721_dup_subs : duplicateSubPaths instr_721 = [] := by decide +kernel
theorem instr_721_body_gaps : bodySectionGaps instr_721 = [] := by decide +kernel

-- ORD-LII-2000: Privatization Commission Ordinance, 2000
def instr_722_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .omitted⟩, ⟨"c", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Commission Account", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:privatization", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Privatisation Fund", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:privatisation proceeds", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:property", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:regulatory authority", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:Secretary", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:staff", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩, ⟨"3/b/iii", .inForce⟩, ⟨"3/b/iv", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"t", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"b/iv", .inForce⟩, ⟨"b/v", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"7/e", .inForce⟩, ⟨"7/f", .inForce⟩, ⟨"7/g", .inForce⟩, ⟨"7/h", .inForce⟩, ⟨"7/i", .inForce⟩, ⟨"7/j", .inForce⟩, ⟨"7/k", .inForce⟩, ⟨"7/l", .inForce⟩, ⟨"7/m", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .omitted, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "33", .omitted, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩]
def instr_722_sections_1 : List Section :=
  [⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩]
def instr_722_sections : List Section :=
  instr_722_sections_0 ++ (instr_722_sections_1)
def instr_722_defs : List String :=
  ["Board", "Chairman", "Commission", "Commission Account", "member", "person", "prescribed", "privatization", "Privatisation Fund", "privatisation proceeds", "property", "regulations", "regulatory authority", "rules", "Secretary", "staff"]
def instr_722_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 17, "body"⟩, ⟨"body:2", "14", "", 13, 9, "body"⟩, ⟨"body:2", "16", "", 15, 5, "body"⟩, ⟨"body:2", "41", "", 40, 2, "body"⟩, ⟨"body:2", "40", "", 39, 0, "body"⟩, ⟨"body:3", "7", "", 6, 14, "body"⟩, ⟨"body:3", "7", "", 6, 14, "body"⟩, ⟨"body:3", "7", "", 6, 14, "body"⟩, ⟨"body:3", "3", "2", 2, 1, "body"⟩, ⟨"body:3", "3", "2", 2, 1, "body"⟩, ⟨"body:3", "3", "2", 2, 1, "body"⟩, ⟨"body:3", "3", "3/b", 2, 4, "body"⟩, ⟨"body:11", "11", "2", 10, 1, "body"⟩, ⟨"body:16", "16", "1", 15, 0, "body"⟩, ⟨"body:19", "19", "2", 18, 1, "body"⟩, ⟨"body:21", "21", "1", 20, 0, "body"⟩, ⟨"body:27", "27", "1", 26, 0, "body"⟩, ⟨"body:28", "28", "1", 27, 0, "body"⟩, ⟨"body:28", "28", "7/a", 27, 11, "body"⟩, ⟨"body:28", "28", "7/b", 27, 12, "body"⟩, ⟨"body:28", "28", "7/c", 27, 13, "body"⟩, ⟨"body:28", "28", "7/d", 27, 14, "body"⟩, ⟨"body:28", "28", "7/e", 27, 15, "body"⟩, ⟨"body:28", "28", "7/f", 27, 16, "body"⟩, ⟨"body:28", "28", "7/g", 27, 17, "body"⟩, ⟨"body:28", "28", "7/h", 27, 18, "body"⟩, ⟨"body:28", "28", "7/i", 27, 19, "body"⟩, ⟨"body:28", "28", "7/j", 27, 20, "body"⟩, ⟨"body:28", "28", "7/k", 27, 21, "body"⟩, ⟨"body:31", "31", "1", 30, 0, "body"⟩, ⟨"body:35", "35", "1", 34, 0, "body"⟩, ⟨"body:37", "37", "1", 36, 0, "body"⟩]
def instr_722_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XVII-1996", 454), ("body:2", "ACT-XL-1997", 381), ("body:2", "ORD-I-2000", 673), ("body:3", "ACT-LXXI-1973", 151), ("body:3", "ACT-LXXI-1973", 151), ("body:10", "ACT-LXXI-1973", 151), ("body:12", "ACT-XLV-1860", 399), ("body:18", "ACT-II-1882", 23), ("body:28", "ACT-V-1908", 165), ("body:28", "ACT-V-1898", 164), ("body:31", "Privatization Commission (Amendment) Act, 2023", 962)]
def instr_722_defRefs : List (String × String × Nat) :=
  []
def instr_722 : Instr :=
  { code := "ORD-LII-2000",
    title := "Privatization Commission Ordinance, 2000",
    year := 2000,
    sections := instr_722_sections,
    defs := instr_722_defs,
    internalRefs := instr_722_internalRefs,
    externalRefs := instr_722_externalRefs,
    defRefs := instr_722_defRefs }
theorem instr_722_missing_sec : internalMissingSectionFaults instr_722 = [] := by decide +kernel
theorem instr_722_omitted_sec : internalOmittedSectionFaults instr_722 = [] := by decide +kernel
theorem instr_722_missing_sub : internalMissingSubFaults instr_722 = [] := by decide +kernel
theorem instr_722_omitted_sub : internalOmittedSubFaults instr_722 = [] := by decide +kernel
theorem instr_722_external : externalFaults statuteIndex statuteIndexTree instr_722 = [("body:31", "Privatization Commission (Amendment) Act, 2023")] := by decide +kernel
theorem instr_722_defrefs : defRefFaults instr_722 = [] := by decide +kernel
theorem instr_722_dup_secs : duplicateSectionKeys instr_722 = [] := by decide +kernel
def instr_722_dup_subs_expected_0 : List (String × String) := []
theorem instr_722_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_722_sections_0, [], [], [], []⟩ = instr_722_dup_subs_expected_0 := by decide +kernel
def instr_722_dup_subs_expected_1 : List (String × String) := []
theorem instr_722_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_722_sections_1, [], [], [], []⟩ = instr_722_dup_subs_expected_1 := by decide +kernel
theorem instr_722_dup_subs : duplicateSubPaths instr_722 = instr_722_dup_subs_expected_0 ++ (instr_722_dup_subs_expected_1) := ((splitDupSub instr_722_sections_0 (instr_722_sections_1)).trans (appEq instr_722_dup_subs_0 instr_722_dup_subs_1))
theorem instr_722_body_gaps : bodySectionGaps instr_722 = [] := by decide +kernel

-- ACT-IX-1968: Privy Purses (Charged Expenditure) Act, 1968
def instr_723_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, []⟩]
def instr_723_defs : List String :=
  []
def instr_723_internalRefs : List InternalRef :=
  []
def instr_723_externalRefs : List (String × String × Nat) :=
  []
def instr_723_defRefs : List (String × String × Nat) :=
  []
def instr_723 : Instr :=
  { code := "ACT-IX-1968",
    title := "Privy Purses (Charged Expenditure) Act, 1968",
    year := 1968,
    sections := instr_723_sections,
    defs := instr_723_defs,
    internalRefs := instr_723_internalRefs,
    externalRefs := instr_723_externalRefs,
    defRefs := instr_723_defRefs }
theorem instr_723_missing_sec : internalMissingSectionFaults instr_723 = [] := by decide +kernel
theorem instr_723_omitted_sec : internalOmittedSectionFaults instr_723 = [] := by decide +kernel
theorem instr_723_missing_sub : internalMissingSubFaults instr_723 = [] := by decide +kernel
theorem instr_723_omitted_sub : internalOmittedSubFaults instr_723 = [] := by decide +kernel
theorem instr_723_external : externalFaults statuteIndex statuteIndexTree instr_723 = [] := by decide +kernel
theorem instr_723_defrefs : defRefFaults instr_723 = [] := by decide +kernel
theorem instr_723_dup_secs : duplicateSectionKeys instr_723 = [] := by decide +kernel
theorem instr_723_dup_subs : duplicateSubPaths instr_723 = [] := by decide +kernel
theorem instr_723_body_gaps : bodySectionGaps instr_723 = [] := by decide +kernel

-- ORD-XLV-1960: Probation of Offenders Ordinance, 1960
def instr_724_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Officer-in-charge", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:probation officer", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:probation order", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Probation Department", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .omitted⟩, ⟨"1/d", .omitted⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "15", .omitted, []⟩,
   ⟨"body", "16", .omitted, []⟩,
   ⟨"body", "17", .inForce, []⟩]
def instr_724_defs : List String :=
  ["Code", "Court", "Officer-in-charge", "probation officer", "probation order", "Probation Department"]
def instr_724_internalRefs : List InternalRef :=
  [⟨"body:2", "12", "", 11, 3, "body"⟩, ⟨"body:2", "5", "", 4, 6, "body"⟩, ⟨"body:3", "4", "", 3, 6, "body"⟩, ⟨"body:3", "5", "", 4, 6, "body"⟩, ⟨"body:6", "4", "", 3, 6, "body"⟩, ⟨"body:6", "5", "", 4, 6, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "5", "", 4, 6, "body"⟩, ⟨"body:7", "5", "2", 4, 4, "body"⟩, ⟨"body:7", "6", "", 5, 4, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:7", "7", "3/b", 6, 4, "body"⟩, ⟨"body:8", "4", "", 3, 6, "body"⟩, ⟨"body:8", "5", "", 4, 6, "body"⟩, ⟨"body:10", "5", "", 4, 6, "body"⟩, ⟨"body:11", "4", "", 3, 6, "body"⟩, ⟨"body:11", "5", "", 4, 6, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:13", "5", "", 4, 6, "body"⟩]
def instr_724_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:5", "ACT-XLV-1860", 399), ("body:17", "ACT-VIII-1897", 242), ("body:17", "Punjab Borstal Act, 1926", 962), ("body:17", "Punjab Children Ordinance, 1983", 962), ("body:17", "Punjab Youthful Offenders Ordinance, 1983", 962), ("body:17", "Sind Children Act, 1955", 962)]
def instr_724_defRefs : List (String × String × Nat) :=
  []
def instr_724 : Instr :=
  { code := "ORD-XLV-1960",
    title := "Probation of Offenders Ordinance, 1960",
    year := 1960,
    sections := instr_724_sections,
    defs := instr_724_defs,
    internalRefs := instr_724_internalRefs,
    externalRefs := instr_724_externalRefs,
    defRefs := instr_724_defRefs }
theorem instr_724_missing_sec : internalMissingSectionFaults instr_724 = [] := by decide +kernel
theorem instr_724_omitted_sec : internalOmittedSectionFaults instr_724 = [] := by decide +kernel
theorem instr_724_missing_sub : internalMissingSubFaults instr_724 = [] := by decide +kernel
theorem instr_724_omitted_sub : internalOmittedSubFaults instr_724 = [] := by decide +kernel
theorem instr_724_external : externalFaults statuteIndex statuteIndexTree instr_724 = [("body:17", "Punjab Borstal Act, 1926"), ("body:17", "Punjab Children Ordinance, 1983"), ("body:17", "Punjab Youthful Offenders Ordinance, 1983"), ("body:17", "Sind Children Act, 1955")] := by decide +kernel
theorem instr_724_defrefs : defRefFaults instr_724 = [] := by decide +kernel
theorem instr_724_dup_secs : duplicateSectionKeys instr_724 = [] := by decide +kernel
theorem instr_724_dup_subs : duplicateSubPaths instr_724 = [] := by decide +kernel
theorem instr_724_body_gaps : bodySectionGaps instr_724 = [] := by decide +kernel

-- ACT-XX-1941: Professions Tax Limitation Act, 1941
def instr_725_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩]
def instr_725_defs : List String :=
  []
def instr_725_internalRefs : List InternalRef :=
  [⟨"body:2", "2", "1", 1, 0, "body"⟩]
def instr_725_externalRefs : List (String × String × Nat) :=
  [("body:3", "Federal Laws (Revision and Declaration) Ordinance, 1981", 962)]
def instr_725_defRefs : List (String × String × Nat) :=
  []
def instr_725 : Instr :=
  { code := "ACT-XX-1941",
    title := "Professions Tax Limitation Act, 1941",
    year := 1941,
    sections := instr_725_sections,
    defs := instr_725_defs,
    internalRefs := instr_725_internalRefs,
    externalRefs := instr_725_externalRefs,
    defRefs := instr_725_defRefs }
theorem instr_725_missing_sec : internalMissingSectionFaults instr_725 = [] := by decide +kernel
theorem instr_725_omitted_sec : internalOmittedSectionFaults instr_725 = [] := by decide +kernel
theorem instr_725_missing_sub : internalMissingSubFaults instr_725 = [] := by decide +kernel
theorem instr_725_omitted_sub : internalOmittedSubFaults instr_725 = [] := by decide +kernel
theorem instr_725_external : externalFaults statuteIndex statuteIndexTree instr_725 = [("body:3", "Federal Laws (Revision and Declaration) Ordinance, 1981")] := by decide +kernel
theorem instr_725_defrefs : defRefFaults instr_725 = [] := by decide +kernel
theorem instr_725_dup_secs : duplicateSectionKeys instr_725 = [] := by decide +kernel
theorem instr_725_dup_subs : duplicateSubPaths instr_725 = [] := by decide +kernel
theorem instr_725_body_gaps : bodySectionGaps instr_725 = [] := by decide +kernel

-- ORD-LXXIV-2002: Prohibitation of Smoking and Protection of Non-Smokers Health Ordinance, 2002
def instr_726_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:advertisement", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:authorized officer", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:place of public work or use", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:promotion", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:public service vehicle", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:rule", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:smoking", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_726_defs : List String :=
  ["advertisement", "authorized officer", "place of public work or use", "promotion", "public service vehicle", "rule", "smoking"]
def instr_726_internalRefs : List InternalRef :=
  [⟨"body:2", "4", "", 3, 2, "body"⟩, ⟨"body:2", "3", "", 2, 0, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:11", "5", "", 4, 0, "body"⟩, ⟨"body:11", "6", "", 5, 0, "body"⟩, ⟨"body:11", "10", "", 9, 0, "body"⟩, ⟨"body:11", "7", "", 6, 0, "body"⟩, ⟨"body:11", "8", "", 7, 0, "body"⟩, ⟨"body:11", "9", "", 8, 0, "body"⟩]
def instr_726_externalRefs : List (String × String × Nat) :=
  [("body:2", "ORD-XIX-1965", 807), ("body:4", "ACT-XLV-1860", 399), ("body:6", "ORD-XIX-1965", 807), ("body:13", "ACT-V-1898", 164), ("body:14", "ACT-V-1898", 164)]
def instr_726_defRefs : List (String × String × Nat) :=
  []
def instr_726 : Instr :=
  { code := "ORD-LXXIV-2002",
    title := "Prohibitation of Smoking and Protection of Non-Smokers Health Ordinance, 2002",
    year := 2002,
    sections := instr_726_sections,
    defs := instr_726_defs,
    internalRefs := instr_726_internalRefs,
    externalRefs := instr_726_externalRefs,
    defRefs := instr_726_defRefs }
theorem instr_726_missing_sec : internalMissingSectionFaults instr_726 = [] := by decide +kernel
theorem instr_726_omitted_sec : internalOmittedSectionFaults instr_726 = [] := by decide +kernel
theorem instr_726_missing_sub : internalMissingSubFaults instr_726 = [] := by decide +kernel
theorem instr_726_omitted_sub : internalOmittedSubFaults instr_726 = [] := by decide +kernel
theorem instr_726_external : externalFaults statuteIndex statuteIndexTree instr_726 = [] := by decide +kernel
theorem instr_726_defrefs : defRefFaults instr_726 = [] := by decide +kernel
theorem instr_726_dup_secs : duplicateSectionKeys instr_726 = [] := by decide +kernel
theorem instr_726_dup_subs : duplicateSubPaths instr_726 = [] := by decide +kernel
theorem instr_726_body_gaps : bodySectionGaps instr_726 = [] := by decide +kernel

-- PO-4-1979: Prohibition (Enforcement of Hadd) Order, 1979
def instr_727_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:adult", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:authorised medical officer", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:bottling", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:buying", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Collector", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:had", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:intoxicant", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:intoxicating liquor", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:manufacture", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:place", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Prohibition Officer", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:public place", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:rectification", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:selling", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:ta'zir", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:transport", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩]
def instr_727_defs : List String :=
  ["adult", "authorised medical officer", "bottling", "buying", "Collector", "had", "intoxicant", "intoxicating liquor", "manufacture", "place", "Prohibition Officer", "public place", "rectification", "selling", "ta'zir", "transport"]
def instr_727_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "2", 2, 5, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:19", "19", "2", 18, 3, "body"⟩]
def instr_727_externalRefs : List (String × String × Nat) :=
  [("body:8", "ACT-V-1898", 164), ("body:10", "ACT-V-1898", 164), ("body:26", "ACT-XLV-1860", 399), ("body:26", "ACT-XLV-1860", 399), ("body:27", "ACT-V-1898", 164), ("body:27", "ACT-V-1898", 164), ("body:33", "Prohibition Act, 1977", 962), ("body:33", "Balochistan Prohibition Ordinance, 1978", 962), ("body:33", "North-West Frontier Province Prohibition Ordinance, 1978", 962), ("body:33", "Punjab Prohibition Ordinance, 1978", 962), ("body:33", "Sind Prohibition Ordinance, 1978", 962), ("sch1:4", "Dangerous Drugs Act, 1930", 962)]
def instr_727_defRefs : List (String × String × Nat) :=
  []
def instr_727 : Instr :=
  { code := "PO-4-1979",
    title := "Prohibition (Enforcement of Hadd) Order, 1979",
    year := 1979,
    sections := instr_727_sections,
    defs := instr_727_defs,
    internalRefs := instr_727_internalRefs,
    externalRefs := instr_727_externalRefs,
    defRefs := instr_727_defRefs }
theorem instr_727_missing_sec : internalMissingSectionFaults instr_727 = [] := by decide +kernel
theorem instr_727_omitted_sec : internalOmittedSectionFaults instr_727 = [] := by decide +kernel
theorem instr_727_missing_sub : internalMissingSubFaults instr_727 = [] := by decide +kernel
theorem instr_727_omitted_sub : internalOmittedSubFaults instr_727 = [] := by decide +kernel
theorem instr_727_external : externalFaults statuteIndex statuteIndexTree instr_727 = [("body:33", "Prohibition Act, 1977"), ("body:33", "Balochistan Prohibition Ordinance, 1978"), ("body:33", "North-West Frontier Province Prohibition Ordinance, 1978"), ("body:33", "Punjab Prohibition Ordinance, 1978"), ("body:33", "Sind Prohibition Ordinance, 1978"), ("sch1:4", "Dangerous Drugs Act, 1930")] := by decide +kernel
theorem instr_727_defrefs : defRefFaults instr_727 = [] := by decide +kernel
theorem instr_727_dup_secs : duplicateSectionKeys instr_727 = [] := by decide +kernel
theorem instr_727_dup_subs : duplicateSubPaths instr_727 = [("body:16", "1/a"), ("body:16", "1/b")] := by decide +kernel
theorem instr_727_body_gaps : bodySectionGaps instr_727 = [] := by decide +kernel

-- ACT-IV-2010: Protection Against Harassment of Women at the Work Place Act, 2010
def instr_728_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:accused", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:CBA", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Competent Authority", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:complainant", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:employee", .inForce⟩, ⟨"g", .inForce⟩, ⟨"g/i", .inForce⟩, ⟨"g/ii", .inForce⟩, ⟨"g/iii", .inForce⟩, ⟨"g/iv", .inForce⟩, ⟨"g/v", .inForce⟩, ⟨"g/vi", .inForce⟩, ⟨"g/vii", .inForce⟩, ⟨"g/viii", .inForce⟩, ⟨"g/ix", .inForce⟩, ⟨"g/x", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:harassment", .inForce⟩, ⟨"i", .inForce⟩, ⟨"i/ii", .inForce⟩, ⟨"i/i", .inForce⟩, ⟨"def:Inquiry Committee", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:management", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Ombudsperson", .inForce⟩, ⟨"1", .inForce⟩, ⟨"def:organization", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:workplace", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/i/a", .inForce⟩, ⟨"4/i/b", .inForce⟩, ⟨"4/i/c", .inForce⟩, ⟨"4/i/d", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/ii/a", .inForce⟩, ⟨"4/ii/b", .inForce⟩, ⟨"4/ii/c", .inForce⟩, ⟨"4/ii/d", .inForce⟩, ⟨"4/ii/da", .inForce⟩, ⟨"4/ii/e", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩]
def instr_728_defs : List String :=
  ["accused", "CBA", "Code", "Competent Authority", "complainant", "employee", "harassment", "Inquiry Committee", "management", "Ombudsperson", "organization", "workplace"]
def instr_728_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "1", 2, 0, "body"⟩, ⟨"body:2", "7", "", 6, 2, "body"⟩, ⟨"body:4", "4", "4", 3, 12, "body"⟩, ⟨"body:5", "4", "4", 3, 12, "body"⟩, ⟨"body:6", "7", "", 6, 2, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:6", "6", "3", 5, 2, "body"⟩, ⟨"body:9", "8", "5", 7, 4, "body"⟩, ⟨"body:10", "4", "4", 3, 12, "body"⟩, ⟨"body:11", "3", "", 2, 4, "body"⟩, ⟨"body:11", "4", "", 3, 29, "body"⟩]
def instr_728_externalRefs : List (String × String × Nat) :=
  [("body:2", "Industrial Relations Act, 2008", 962), ("body:2", "ACT-XIX-2017", 374), ("body:10", "ACT-V-1908", 165)]
def instr_728_defRefs : List (String × String × Nat) :=
  []
def instr_728 : Instr :=
  { code := "ACT-IV-2010",
    title := "Protection Against Harassment of Women at the Work Place Act, 2010",
    year := 2010,
    sections := instr_728_sections,
    defs := instr_728_defs,
    internalRefs := instr_728_internalRefs,
    externalRefs := instr_728_externalRefs,
    defRefs := instr_728_defRefs }
theorem instr_728_missing_sec : internalMissingSectionFaults instr_728 = [] := by decide +kernel
theorem instr_728_omitted_sec : internalOmittedSectionFaults instr_728 = [] := by decide +kernel
theorem instr_728_missing_sub : internalMissingSubFaults instr_728 = [] := by decide +kernel
theorem instr_728_omitted_sub : internalOmittedSubFaults instr_728 = [] := by decide +kernel
theorem instr_728_external : externalFaults statuteIndex statuteIndexTree instr_728 = [("body:2", "Industrial Relations Act, 2008")] := by decide +kernel
theorem instr_728_defrefs : defRefFaults instr_728 = [] := by decide +kernel
theorem instr_728_dup_secs : duplicateSectionKeys instr_728 = [] := by decide +kernel
theorem instr_728_dup_subs : duplicateSubPaths instr_728 = [] := by decide +kernel
theorem instr_728_body_gaps : bodySectionGaps instr_728 = [] := by decide +kernel

-- ORD-XCIII-2002: Protection of Breast Feeding and Child Nutrition Ordinance, 2002
def instr_729_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:infant", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:advertising", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:container", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:designated product", .inForce⟩, ⟨"f/i", .inForce⟩, ⟨"f/ii", .inForce⟩, ⟨"f/iii", .inForce⟩, ⟨"f/iv", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:complementary food", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:infant-formula", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:feeding bottle", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:nipple shield", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:pacifier", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:follow-up formula", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:distributor", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:health care facility", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:health professional", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:health worker", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:Inspector", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:label", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:manufacturer", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:market", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"def:promotion", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Provincial Committee", .inForce⟩, ⟨"y", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"z", .inForce⟩, ⟨"def:sample", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩]
def instr_729_defs : List String :=
  ["infant", "advertising", "Board", "container", "designated product", "complementary food", "infant-formula", "feeding bottle", "nipple shield", "pacifier", "follow-up formula", "distributor", "health care facility", "health professional", "health worker", "Inspector", "label", "manufacturer", "market", "person", "prescribed", "promotion", "Provincial Committee", "rules", "sample"]
def instr_729_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 7, "body"⟩, ⟨"body:2", "12", "", 11, 2, "body"⟩, ⟨"body:2", "3", "", 2, 7, "body"⟩, ⟨"body:3", "3", "5", 2, 6, "body"⟩, ⟨"body:4", "4", "d", 3, 3, "body"⟩, ⟨"body:7", "8", "", 7, 12, "body"⟩, ⟨"body:8", "8", "4/b", 7, 6, "body"⟩, ⟨"body:10", "9", "", 8, 3, "body"⟩, ⟨"body:15", "13", "", 12, 3, "body"⟩, ⟨"body:17", "8", "1", 7, 0, "body"⟩, ⟨"body:17", "11", "", 10, 5, "body"⟩]
def instr_729_externalRefs : List (String × String × Nat) :=
  [("body:14", "ACT-IX-1908", 106), ("body:14", "ACT-IX-1908", 106), ("body:16", "Medical and Dental Council Ordinance, 1962", 962)]
def instr_729_defRefs : List (String × String × Nat) :=
  []
def instr_729 : Instr :=
  { code := "ORD-XCIII-2002",
    title := "Protection of Breast Feeding and Child Nutrition Ordinance, 2002",
    year := 2002,
    sections := instr_729_sections,
    defs := instr_729_defs,
    internalRefs := instr_729_internalRefs,
    externalRefs := instr_729_externalRefs,
    defRefs := instr_729_defRefs }
theorem instr_729_missing_sec : internalMissingSectionFaults instr_729 = [] := by decide +kernel
theorem instr_729_omitted_sec : internalOmittedSectionFaults instr_729 = [] := by decide +kernel
theorem instr_729_missing_sub : internalMissingSubFaults instr_729 = [] := by decide +kernel
theorem instr_729_omitted_sub : internalOmittedSubFaults instr_729 = [] := by decide +kernel
theorem instr_729_external : externalFaults statuteIndex statuteIndexTree instr_729 = [("body:16", "Medical and Dental Council Ordinance, 1962")] := by decide +kernel
theorem instr_729_defrefs : defRefFaults instr_729 = [] := by decide +kernel
theorem instr_729_dup_secs : duplicateSectionKeys instr_729 = [] := by decide +kernel
theorem instr_729_dup_subs : duplicateSubPaths instr_729 = [] := by decide +kernel
theorem instr_729_body_gaps : bodySectionGaps instr_729 = [] := by decide +kernel

-- ORD-V-2002: Protection of Communal Properties of Minorities Ordinance, 2001
def instr_730_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Property", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩]
def instr_730_defs : List String :=
  ["Commission", "Property"]
def instr_730_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:5", "3", "", 2, 3, "body"⟩]
def instr_730_externalRefs : List (String × String × Nat) :=
  [("body:4", "ACT-XIII-1975", 325)]
def instr_730_defRefs : List (String × String × Nat) :=
  []
def instr_730 : Instr :=
  { code := "ORD-V-2002",
    title := "Protection of Communal Properties of Minorities Ordinance, 2001",
    year := 2001,
    sections := instr_730_sections,
    defs := instr_730_defs,
    internalRefs := instr_730_internalRefs,
    externalRefs := instr_730_externalRefs,
    defRefs := instr_730_defRefs }
theorem instr_730_missing_sec : internalMissingSectionFaults instr_730 = [] := by decide +kernel
theorem instr_730_omitted_sec : internalOmittedSectionFaults instr_730 = [] := by decide +kernel
theorem instr_730_missing_sub : internalMissingSubFaults instr_730 = [] := by decide +kernel
theorem instr_730_omitted_sub : internalOmittedSubFaults instr_730 = [] := by decide +kernel
theorem instr_730_external : externalFaults statuteIndex statuteIndexTree instr_730 = [] := by decide +kernel
theorem instr_730_defrefs : defRefFaults instr_730 = [] := by decide +kernel
theorem instr_730_dup_secs : duplicateSectionKeys instr_730 = [] := by decide +kernel
theorem instr_730_dup_subs : duplicateSubPaths instr_730 = [] := by decide +kernel
theorem instr_730_body_gaps : bodySectionGaps instr_730 = [] := by decide +kernel

-- ACT-XII-1992: Protection of Economic Reforms Act, 1992
def instr_731_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:economic reforms", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩]
def instr_731_defs : List String :=
  ["Government", "economic reforms"]
def instr_731_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1", 3, 0, "body"⟩]
def instr_731_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-VII-1947", 222), ("body:3", "ACT-IV-1969", 87), ("body:3", "Income Tax Ordinance, 1979", 962), ("body:4", "ACT-VII-1947", 222), ("sch1:1", "Income Tax Ordinance, 1979", 962), ("sch1:2", "ACT-IV-1969", 87)]
def instr_731_defRefs : List (String × String × Nat) :=
  []
def instr_731 : Instr :=
  { code := "ACT-XII-1992",
    title := "Protection of Economic Reforms Act, 1992",
    year := 1992,
    sections := instr_731_sections,
    defs := instr_731_defs,
    internalRefs := instr_731_internalRefs,
    externalRefs := instr_731_externalRefs,
    defRefs := instr_731_defRefs }
theorem instr_731_missing_sec : internalMissingSectionFaults instr_731 = [] := by decide +kernel
theorem instr_731_omitted_sec : internalOmittedSectionFaults instr_731 = [] := by decide +kernel
theorem instr_731_missing_sub : internalMissingSubFaults instr_731 = [] := by decide +kernel
theorem instr_731_omitted_sub : internalOmittedSubFaults instr_731 = [] := by decide +kernel
theorem instr_731_external : externalFaults statuteIndex statuteIndexTree instr_731 = [("body:3", "Income Tax Ordinance, 1979"), ("sch1:1", "Income Tax Ordinance, 1979")] := by decide +kernel
theorem instr_731_defrefs : defRefFaults instr_731 = [] := by decide +kernel
theorem instr_731_dup_secs : duplicateSectionKeys instr_731 = [] := by decide +kernel
theorem instr_731_dup_subs : duplicateSubPaths instr_731 = [] := by decide +kernel
theorem instr_731_body_gaps : bodySectionGaps instr_731 = [] := by decide +kernel

-- ACT-XXIII-2021: Protection of Journalists and Media Professionals Act, 2021
def instr_732_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Act", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Commission", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:Compensation", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:Constitution", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:Federal Ombudsman", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"def:Harassment", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"def:Intimidation", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"def:Journalist", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:Media professional", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:Media owner", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:Non-journalist", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:Sources", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:Torture", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"sch1", "partA", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"sch1", "partA/1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"sch1", "partA/2", .inForce, []⟩,
   ⟨"sch1", "partA/3", .inForce, []⟩,
   ⟨"sch1", "partB", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/c/i", .inForce⟩, ⟨"3/c/ii", .inForce⟩, ⟨"3/c/iii", .inForce⟩]⟩,
   ⟨"sch1", "partB/1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"sch1", "partB/2", .inForce, []⟩,
   ⟨"sch1", "partB/3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩]⟩]
def instr_732_defs : List String :=
  ["Act", "Authority", "Commission", "Compensation", "Constitution", "Federal Ombudsman", "Government", "Harassment", "Intimidation", "Journalist", "Media professional", "Media owner", "Non-journalist", "Sources", "Schedule", "Torture"]
def instr_732_internalRefs : List InternalRef :=
  [⟨"body:2", "12", "", 11, 13, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:5", "5", "2", 4, 1, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:6", "6", "2", 5, 1, "body"⟩, ⟨"body:7", "7", "2", 6, 1, "body"⟩, ⟨"body:8", "2", "1/h", 1, 15, "body"⟩, ⟨"body:8", "8", "2", 7, 1, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:11", "11", "1", 10, 0, "body"⟩]
def instr_732_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XVI-2020", 441), ("body:2", "the Constitution of the Islamic Republic of Pakistan", 962), ("body:2", "Harassment Against Women at Workplace Act, 2012", 962), ("body:2", "ACT-XLV-1860", 399), ("body:2", "ACT-V-1898", 164), ("body:3", "the Constitution", 962), ("body:20", "ACT-V-1908", 165), ("body:20", "ACT-XLV-1860", 399), ("body:20", "ACT-XLV-1860", 399), ("body:20", "ACT-XLV-1860", 399), ("body:20", "ACT-XLV-1860", 399), ("body:20", "ACT-XLV-1860", 399), ("body:20", "ACT-V-1898", 164), ("body:20", "ACT-V-1898", 164), ("body:20", "ACT-XLV-1860", 399), ("body:20", "ACT-XLV-1860", 399), ("body:20", "ACT-XLV-1860", 399)]
def instr_732_defRefs : List (String × String × Nat) :=
  []
def instr_732 : Instr :=
  { code := "ACT-XXIII-2021",
    title := "Protection of Journalists and Media Professionals Act, 2021",
    year := 2021,
    sections := instr_732_sections,
    defs := instr_732_defs,
    internalRefs := instr_732_internalRefs,
    externalRefs := instr_732_externalRefs,
    defRefs := instr_732_defRefs }
theorem instr_732_missing_sec : internalMissingSectionFaults instr_732 = [] := by decide +kernel
theorem instr_732_omitted_sec : internalOmittedSectionFaults instr_732 = [] := by decide +kernel
theorem instr_732_missing_sub : internalMissingSubFaults instr_732 = [] := by decide +kernel
theorem instr_732_omitted_sub : internalOmittedSubFaults instr_732 = [] := by decide +kernel
theorem instr_732_external : externalFaults statuteIndex statuteIndexTree instr_732 = [("body:2", "the Constitution of the Islamic Republic of Pakistan"), ("body:2", "Harassment Against Women at Workplace Act, 2012"), ("body:3", "the Constitution")] := by decide +kernel
theorem instr_732_defrefs : defRefFaults instr_732 = [] := by decide +kernel
theorem instr_732_dup_secs : duplicateSectionKeys instr_732 = [] := by decide +kernel
theorem instr_732_dup_subs : duplicateSubPaths instr_732 = [] := by decide +kernel
theorem instr_732_body_gaps : bodySectionGaps instr_732 = [] := by decide +kernel

-- ACT-X-2014: Protection of Pakistan Act, 2014
def instr_733_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:armed forces", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:civil armed forces", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:enemy alien", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:militant", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Police", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:Preparing to commit a scheduled offence", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:Prosecuting agency", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Prosecutor General", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:Scheduled offence", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:Special Court", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Special Judicial Magistrate", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/a/iv", .inForce⟩, ⟨"2/a/v", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩]
def instr_733_defs : List String :=
  ["armed forces", "civil armed forces", "Code", "enemy alien", "Government", "militant", "Police", "Preparing to commit a scheduled offence", "Prosecuting agency", "Prosecutor General", "Schedule", "Scheduled offence", "Special Court", "Special Judicial Magistrate"]
def instr_733_internalRefs : List InternalRef :=
  [⟨"body:2", "12", "", 11, 3, "body"⟩, ⟨"body:2", "8", "", 7, 7, "body"⟩, ⟨"body:2", "8", "", 7, 7, "body"⟩, ⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "2", 2, 1, "body"⟩, ⟨"body:5", "3", "2/b", 2, 10, "body"⟩, ⟨"body:5", "3", "2/c", 2, 11, "body"⟩, ⟨"body:5", "2", "d", 1, 6, "body"⟩, ⟨"body:5", "15", "", 14, 3, "body"⟩, ⟨"body:6", "5", "5", 4, 6, "body"⟩, ⟨"body:6", "9", "2", 8, 2, "body"⟩, ⟨"body:25", "25", "1", 24, 0, "body"⟩]
def instr_733_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1898", 164), ("body:2", "ACT-II-1951", 33), ("body:2", "the Constitution", 962), ("body:6", "the Constitution", 962), ("body:6", "the Constitution", 962), ("body:6", "the Constitution", 962), ("body:6", "Protection of Pakistan (Amendment) Ordinance, 2014", 962), ("body:7", "PO-X-1984", 961), ("body:9", "the Constitution", 962), ("body:14", "ACT-V-1898", 164), ("body:16", "ACT-XLV-1860", 399)]
def instr_733_defRefs : List (String × String × Nat) :=
  []
def instr_733 : Instr :=
  { code := "ACT-X-2014",
    title := "Protection of Pakistan Act, 2014",
    year := 2014,
    sections := instr_733_sections,
    defs := instr_733_defs,
    internalRefs := instr_733_internalRefs,
    externalRefs := instr_733_externalRefs,
    defRefs := instr_733_defRefs }
theorem instr_733_missing_sec : internalMissingSectionFaults instr_733 = [] := by decide +kernel
theorem instr_733_omitted_sec : internalOmittedSectionFaults instr_733 = [] := by decide +kernel
theorem instr_733_missing_sub : internalMissingSubFaults instr_733 = [] := by decide +kernel
theorem instr_733_omitted_sub : internalOmittedSubFaults instr_733 = [] := by decide +kernel
theorem instr_733_external : externalFaults statuteIndex statuteIndexTree instr_733 = [("body:2", "the Constitution"), ("body:6", "the Constitution"), ("body:6", "the Constitution"), ("body:6", "the Constitution"), ("body:6", "Protection of Pakistan (Amendment) Ordinance, 2014"), ("body:9", "the Constitution")] := by decide +kernel
theorem instr_733_defrefs : defRefFaults instr_733 = [] := by decide +kernel
theorem instr_733_dup_secs : duplicateSectionKeys instr_733 = [] := by decide +kernel
theorem instr_733_dup_subs : duplicateSubPaths instr_733 = [("body:2", "a"), ("body:2", "b"), ("body:2", "a"), ("body:2", "b"), ("body:2", "c"), ("body:2", "d"), ("body:2", "e")] := by decide +kernel
theorem instr_733_body_gaps : bodySectionGaps instr_733 = [] := by decide +kernel

-- ACT-XVII-1948: Protection of Ports (Special Measures) Act, 1948
def instr_734_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:port", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:protected area", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩]
def instr_734_defs : List String :=
  ["port", "protected area"]
def instr_734_internalRefs : List InternalRef :=
  [⟨"body:3", "3", "1", 2, 0, "body"⟩, ⟨"body:3", "3", "2", 2, 1, "body"⟩, ⟨"body:5", "4", "", 3, 5, "body"⟩]
def instr_734_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-XV-1908", 414)]
def instr_734_defRefs : List (String × String × Nat) :=
  []
def instr_734 : Instr :=
  { code := "ACT-XVII-1948",
    title := "Protection of Ports (Special Measures) Act, 1948",
    year := 1948,
    sections := instr_734_sections,
    defs := instr_734_defs,
    internalRefs := instr_734_internalRefs,
    externalRefs := instr_734_externalRefs,
    defRefs := instr_734_defRefs }
theorem instr_734_missing_sec : internalMissingSectionFaults instr_734 = [] := by decide +kernel
theorem instr_734_omitted_sec : internalOmittedSectionFaults instr_734 = [] := by decide +kernel
theorem instr_734_missing_sub : internalMissingSubFaults instr_734 = [] := by decide +kernel
theorem instr_734_omitted_sub : internalOmittedSubFaults instr_734 = [] := by decide +kernel
theorem instr_734_external : externalFaults statuteIndex statuteIndexTree instr_734 = [] := by decide +kernel
theorem instr_734_defrefs : defRefFaults instr_734 = [] := by decide +kernel
theorem instr_734_dup_secs : duplicateSectionKeys instr_734 = [] := by decide +kernel
theorem instr_734_dup_subs : duplicateSubPaths instr_734 = [] := by decide +kernel
theorem instr_734_body_gaps : bodySectionGaps instr_734 = [] := by decide +kernel

-- ACT-XIX-1925: Provident Funds Act, 1925
def instr_735_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:compulsory deposit", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:contribution", .inForce⟩, ⟨"def:contributory Provident Fund", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:dependant", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Government Provident Fund", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Provident Fund", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Railway administration", .inForce⟩, ⟨"f/i", .inForce⟩, ⟨"f/ii", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Railway Provident Fund", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/expl", .inForce⟩]⟩,
   ⟨"body", "9", .omitted, []⟩,
   ⟨"body", "10", .repealed, []⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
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
   ⟨"sch1", "42", .inForce, []⟩]
def instr_735_defs : List String :=
  ["compulsory deposit", "contribution", "contributory Provident Fund", "dependant", "Government Provident Fund", "Provident Fund", "Railway administration", "Railway Provident Fund"]
def instr_735_internalRefs : List InternalRef :=
  [⟨"body:4", "3", "", 2, 2, "body"⟩, ⟨"body:4", "4", "1/a", 3, 1, "body"⟩, ⟨"body:4", "4", "1/a", 3, 1, "body"⟩, ⟨"body:4", "4", "1/b", 3, 2, "body"⟩, ⟨"body:4", "4", "1/a", 3, 1, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:8", "6", "", 5, 2, "body"⟩]
def instr_735_externalRefs : List (String × String × Nat) :=
  [("body:3", "ACT-V-1920", 169), ("body:4", "ACT-XXXIX-1925", 630), ("body:5", "ACT-XXXIX-1925", 630), ("body:5", "Provident Funds (Amendment) Act, 1946", 962), ("body:8", "ACT-IX-1914", 108), ("body:8", "the Constitution", 962), ("body:8", "ACT-XXI-1860", 494)]
def instr_735_defRefs : List (String × String × Nat) :=
  []
def instr_735 : Instr :=
  { code := "ACT-XIX-1925",
    title := "Provident Funds Act, 1925",
    year := 1925,
    sections := instr_735_sections,
    defs := instr_735_defs,
    internalRefs := instr_735_internalRefs,
    externalRefs := instr_735_externalRefs,
    defRefs := instr_735_defRefs }
theorem instr_735_missing_sec : internalMissingSectionFaults instr_735 = [] := by decide +kernel
theorem instr_735_omitted_sec : internalOmittedSectionFaults instr_735 = [] := by decide +kernel
theorem instr_735_missing_sub : internalMissingSubFaults instr_735 = [] := by decide +kernel
theorem instr_735_omitted_sub : internalOmittedSubFaults instr_735 = [] := by decide +kernel
theorem instr_735_external : externalFaults statuteIndex statuteIndexTree instr_735 = [("body:5", "Provident Funds (Amendment) Act, 1946"), ("body:8", "the Constitution")] := by decide +kernel
theorem instr_735_defrefs : defRefFaults instr_735 = [] := by decide +kernel
theorem instr_735_dup_secs : duplicateSectionKeys instr_735 = [] := by decide +kernel
theorem instr_735_dup_subs : duplicateSubPaths instr_735 = [("body:4", "1/c/i"), ("body:4", "1/c/ii")] := by decide +kernel
theorem instr_735_body_gaps : bodySectionGaps instr_735 = [] := by decide +kernel

-- ORD-X-1965: Provincial Employees' Social Security Ordinance, 1965
def instr_736_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:appointed day", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:Commissioner", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:confinement", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:contribution", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:dependent", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:disablement", .inForce⟩, ⟨"def:domestic servant", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:employee", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"8/d", .inForce⟩, ⟨"8/e", .omitted⟩, ⟨"8/f", .inForce⟩, ⟨"8/prov", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:employer", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:employment injury", .inForce⟩, ⟨"11", .inForce⟩, ⟨"def:establishment", .inForce⟩, ⟨"12", .inForce⟩, ⟨"def:Fund", .inForce⟩, ⟨"13", .inForce⟩, ⟨"def:Governing Body", .inForce⟩, ⟨"14", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"15", .inForce⟩, ⟨"def:industry", .inForce⟩, ⟨"16", .inForce⟩, ⟨"def:Institution", .inForce⟩, ⟨"17", .inForce⟩, ⟨"def:Medical Advisor", .inForce⟩, ⟨"18", .inForce⟩, ⟨"def:medical board", .inForce⟩, ⟨"19", .inForce⟩, ⟨"def:medical practitioner", .inForce⟩, ⟨"20", .inForce⟩, ⟨"def:Member", .inForce⟩, ⟨"21", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"22", .inForce⟩, ⟨"def:registered Trade Union", .inForce⟩, ⟨"23", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"24", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"25", .inForce⟩, ⟨"def:secured person", .inForce⟩, ⟨"25A", .inForce⟩, ⟨"def:Self-Assessment Scheme", .inForce⟩, ⟨"26", .inForce⟩, ⟨"def:sickness", .inForce⟩, ⟨"27", .inForce⟩, ⟨"def:Social Security Area", .inForce⟩, ⟨"28", .inForce⟩, ⟨"def:Social Security Court", .inForce⟩, ⟨"29", .inForce⟩, ⟨"30", .inForce⟩, ⟨"def:wages", .inForce⟩, ⟨"30/a", .inForce⟩, ⟨"30/b", .inForce⟩, ⟨"30/c", .inForce⟩, ⟨"30/d", .inForce⟩, ⟨"31", .inForce⟩, ⟨"def:week", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .inForce⟩, ⟨"4", .omitted⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "20A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/c/i", .inForce⟩, ⟨"3/c/ii", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩]
def instr_736_sections_1 : List Section :=
  [⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .omitted⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "54A", .inForce, []⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "55A", .inForce, []⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "64", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, []⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .omitted⟩]⟩,
   ⟨"body", "68", .inForce, []⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, []⟩,
   ⟨"body", "74", .inForce, []⟩,
   ⟨"body", "75", .inForce, []⟩,
   ⟨"body", "76", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, []⟩,
   ⟨"body", "78", .inForce, []⟩,
   ⟨"body", "79", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/xiv", .inForce⟩, ⟨"2/xv", .inForce⟩, ⟨"2/xvi", .inForce⟩, ⟨"2/xvii", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .omitted⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/xiv", .inForce⟩, ⟨"2/xv", .inForce⟩, ⟨"2/xvi", .inForce⟩, ⟨"2/xvii", .inForce⟩, ⟨"2/xviii", .inForce⟩, ⟨"2/xix", .inForce⟩, ⟨"2/xx", .inForce⟩, ⟨"2/xxi", .inForce⟩, ⟨"2/xxii", .inForce⟩, ⟨"2/xxiii", .inForce⟩, ⟨"2/xxiv", .inForce⟩, ⟨"2/xxv", .inForce⟩, ⟨"2/xxvi", .inForce⟩, ⟨"2/xxvii", .inForce⟩, ⟨"2/xxviii", .inForce⟩, ⟨"2/xxix", .inForce⟩]⟩,
   ⟨"body", "81", .inForce, []⟩,
   ⟨"body", "82", .inForce, []⟩]
def instr_736_sections : List Section :=
  instr_736_sections_0 ++ (instr_736_sections_1)
def instr_736_defs : List String :=
  ["appointed day", "Chairman", "Commissioner", "confinement", "contribution", "dependent", "disablement", "domestic servant", "employee", "employer", "employment injury", "establishment", "Fund", "Governing Body", "Government", "industry", "Institution", "Medical Advisor", "medical board", "medical practitioner", "Member", "prescribed", "registered Trade Union", "regulations", "rules", "secured person", "Self-Assessment Scheme", "sickness", "Social Security Area", "Social Security Court", "wages", "week"]
def instr_736_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:2", "3", "", 2, 3, "body"⟩, ⟨"body:2", "15", "", 14, 0, "body"⟩, ⟨"body:2", "17", "", 16, 2, "body"⟩, ⟨"body:2", "60", "", 63, 5, "body"⟩, ⟨"body:5", "5", "1/c", 4, 3, "body"⟩, ⟨"body:5", "5", "1/d", 4, 4, "body"⟩, ⟨"body:5", "5", "1", 4, 0, "body"⟩, ⟨"body:9", "5", "", 4, 9, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:22", "21", "", 21, 0, "body"⟩, ⟨"body:22", "20A", "", 20, 3, "body"⟩, ⟨"body:22", "22", "1", 22, 0, "body"⟩, ⟨"body:22", "22", "1", 22, 0, "body"⟩, ⟨"body:23", "20", "1", 19, 0, "body"⟩, ⟨"body:23", "23", "1", 23, 0, "body"⟩, ⟨"body:29", "28", "4", 28, 3, "body"⟩, ⟨"body:31", "28", "4", 28, 3, "body"⟩, ⟨"body:31", "70", "", 73, 4, "body"⟩, ⟨"body:31", "70", "3", 73, 2, "body"⟩, ⟨"body:31", "31", "1/b", 31, 2, "body"⟩, ⟨"body:31", "31", "5", 31, 7, "body"⟩, ⟨"body:38", "36", "", 36, 0, "body"⟩, ⟨"body:42", "42", "1", 43, 0, "body"⟩, ⟨"body:44", "45", "", 46, 7, "body"⟩, ⟨"body:51", "35", "", 35, 5, "body"⟩, ⟨"body:51", "36", "", 36, 0, "body"⟩, ⟨"body:51", "39", "", 40, 0, "body"⟩, ⟨"body:54A", "35", "", 35, 5, "body"⟩, ⟨"body:54A", "36", "", 36, 0, "body"⟩, ⟨"body:54A", "37", "", 37, 3, "body"⟩, ⟨"body:54A", "39", "", 40, 0, "body"⟩, ⟨"body:54A", "40", "", 41, 3, "body"⟩, ⟨"body:54A", "41", "", 42, 2, "body"⟩, ⟨"body:54A", "42", "", 43, 12, "body"⟩, ⟨"body:54A", "43", "", 44, 0, "body"⟩, ⟨"body:55A", "45", "", 46, 7, "body"⟩, ⟨"body:56", "17", "", 16, 2, "body"⟩, ⟨"body:58", "57", "", 60, 6, "body"⟩, ⟨"body:59", "57", "", 60, 6, "body"⟩, ⟨"body:59", "58", "", 61, 1, "body"⟩, ⟨"body:61", "57", "", 60, 6, "body"⟩, ⟨"body:61", "58", "", 61, 1, "body"⟩, ⟨"body:61", "61", "2", 64, 1, "body"⟩, ⟨"body:61", "61", "2", 64, 1, "body"⟩, ⟨"body:66", "23", "", 23, 3, "body"⟩, ⟨"body:66", "70", "", 73, 4, "body"⟩, ⟨"body:70", "1", "3", 0, 2, "body"⟩, ⟨"body:70", "26", "", 26, 0, "body"⟩, ⟨"body:70", "20", "", 19, 10, "body"⟩, ⟨"body:70", "70", "1", 73, 0, "body"⟩, ⟨"body:71", "2", "8/f", 1, 23, "body"⟩, ⟨"body:71", "2", "8/f", 1, 23, "body"⟩, ⟨"body:72", "72", "1", 75, 0, "body"⟩, ⟨"body:76", "76", "1", 79, 0, "body"⟩, ⟨"body:79", "23", "", 23, 3, "body"⟩, ⟨"body:79", "26", "", 26, 0, "body"⟩, ⟨"body:80", "17", "", 16, 2, "body"⟩, ⟨"body:80", "35", "", 35, 5, "body"⟩, ⟨"body:80", "36", "", 36, 0, "body"⟩, ⟨"body:80", "39", "", 40, 0, "body"⟩, ⟨"body:80", "22", "", 22, 8, "body"⟩]
def instr_736_externalRefs : List (String × String × Nat) :=
  [("body:2", "Trade Unions Act, 1926", 962), ("body:2", "Industrial Disputes Ordinance, 1959", 962), ("body:2", "ORD-XXXIX-1961", 927), ("body:50", "ACT-II-1899", 26), ("body:62", "ACT-V-1898", 164), ("body:64", "ACT-IX-1908", 106), ("body:64", "ACT-IX-1908", 106), ("body:75", "ACT-XLV-1860", 399), ("body:81", "ACT-VIII-1923", 244), ("body:81", "ACT-XXIV-1938", 533), ("body:81", "ACT-XIX-1941", 363), ("body:81", "ORD-XXXII-1958", 914), ("body:82", "ORD-XXII-1962", 866)]
def instr_736_defRefs : List (String × String × Nat) :=
  []
def instr_736 : Instr :=
  { code := "ORD-X-1965",
    title := "Provincial Employees' Social Security Ordinance, 1965",
    year := 1965,
    sections := instr_736_sections,
    defs := instr_736_defs,
    internalRefs := instr_736_internalRefs,
    externalRefs := instr_736_externalRefs,
    defRefs := instr_736_defRefs }
theorem instr_736_missing_sec : internalMissingSectionFaults instr_736 = [] := by decide +kernel
theorem instr_736_omitted_sec : internalOmittedSectionFaults instr_736 = [] := by decide +kernel
theorem instr_736_missing_sub : internalMissingSubFaults instr_736 = [] := by decide +kernel
theorem instr_736_omitted_sub : internalOmittedSubFaults instr_736 = [] := by decide +kernel
theorem instr_736_external : externalFaults statuteIndex statuteIndexTree instr_736 = [("body:2", "Trade Unions Act, 1926"), ("body:2", "Industrial Disputes Ordinance, 1959")] := by decide +kernel
theorem instr_736_defrefs : defRefFaults instr_736 = [] := by decide +kernel
theorem instr_736_dup_secs : duplicateSectionKeys instr_736 = [] := by decide +kernel
def instr_736_dup_subs_expected_0 : List (String × String) := []
theorem instr_736_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_736_sections_0, [], [], [], []⟩ = instr_736_dup_subs_expected_0 := by decide +kernel
def instr_736_dup_subs_expected_1 : List (String × String) := []
theorem instr_736_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_736_sections_1, [], [], [], []⟩ = instr_736_dup_subs_expected_1 := by decide +kernel
theorem instr_736_dup_subs : duplicateSubPaths instr_736 = instr_736_dup_subs_expected_0 ++ (instr_736_dup_subs_expected_1) := ((splitDupSub instr_736_sections_0 (instr_736_sections_1)).trans (appEq instr_736_dup_subs_0 instr_736_dup_subs_1))
theorem instr_736_body_gaps : bodySectionGaps instr_736 = [] := by decide +kernel

-- ORD-XXXVIII-1962: Provincial Industrial Development Corporation (West Pakistan) Ordinance, 1962
def instr_737_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Corporation", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Director", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Minerals", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/prov", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11/prov", .inForce⟩]⟩,
   ⟨"body", "15A", .omitted, []⟩,
   ⟨"body", "15B", .inForce, []⟩,
   ⟨"body", "15C", .omitted, []⟩,
   ⟨"body", "15D", .omitted, []⟩,
   ⟨"body", "15E", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "15F", .omitted, []⟩,
   ⟨"body", "15G", .omitted, []⟩,
   ⟨"body", "15H", .omitted, []⟩,
   ⟨"body", "15I", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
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
   ⟨"sch1", "14", .inForce, []⟩]
def instr_737_defs : List String :=
  ["Board", "Chairman", "Corporation", "Director", "Government", "Minerals", "prescribed", "regulations", "rules"]
def instr_737_internalRefs : List InternalRef :=
  [⟨"body:2", "3", "", 2, 4, "body"⟩, ⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:5", "6", "", 5, 9, "body"⟩, ⟨"body:6", "15", "5", 15, 10, "body"⟩, ⟨"body:6", "9", "", 8, 12, "body"⟩, ⟨"body:6", "6", "3", 5, 8, "body"⟩, ⟨"body:6", "6", "2/a", 5, 2, "body"⟩, ⟨"body:6", "6", "2/c", 5, 4, "body"⟩, ⟨"body:6", "6", "1", 5, 0, "body"⟩, ⟨"body:7", "5", "1", 4, 0, "body"⟩, ⟨"body:8", "6", "", 5, 9, "body"⟩, ⟨"body:8", "7", "", 6, 2, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:10", "10", "3", 9, 2, "body"⟩, ⟨"body:10", "10", "4", 9, 4, "body"⟩, ⟨"body:10", "10", "2", 9, 1, "body"⟩, ⟨"body:10", "10", "3", 9, 2, "body"⟩, ⟨"body:13", "13", "2", 12, 1, "body"⟩, ⟨"body:13A", "13A", "1", 13, 0, "body"⟩, ⟨"body:15", "15", "2/a", 15, 2, "body"⟩, ⟨"body:15", "15", "1", 15, 0, "body"⟩, ⟨"body:15", "15", "2", 15, 1, "body"⟩, ⟨"body:15", "15", "1", 15, 0, "body"⟩, ⟨"body:15", "15", "2/a", 15, 2, "body"⟩, ⟨"body:15", "15", "2/b", 15, 3, "body"⟩, ⟨"body:15", "15", "3", 15, 6, "body"⟩, ⟨"body:15", "15", "9", 15, 15, "body"⟩, ⟨"body:15", "15", "9", 15, 15, "body"⟩, ⟨"body:15E", "15", "", 15, 20, "body"⟩, ⟨"body:17", "17", "1", 26, 0, "body"⟩, ⟨"body:19", "5", "2", 4, 1, "body"⟩, ⟨"body:19", "19", "3", 28, 2, "body"⟩, ⟨"body:19", "19", "3", 28, 2, "body"⟩, ⟨"body:20", "20", "1", 29, 0, "body"⟩, ⟨"body:21A", "18", "", 27, 0, "body"⟩, ⟨"body:21A", "19", "", 28, 6, "body"⟩, ⟨"body:21A", "21A", "1", 31, 0, "body"⟩, ⟨"body:24", "15", "11", 15, 18, "body"⟩]
def instr_737_externalRefs : List (String × String × Nat) :=
  [("body:10", "Industrial Corporations (Dissolution) Ordinance, 1962", 962), ("body:10", "Industrial Corporations (Dissolution) Ordinance, 1962", 962), ("body:10", "Industrial Corporations (Dissolution) Ordinance, 1962", 962), ("body:15", "Industrial Corporations (Dissolution) Ordinance, 1962", 962), ("body:15", "Companies Act, 1913", 962), ("body:15", "Companies Act, 1913", 962), ("body:15I", "Books Evidence Act, 1891", 962), ("body:17", "ACT-II-1882", 23), ("body:19", "ORD-X-1961", 775), ("body:22", "ACT-XLV-1860", 399)]
def instr_737_defRefs : List (String × String × Nat) :=
  []
def instr_737 : Instr :=
  { code := "ORD-XXXVIII-1962",
    title := "Provincial Industrial Development Corporation (West Pakistan) Ordinance, 1962",
    year := 1962,
    sections := instr_737_sections,
    defs := instr_737_defs,
    internalRefs := instr_737_internalRefs,
    externalRefs := instr_737_externalRefs,
    defRefs := instr_737_defRefs }
theorem instr_737_missing_sec : internalMissingSectionFaults instr_737 = [] := by decide +kernel
theorem instr_737_omitted_sec : internalOmittedSectionFaults instr_737 = [] := by decide +kernel
theorem instr_737_missing_sub : internalMissingSubFaults instr_737 = [] := by decide +kernel
theorem instr_737_omitted_sub : internalOmittedSubFaults instr_737 = [] := by decide +kernel
theorem instr_737_external : externalFaults statuteIndex statuteIndexTree instr_737 = [("body:10", "Industrial Corporations (Dissolution) Ordinance, 1962"), ("body:10", "Industrial Corporations (Dissolution) Ordinance, 1962"), ("body:10", "Industrial Corporations (Dissolution) Ordinance, 1962"), ("body:15", "Industrial Corporations (Dissolution) Ordinance, 1962"), ("body:15", "Companies Act, 1913"), ("body:15", "Companies Act, 1913"), ("body:15I", "Books Evidence Act, 1891")] := by decide +kernel
theorem instr_737_defrefs : defRefFaults instr_737 = [] := by decide +kernel
theorem instr_737_dup_secs : duplicateSectionKeys instr_737 = [] := by decide +kernel
theorem instr_737_dup_subs : duplicateSubPaths instr_737 = [] := by decide +kernel
theorem instr_737_body_gaps : bodySectionGaps instr_737 = [] := by decide +kernel

-- ACT-V-1920: Provincial Insolvency Act, 1920
def instr_738_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:creditor", .inForce⟩, ⟨"def:debt", .inForce⟩, ⟨"def:debtor", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:District Court", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:property", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:secured creditor", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:transfer of property", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/e/i", .inForce⟩, ⟨"1/e/ii", .inForce⟩, ⟨"1/e/iii", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/f/i", .inForce⟩, ⟨"1/f/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "54A", .inForce, []⟩,
   ⟨"body", "55", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, []⟩]
def instr_738_sections_1 : List Section :=
  [⟨"body", "59", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "59A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, []⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "67A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, []⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, []⟩,
   ⟨"body", "77", .inForce, []⟩,
   ⟨"body", "78", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "79", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, [⟨"1", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "81", .inForce, []⟩,
   ⟨"body", "82", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "27", .inForce, []⟩,
   ⟨"sch2", "26", .inForce, []⟩,
   ⟨"sch2", "28", .inForce, []⟩,
   ⟨"sch2", "34", .inForce, []⟩,
   ⟨"sch2", "39", .inForce, []⟩,
   ⟨"sch2", "42", .inForce, []⟩,
   ⟨"sch2", "66", .inForce, []⟩]
def instr_738_sections : List Section :=
  instr_738_sections_0 ++ (instr_738_sections_1)
def instr_738_defs : List String :=
  ["creditor", "debt", "debtor", "District Court", "prescribed", "property", "secured creditor", "transfer of property"]
def instr_738_internalRefs : List InternalRef :=
  [⟨"body:4", "4", "1", 3, 0, "body"⟩, ⟨"body:13", "13", "1/b", 12, 2, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:19", "19", "1", 18, 0, "body"⟩, ⟨"body:21", "21", "2", 20, 1, "body"⟩, ⟨"body:21", "21", "3", 20, 2, "body"⟩, ⟨"body:26", "25", "1", 24, 0, "body"⟩, ⟨"body:28", "28", "2", 27, 1, "body"⟩, ⟨"body:28", "28", "2", 27, 1, "body"⟩, ⟨"body:34", "34", "1", 33, 0, "body"⟩, ⟨"body:35", "10", "2", 9, 4, "body"⟩, ⟨"body:39", "37", "", 36, 2, "body"⟩, ⟨"body:42", "41", "", 41, 5, "body"⟩, ⟨"body:43", "37", "", 36, 2, "body"⟩, ⟨"body:43", "43", "1", 43, 0, "body"⟩, ⟨"body:44", "44", "1", 44, 0, "body"⟩, ⟨"body:54A", "53", "", 53, 0, "body"⟩, ⟨"body:54A", "54", "", 54, 2, "body"⟩, ⟨"body:56", "20", "", 19, 0, "body"⟩, ⟨"body:57", "56", "2/b", 57, 3, "body"⟩, ⟨"body:61", "61", "1", 63, 0, "body"⟩, ⟨"body:61", "61", "1", 63, 0, "body"⟩, ⟨"body:62", "62", "1", 64, 0, "body"⟩, ⟨"body:69", "22", "", 21, 0, "body"⟩, ⟨"body:70", "69", "", 72, 8, "body"⟩, ⟨"body:71", "69", "", 72, 8, "body"⟩, ⟨"body:72", "72", "1", 75, 0, "body"⟩, ⟨"body:73", "35", "", 34, 0, "body"⟩, ⟨"body:74", "33", "", 32, 4, "body"⟩, ⟨"body:75", "4", "", 3, 3, "body"⟩, ⟨"body:78", "28", "2", 27, 1, "body"⟩, ⟨"body:80", "68", "", 71, 1, "body"⟩]
def instr_738_externalRefs : List (String × String × Nat) :=
  [("body:2", "ACT-V-1908", 165), ("body:12", "ACT-V-1908", 165), ("body:13", "ACT-V-1908", 165), ("body:18", "ACT-V-1908", 165), ("body:20", "ACT-V-1908", 165), ("body:21", "ACT-V-1908", 165), ("body:28", "ACT-V-1908", 165), ("body:60", "ACT-V-1908", 165), ("body:70", "ACT-V-1898", 164), ("body:75", "ACT-V-1908", 165), ("body:78", "ACT-IX-1908", 106), ("body:78", "ACT-IX-1908", 106), ("body:82", "ACT-XVII-1879", 446), ("body:83", "Code of Civil Procedure, 1877", 962), ("body:83", "ACT-V-1908", 165)]
def instr_738_defRefs : List (String × String × Nat) :=
  []
def instr_738 : Instr :=
  { code := "ACT-V-1920",
    title := "Provincial Insolvency Act, 1920",
    year := 1920,
    sections := instr_738_sections,
    defs := instr_738_defs,
    internalRefs := instr_738_internalRefs,
    externalRefs := instr_738_externalRefs,
    defRefs := instr_738_defRefs }
theorem instr_738_missing_sec : internalMissingSectionFaults instr_738 = [] := by decide +kernel
theorem instr_738_omitted_sec : internalOmittedSectionFaults instr_738 = [] := by decide +kernel
theorem instr_738_missing_sub : internalMissingSubFaults instr_738 = [] := by decide +kernel
theorem instr_738_omitted_sub : internalOmittedSubFaults instr_738 = [] := by decide +kernel
theorem instr_738_external : externalFaults statuteIndex statuteIndexTree instr_738 = [("body:83", "Code of Civil Procedure, 1877")] := by decide +kernel
theorem instr_738_defrefs : defRefFaults instr_738 = [] := by decide +kernel
theorem instr_738_dup_secs : duplicateSectionKeys instr_738 = ["body:38"] := by decide +kernel
def instr_738_dup_subs_expected_0 : List (String × String) := []
theorem instr_738_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_738_sections_0, [], [], [], []⟩ = instr_738_dup_subs_expected_0 := by decide +kernel
def instr_738_dup_subs_expected_1 : List (String × String) := []
theorem instr_738_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_738_sections_1, [], [], [], []⟩ = instr_738_dup_subs_expected_1 := by decide +kernel
theorem instr_738_dup_subs : duplicateSubPaths instr_738 = instr_738_dup_subs_expected_0 ++ (instr_738_dup_subs_expected_1) := ((splitDupSub instr_738_sections_0 (instr_738_sections_1)).trans (appEq instr_738_dup_subs_0 instr_738_dup_subs_1))
theorem instr_738_body_gaps : bodySectionGaps instr_738 = [] := by decide +kernel

end PkLaw.Gen
