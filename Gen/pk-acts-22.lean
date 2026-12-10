-- shard-weight: 31325 heavy=true
-- Generated shard pk-acts-22 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ORD-LII-2001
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

-- ORD-LII-2001: Pakistan Merchant Shipping Ordinance, 2001
def instr_638_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/c/i", .inForce⟩, ⟨"3/c/ii", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:apprentice", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:bareboat or demise charter", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:cargo ship", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:coasts", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:coasting ship", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:coasting trade", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:collision regulations", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:company", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:Customs collector", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:distressed seaman", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"def:fishing vessel", .inForce⟩, ⟨"14", .inForce⟩, ⟨"def:foreign-going ship", .inForce⟩, ⟨"15", .inForce⟩, ⟨"def:free board", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"17/a", .inForce⟩, ⟨"17/b", .inForce⟩, ⟨"17/c", .inForce⟩, ⟨"18", .inForce⟩, ⟨"def:home-trade passenger ship", .inForce⟩, ⟨"19", .inForce⟩, ⟨"def:Load Line Convention", .inForce⟩, ⟨"20", .inForce⟩, ⟨"def:Maritime Board", .inForce⟩, ⟨"21", .inForce⟩, ⟨"def:master", .inForce⟩, ⟨"22", .inForce⟩, ⟨"def:nakhuda", .inForce⟩, ⟨"23", .inForce⟩, ⟨"24", .inForce⟩, ⟨"def:nuclear ship", .inForce⟩, ⟨"25", .inForce⟩, ⟨"def:owner", .inForce⟩, ⟨"25/a", .inForce⟩, ⟨"25/b", .inForce⟩, ⟨"25/c", .inForce⟩, ⟨"25/d", .inForce⟩, ⟨"26", .inForce⟩, ⟨"def:Pakistan consular officer", .inForce⟩, ⟨"26/a", .inForce⟩, ⟨"26/b", .inForce⟩, ⟨"27", .inForce⟩, ⟨"def:Pakistani ship", .inForce⟩, ⟨"28", .inForce⟩, ⟨"def:passenger", .inForce⟩, ⟨"28/a", .inForce⟩, ⟨"28/b", .inForce⟩, ⟨"28/c", .inForce⟩, ⟨"29", .inForce⟩, ⟨"def:passenger ship", .inForce⟩, ⟨"30", .inForce⟩, ⟨"def:pilgrim", .inForce⟩, ⟨"31", .inForce⟩, ⟨"def:pilgrim of the lowest class", .inForce⟩, ⟨"32", .inForce⟩, ⟨"def:pilgrim ship", .inForce⟩, ⟨"32/prov", .inForce⟩, ⟨"33", .inForce⟩, ⟨"34", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"35", .inForce⟩, ⟨"36", .inForce⟩, ⟨"def:radio installation", .inForce⟩, ⟨"37", .inForce⟩, ⟨"def:ratification", .inForce⟩, ⟨"38", .inForce⟩, ⟨"def:sailing vessel", .inForce⟩, ⟨"38/a", .inForce⟩, ⟨"38/b", .inForce⟩, ⟨"39", .inForce⟩, ⟨"def:safety Convention", .inForce⟩, ⟨"40", .inForce⟩, ⟨"def:safety convention certificate", .inForce⟩, ⟨"40/i", .inForce⟩, ⟨"40/ii", .inForce⟩, ⟨"40/iii", .inForce⟩, ⟨"40/iv", .inForce⟩, ⟨"40/v", .inForce⟩, ⟨"40/vi", .inForce⟩, ⟨"40/vii", .inForce⟩, ⟨"40/viii", .inForce⟩, ⟨"40/ix", .inForce⟩, ⟨"40/x", .inForce⟩, ⟨"41", .inForce⟩, ⟨"def:surveyor", .inForce⟩, ⟨"42", .inForce⟩, ⟨"def:salvage", .inForce⟩, ⟨"43", .inForce⟩, ⟨"def:salvor", .inForce⟩, ⟨"44", .inForce⟩, ⟨"45", .inForce⟩, ⟨"def:Seaman", .inForce⟩, ⟨"46", .inForce⟩, ⟨"47", .inForce⟩, ⟨"def:ship", .inForce⟩, ⟨"48", .inForce⟩, ⟨"def:skipper", .inForce⟩, ⟨"49", .inForce⟩, ⟨"def:special trade", .inForce⟩, ⟨"50", .inForce⟩, ⟨"def:Special Trade Agreement", .inForce⟩, ⟨"51", .inForce⟩, ⟨"def:special trade passenger", .inForce⟩, ⟨"52", .inForce⟩, ⟨"def:special trade passenger ship", .inForce⟩, ⟨"53", .inForce⟩, ⟨"def:tidal water", .inForce⟩, ⟨"54", .inForce⟩, ⟨"def:valid international load line certificate", .inForce⟩, ⟨"55", .inForce⟩, ⟨"def:valid safety convention certificate", .inForce⟩, ⟨"56", .inForce⟩, ⟨"def:vessel", .inForce⟩, ⟨"57", .inForce⟩, ⟨"58", .inForce⟩, ⟨"59", .inForce⟩, ⟨"def:wreck", .inForce⟩, ⟨"59/a", .inForce⟩, ⟨"59/b", .inForce⟩, ⟨"59/c", .inForce⟩, ⟨"59/d", .inForce⟩, ⟨"59/e", .inForce⟩, ⟨"60", .inForce⟩, ⟨"def:young person", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩]
def instr_638_sections_1 : List Section :=
  [⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, []⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, []⟩,
   ⟨"body", "69", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, []⟩,
   ⟨"body", "72", .inForce, []⟩,
   ⟨"body", "73", .inForce, []⟩,
   ⟨"body", "74", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, []⟩,
   ⟨"body", "76", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, []⟩,
   ⟨"body", "78", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "79", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "79A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, []⟩,
   ⟨"body", "81", .inForce, []⟩,
   ⟨"body", "82", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, []⟩,
   ⟨"body", "84", .inForce, []⟩,
   ⟨"body", "85", .inForce, []⟩,
   ⟨"body", "86", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "87", .inForce, []⟩,
   ⟨"body", "88", .inForce, []⟩,
   ⟨"body", "89", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩]⟩,
   ⟨"body", "90", .inForce, []⟩,
   ⟨"body", "91", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "92", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "93", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "94", .inForce, []⟩,
   ⟨"body", "95", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "96", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "97", .inForce, []⟩,
   ⟨"body", "98", .inForce, []⟩,
   ⟨"body", "99", .inForce, []⟩,
   ⟨"body", "100", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "101", .inForce, []⟩,
   ⟨"body", "102", .inForce, []⟩,
   ⟨"body", "103", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "104", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "105", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "106", .inForce, []⟩,
   ⟨"body", "107", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "108", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "109", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_638_sections_2 : List Section :=
  [⟨"body", "110", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "111", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "112", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "113", .inForce, []⟩,
   ⟨"body", "114", .inForce, []⟩,
   ⟨"body", "115", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "116", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "117", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "118", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "119", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "120", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "121", .inForce, []⟩,
   ⟨"body", "122", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "123", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "124", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "125", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "126", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "127", .inForce, []⟩,
   ⟨"body", "128", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "129", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "130", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "131", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "132", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "133", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "134", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "135", .inForce, []⟩,
   ⟨"body", "136", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "137", .inForce, []⟩,
   ⟨"body", "138", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "139", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "140", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "141", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "142", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "143", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "144", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "145", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "146", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "147", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "148", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "149", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "150", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "151", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "152", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "153", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "154", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "155", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "156", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "157", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "158", .inForce, []⟩,
   ⟨"body", "159", .inForce, []⟩,
   ⟨"body", "160", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "161", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "162", .inForce, []⟩,
   ⟨"body", "163", .inForce, []⟩]
def instr_638_sections_3 : List Section :=
  [⟨"body", "164", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "165", .inForce, []⟩,
   ⟨"body", "166", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "167", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "168", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "169", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "170", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "171", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "172", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "173", .inForce, []⟩,
   ⟨"body", "174", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "175", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "176", .inForce, []⟩,
   ⟨"body", "177", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "178", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "179", .inForce, []⟩,
   ⟨"body", "180", .inForce, []⟩,
   ⟨"body", "181", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "182", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "183", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "184", .inForce, []⟩,
   ⟨"body", "185", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "186", .inForce, []⟩,
   ⟨"body", "187", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "188", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "189", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "190", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "191", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "192", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "193", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "194", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "195", .inForce, []⟩,
   ⟨"body", "196", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "197", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "198", .inForce, []⟩,
   ⟨"body", "199", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:officer", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "200", .inForce, []⟩,
   ⟨"body", "201", .inForce, []⟩,
   ⟨"body", "202", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "203", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "204", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "205", .inForce, []⟩,
   ⟨"body", "206", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "207", .inForce, []⟩,
   ⟨"body", "208", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩]⟩,
   ⟨"body", "209", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "210", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "211", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "212", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "213", .inForce, []⟩,
   ⟨"body", "214", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "215", .inForce, []⟩,
   ⟨"body", "216", .inForce, []⟩,
   ⟨"body", "217", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "218", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "219", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "220", .inForce, []⟩,
   ⟨"body", "221", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "222", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:proceeding", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:Shipping Master", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "223", .inForce, []⟩,
   ⟨"body", "224", .inForce, []⟩,
   ⟨"body", "225", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_638_sections_4 : List Section :=
  [⟨"body", "226", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "227", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "228", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "229", .inForce, []⟩,
   ⟨"body", "230", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "231", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "232", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "233", .inForce, []⟩,
   ⟨"body", "234", .inForce, []⟩,
   ⟨"body", "235", .inForce, []⟩,
   ⟨"body", "236", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "237", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "238", .inForce, []⟩,
   ⟨"body", "239", .inForce, []⟩,
   ⟨"body", "240", .inForce, []⟩,
   ⟨"body", "241", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "242", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "243", .inForce, []⟩,
   ⟨"body", "244", .inForce, []⟩,
   ⟨"body", "245", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "246", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "247", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "248", .inForce, []⟩,
   ⟨"body", "249", .inForce, []⟩,
   ⟨"body", "250", .inForce, []⟩,
   ⟨"body", "251", .inForce, []⟩,
   ⟨"body", "252", .inForce, []⟩,
   ⟨"body", "253", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "254", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "255", .inForce, []⟩,
   ⟨"body", "256", .inForce, []⟩,
   ⟨"body", "257", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "258", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "259", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "260", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "261", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "262", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "263", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "264", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "265", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "266", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "267", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "268", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "269", .inForce, []⟩,
   ⟨"body", "270", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "271", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "272", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "273", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "274", .inForce, []⟩,
   ⟨"body", "275", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "276", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "277", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "278", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩]⟩,
   ⟨"body", "279", .inForce, []⟩,
   ⟨"body", "280", .inForce, [⟨"prov", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "281", .inForce, [⟨"1", .inForce⟩, ⟨"3", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "282", .inForce, []⟩,
   ⟨"body", "283", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "284", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "285", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "286", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "287", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "288", .inForce, []⟩,
   ⟨"body", "289", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "290", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "291", .inForce, []⟩,
   ⟨"body", "292", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "293", .inForce, []⟩,
   ⟨"body", "294", .inForce, []⟩]
def instr_638_sections_5 : List Section :=
  [⟨"body", "295", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "296", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "297", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "298", .inForce, []⟩,
   ⟨"body", "299", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩, ⟨"2/x", .inForce⟩]⟩,
   ⟨"body", "300", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "301", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "302", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "303", .inForce, []⟩,
   ⟨"body", "304", .inForce, []⟩,
   ⟨"body", "305", .inForce, []⟩,
   ⟨"body", "306", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "307", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "308", .inForce, []⟩,
   ⟨"body", "309", .inForce, []⟩,
   ⟨"body", "310", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "311", .inForce, []⟩,
   ⟨"body", "312", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "313", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "314", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "315", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "316", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "317", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "318", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "319", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "320", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩]⟩,
   ⟨"body", "321", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "322", .inForce, []⟩,
   ⟨"body", "323", .inForce, []⟩,
   ⟨"body", "324", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "325", .inForce, []⟩,
   ⟨"body", "326", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩, ⟨"2/t", .inForce⟩, ⟨"2/u", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/w", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/y", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "327", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "328", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "329", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "330", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "331", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"2/q", .inForce⟩, ⟨"2/r", .inForce⟩, ⟨"2/s", .inForce⟩]⟩,
   ⟨"body", "332", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "333", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "334", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "335", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "336", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "337", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "338", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "339", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "340", .inForce, []⟩,
   ⟨"body", "341", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩]
def instr_638_sections_6 : List Section :=
  [⟨"body", "342", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "343", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "344", .inForce, []⟩,
   ⟨"body", "345", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "346", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "347", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "348", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "349", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "350", .inForce, []⟩,
   ⟨"body", "351", .inForce, []⟩,
   ⟨"body", "352", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "353", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "354", .inForce, []⟩,
   ⟨"body", "355", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "356", .inForce, []⟩,
   ⟨"body", "357", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "358", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "359", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩]⟩,
   ⟨"body", "360", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "361", .inForce, []⟩,
   ⟨"body", "362", .inForce, []⟩,
   ⟨"body", "363", .inForce, []⟩,
   ⟨"body", "364", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "365", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "366", .inForce, []⟩,
   ⟨"body", "367", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "368", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "369", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "370", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "371", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "372", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "373", .inForce, []⟩,
   ⟨"body", "374", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "375", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "376", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "377", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩]⟩,
   ⟨"body", "378", .inForce, []⟩,
   ⟨"body", "379", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "380", .inForce, []⟩,
   ⟨"body", "381", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "382", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/expl", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩]⟩,
   ⟨"body", "383", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "384", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "385", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "386", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "387", .inForce, []⟩,
   ⟨"body", "388", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "389", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "390", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "391", .inForce, []⟩]
def instr_638_sections_7 : List Section :=
  [⟨"body", "392", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "393", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "394", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩]⟩,
   ⟨"body", "395", .inForce, []⟩,
   ⟨"body", "396", .inForce, []⟩,
   ⟨"body", "397", .inForce, []⟩,
   ⟨"body", "398", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "399", .inForce, []⟩,
   ⟨"body", "400", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩]⟩,
   ⟨"body", "401", .inForce, []⟩,
   ⟨"body", "402", .inForce, []⟩,
   ⟨"body", "403", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "404", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "405", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "406", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "407", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "408", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "409", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "410", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "411", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "412", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "413", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "414", .inForce, []⟩,
   ⟨"body", "415", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "416", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "417", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "418", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "419", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "420", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "421", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "422", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "423", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "424", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "425", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"xxxi", .inForce⟩]⟩,
   ⟨"body", "426", .inForce, []⟩,
   ⟨"body", "427", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "428", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "429", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "430", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "431", .inForce, []⟩,
   ⟨"body", "432", .inForce, []⟩,
   ⟨"body", "433", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "434", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "435", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "436", .inForce, []⟩,
   ⟨"body", "437", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "438", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "439", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "440", .inForce, []⟩,
   ⟨"body", "441", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "442", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "443", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "444", .inForce, []⟩,
   ⟨"body", "445", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_638_sections_8 : List Section :=
  [⟨"body", "446", .inForce, []⟩,
   ⟨"body", "447", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "448", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "449", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩]⟩,
   ⟨"body", "450", .inForce, []⟩,
   ⟨"body", "451", .inForce, []⟩,
   ⟨"body", "452", .inForce, [⟨"1", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "453", .inForce, []⟩,
   ⟨"body", "454", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "455", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "456", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "457", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "458", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "459", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "460", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "461", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "462", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "463", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "464", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "465", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "466", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "467", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "468", .inForce, []⟩,
   ⟨"body", "469", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩]⟩,
   ⟨"body", "470", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "471", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "472", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "473", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "474", .inForce, []⟩,
   ⟨"body", "475", .inForce, []⟩,
   ⟨"body", "476", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "477", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "478", .inForce, []⟩,
   ⟨"body", "479", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "480", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "481", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "482", .inForce, []⟩,
   ⟨"body", "483", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "484", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "485", .inForce, []⟩,
   ⟨"body", "486", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "487", .inForce, []⟩,
   ⟨"body", "488", .inForce, []⟩,
   ⟨"body", "489", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩]⟩,
   ⟨"body", "490", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "491", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩]⟩,
   ⟨"body", "492", .inForce, []⟩]
def instr_638_sections_9 : List Section :=
  [⟨"body", "493", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "494", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "495", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "496", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "497", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "498", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "499", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "500", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "501", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "502", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "503", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "504", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "505", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "506", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "507", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "508", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "509", .inForce, []⟩,
   ⟨"body", "510", .inForce, []⟩,
   ⟨"body", "511", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "512", .inForce, []⟩,
   ⟨"body", "513", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "514", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "515", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "516", .inForce, []⟩,
   ⟨"body", "517", .inForce, []⟩,
   ⟨"body", "518", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "519", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "520", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "521", .inForce, []⟩,
   ⟨"body", "522", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "523", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "524", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "525", .inForce, []⟩,
   ⟨"body", "526", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "527", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "528", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩]⟩,
   ⟨"body", "529", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "530", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "531", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "532", .inForce, []⟩,
   ⟨"body", "533", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩,
   ⟨"body", "534", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "535", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "536", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "537", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩]⟩,
   ⟨"body", "538", .inForce, []⟩,
   ⟨"body", "539", .inForce, []⟩,
   ⟨"body", "540", .inForce, []⟩,
   ⟨"body", "541", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "542", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "543", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_638_sections_10 : List Section :=
  [⟨"body", "544", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "545", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "546", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "547", .inForce, []⟩,
   ⟨"body", "548", .inForce, []⟩,
   ⟨"body", "549", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "550", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "551", .inForce, []⟩,
   ⟨"body", "552", .inForce, [⟨"a", .inForce⟩, ⟨"def:chemical tanker", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:convention", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:convention country", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Director-General", .inForce⟩, ⟨"e", .inForce⟩, ⟨"e/i", .inForce⟩, ⟨"e/ii", .inForce⟩, ⟨"e/iii", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:existing ship", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:garbage", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:harmful substance", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:instantaneous rate of discharge of oil content", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:marine environment", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:nearest land", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:new ship", .inForce⟩, ⟨"l/i", .inForce⟩, ⟨"l/ii", .inForce⟩, ⟨"l/iii", .inForce⟩, ⟨"l/iv", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:oil", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:oily mixture", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:oil tanker", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:off-shore installation", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:sewage", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:ship", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:special area", .inForce⟩]⟩,
   ⟨"body", "553", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "554", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "555", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "556", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "557", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/c/iv", .inForce⟩, ⟨"1/c/v", .inForce⟩, ⟨"1/c/vi", .inForce⟩, ⟨"1/c/vii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "558", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩]⟩,
   ⟨"body", "559", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "560", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "561", .inForce, []⟩,
   ⟨"body", "562", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "563", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "564", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "565", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "566", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "567", .inForce, []⟩,
   ⟨"body", "568", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "569", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "570", .inForce, []⟩,
   ⟨"body", "571", .inForce, []⟩,
   ⟨"body", "572", .inForce, []⟩,
   ⟨"body", "573", .inForce, []⟩,
   ⟨"body", "574", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "575", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "576", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "577", .inForce, []⟩,
   ⟨"body", "578", .inForce, []⟩,
   ⟨"body", "579", .inForce, []⟩,
   ⟨"body", "580", .inForce, []⟩,
   ⟨"body", "581", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "582", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "583", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "584", .inForce, []⟩,
   ⟨"body", "585", .inForce, []⟩,
   ⟨"body", "586", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "587", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "588", .inForce, []⟩,
   ⟨"body", "589", .inForce, []⟩,
   ⟨"body", "590", .inForce, []⟩,
   ⟨"body", "591", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "592", .inForce, []⟩,
   ⟨"body", "593", .inForce, []⟩,
   ⟨"body", "594", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩]
def instr_638_sections_11 : List Section :=
  [⟨"body", "595", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "596", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "597", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "598", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "599", .inForce, []⟩,
   ⟨"body", "600", .inForce, []⟩,
   ⟨"body", "601", .inForce, []⟩,
   ⟨"body", "602", .inForce, []⟩,
   ⟨"body", "603", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "604", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "605", .inForce, []⟩,
   ⟨"body", "606", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "607", .inForce, []⟩,
   ⟨"body", "608", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "609", .inForce, []⟩,
   ⟨"body", "610", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"sch1", "1", .inForce, []⟩,
   ⟨"sch1", "2", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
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
def instr_638_sections : List Section :=
  instr_638_sections_0 ++ (instr_638_sections_1 ++ (instr_638_sections_2 ++ (instr_638_sections_3 ++ (instr_638_sections_4 ++ (instr_638_sections_5 ++ (instr_638_sections_6 ++ (instr_638_sections_7 ++ (instr_638_sections_8 ++ (instr_638_sections_9 ++ (instr_638_sections_10 ++ (instr_638_sections_11)))))))))))
def instr_638_defs : List String :=
  ["apprentice", "bareboat or demise charter", "cargo ship", "coasts", "coasting ship", "coasting trade", "collision regulations", "company", "Customs collector", "distressed seaman", "fishing vessel", "foreign-going ship", "free board", "home-trade passenger ship", "Load Line Convention", "Maritime Board", "master", "nakhuda", "nuclear ship", "owner", "Pakistan consular officer", "Pakistani ship", "passenger", "passenger ship", "pilgrim", "pilgrim of the lowest class", "pilgrim ship", "prescribed", "radio installation", "ratification", "sailing vessel", "safety Convention", "safety convention certificate", "surveyor", "salvage", "salvor", "Seaman", "ship", "skipper", "special trade", "Special Trade Agreement", "special trade passenger", "special trade passenger ship", "tidal water", "valid international load line certificate", "valid safety convention certificate", "vessel", "wreck", "young person", "officer", "Court", "proceeding", "Shipping Master", "chemical tanker", "convention", "convention country", "Director-General", "existing ship", "garbage", "harmful substance", "instantaneous rate of discharge of oil content", "marine environment", "nearest land", "new ship", "oil", "oily mixture", "oil tanker", "off-shore installation", "sewage", "special area"]
def instr_638_internalRefs_0 : List InternalRef :=
  [⟨"body:2", "411", "", 411, 2, "body"⟩, ⟨"body:2", "481", "", 481, 7, "body"⟩, ⟨"body:2", "4", "", 3, 2, "body"⟩, ⟨"body:2", "2", "5", 1, 8, "body"⟩, ⟨"body:4", "3", "", 2, 4, "body"⟩, ⟨"body:7", "7", "1", 6, 0, "body"⟩, ⟨"body:9", "9", "1", 8, 0, "body"⟩, ⟨"body:10", "10", "1", 9, 0, "body"⟩, ⟨"body:12", "12", "1", 11, 0, "body"⟩, ⟨"body:12", "12", "2", 11, 1, "body"⟩, ⟨"body:13", "13", "1/a", 12, 1, "body"⟩, ⟨"body:13", "13", "1/b", 12, 2, "body"⟩, ⟨"body:13", "13", "1/c", 12, 3, "body"⟩, ⟨"body:13", "13", "1/d", 12, 4, "body"⟩, ⟨"body:26", "26", "1", 25, 0, "body"⟩, ⟨"body:65", "65", "1", 64, 0, "body"⟩, ⟨"body:67", "67", "1", 66, 0, "body"⟩, ⟨"body:76", "79", "", 78, 5, "body"⟩, ⟨"body:79", "79", "1", 78, 0, "body"⟩, ⟨"body:79", "79", "1", 78, 0, "body"⟩, ⟨"body:79", "79", "1", 78, 0, "body"⟩, ⟨"body:79A", "79", "2", 78, 1, "body"⟩, ⟨"body:82", "76", "", 75, 2, "body"⟩, ⟨"body:82", "77", "", 76, 0, "body"⟩, ⟨"body:82", "81", "", 81, 0, "body"⟩, ⟨"body:83", "82", "2", 82, 5, "body"⟩, ⟨"body:88", "86", "", 86, 3, "body"⟩, ⟨"body:89", "79", "1", 78, 0, "body"⟩, ⟨"body:89", "79", "2", 78, 1, "body"⟩, ⟨"body:89", "86", "", 86, 3, "body"⟩, ⟨"body:91", "91", "1", 91, 0, "body"⟩, ⟨"body:92", "100", "", 100, 4, "body"⟩, ⟨"body:93", "93", "1", 93, 0, "body"⟩, ⟨"body:93", "93", "1/f", 93, 6, "body"⟩, ⟨"body:93", "93", "1/g", 93, 7, "body"⟩, ⟨"body:93", "93", "1/h", 93, 8, "body"⟩, ⟨"body:93", "93", "1", 93, 0, "body"⟩, ⟨"body:95", "94", "", 94, 0, "body"⟩, ⟨"body:96", "105", "", 105, 5, "body"⟩, ⟨"body:101", "100", "", 100, 4, "body"⟩, ⟨"body:107", "108", "", 108, 4, "body"⟩, ⟨"body:107", "107", "1", 107, 0, "body"⟩, ⟨"body:108", "108", "1", 108, 0, "body"⟩, ⟨"body:111", "111", "2", 111, 1, "body"⟩, ⟨"body:111", "111", "3", 111, 5, "body"⟩, ⟨"body:111", "111", "1", 111, 0, "body"⟩, ⟨"body:112", "112", "2", 112, 1, "body"⟩, ⟨"body:112", "112", "1", 112, 0, "body"⟩, ⟨"body:112", "112", "1", 112, 0, "body"⟩, ⟨"body:112", "112", "1", 112, 0, "body"⟩, ⟨"body:112", "112", "1", 112, 0, "body"⟩, ⟨"body:112", "112", "1", 112, 0, "body"⟩, ⟨"body:113", "110", "", 110, 3, "body"⟩, ⟨"body:113", "111", "", 111, 7, "body"⟩, ⟨"body:113", "112", "", 112, 6, "body"⟩, ⟨"body:114", "110", "", 110, 3, "body"⟩, ⟨"body:114", "111", "", 111, 7, "body"⟩, ⟨"body:114", "112", "", 112, 6, "body"⟩, ⟨"body:114", "112", "4", 112, 5, "body"⟩, ⟨"body:115", "115", "1", 115, 0, "body"⟩, ⟨"body:115", "115", "1", 115, 0, "body"⟩, ⟨"body:115", "115", "2", 115, 1, "body"⟩, ⟨"body:116", "112", "", 112, 6, "body"⟩, ⟨"body:118", "119", "", 119, 2, "body"⟩, ⟨"body:118", "118", "1", 118, 0, "body"⟩, ⟨"body:118", "118", "1", 118, 0, "body"⟩, ⟨"body:118", "118", "2", 118, 1, "body"⟩, ⟨"body:120", "120", "1", 120, 0, "body"⟩, ⟨"body:122", "122", "1", 122, 0, "body"⟩, ⟨"body:122", "122", "2", 122, 1, "body"⟩, ⟨"body:123", "123", "1", 123, 0, "body"⟩, ⟨"body:125", "125", "1", 125, 0, "body"⟩, ⟨"body:126", "125", "", 125, 2, "body"⟩, ⟨"body:126", "125", "", 125, 2, "body"⟩, ⟨"body:126", "125", "", 125, 2, "body"⟩, ⟨"body:126", "125", "", 125, 2, "body"⟩, ⟨"body:127", "125", "", 125, 2, "body"⟩, ⟨"body:128", "128", "2", 128, 8, "body"⟩, ⟨"body:128", "128", "1/f", 128, 6, "body"⟩, ⟨"body:130", "125", "", 125, 2, "body"⟩, ⟨"body:130", "125", "", 125, 2, "body"⟩, ⟨"body:131", "131", "1", 131, 0, "body"⟩, ⟨"body:131", "131", "1", 131, 0, "body"⟩, ⟨"body:134", "134", "1", 134, 0, "body"⟩, ⟨"body:140", "128", "", 128, 11, "body"⟩, ⟨"body:141", "141", "1", 141, 0, "body"⟩, ⟨"body:141", "141", "2", 141, 1, "body"⟩, ⟨"body:142", "141", "1", 141, 0, "body"⟩, ⟨"body:142", "141", "1", 141, 0, "body"⟩, ⟨"body:142", "142", "1", 142, 0, "body"⟩, ⟨"body:144", "144", "1", 144, 0, "body"⟩, ⟨"body:145", "181", "2", 181, 1, "body"⟩, ⟨"body:145", "145", "1", 145, 0, "body"⟩, ⟨"body:146", "146", "1", 146, 0, "body"⟩, ⟨"body:147", "147", "1", 147, 0, "body"⟩, ⟨"body:148", "204", "", 204, 5, "body"⟩, ⟨"body:148", "148", "2", 148, 1, "body"⟩, ⟨"body:148", "148", "2/a", 148, 2, "body"⟩, ⟨"body:151", "149", "", 149, 5, "body"⟩, ⟨"body:151", "150", "", 150, 2, "body"⟩, ⟨"body:154", "154", "2", 154, 1, "body"⟩, ⟨"body:154", "154", "2", 154, 1, "body"⟩, ⟨"body:154", "154", "1", 154, 0, "body"⟩, ⟨"body:154", "154", "4", 154, 3, "body"⟩, ⟨"body:155", "155", "4", 155, 3, "body"⟩, ⟨"body:161", "161", "1/a/i", 161, 2, "body"⟩, ⟨"body:164", "164", "1/b", 164, 2, "body"⟩, ⟨"body:164", "164", "1/c", 164, 3, "body"⟩, ⟨"body:164", "164", "1/a", 164, 1, "body"⟩, ⟨"body:164", "164", "1/d", 164, 4, "body"⟩, ⟨"body:181", "181", "2", 181, 1, "body"⟩, ⟨"body:181", "181", "3", 181, 2, "body"⟩, ⟨"body:183", "183", "1", 183, 0, "body"⟩, ⟨"body:187", "197", "", 197, 8, "body"⟩, ⟨"body:187", "188", "", 188, 5, "body"⟩, ⟨"body:187", "187", "6", 187, 5, "body"⟩, ⟨"body:188", "156", "", 156, 7, "body"⟩, ⟨"body:192", "192", "1", 192, 0, "body"⟩, ⟨"body:193", "193", "1", 193, 0, "body"⟩, ⟨"body:193", "193", "2", 193, 1, "body"⟩, ⟨"body:193", "193", "3", 193, 2, "body"⟩, ⟨"body:194", "197", "", 197, 8, "body"⟩, ⟨"body:195", "194", "", 194, 10, "body"⟩, ⟨"body:196", "196", "1", 196, 0, "body"⟩, ⟨"body:199", "93", "", 93, 25, "body"⟩, ⟨"body:202", "334", "", 334, 7, "body"⟩, ⟨"body:202", "388", "", 388, 6, "body"⟩, ⟨"body:202", "202", "1", 202, 0, "body"⟩, ⟨"body:202", "202", "1", 202, 0, "body"⟩, ⟨"body:204", "204", "1", 204, 0, "body"⟩, ⟨"body:209", "209", "1", 209, 0, "body"⟩, ⟨"body:217", "217", "1", 217, 0, "body"⟩, ⟨"body:219", "219", "1/a", 219, 1, "body"⟩, ⟨"body:219", "219", "1/b", 219, 2, "body"⟩, ⟨"body:222", "230", "", 230, 2, "body"⟩, ⟨"body:225", "224", "", 224, 0, "body"⟩, ⟨"body:226", "227", "", 227, 4, "body"⟩, ⟨"body:226", "227", "", 227, 4, "body"⟩, ⟨"body:227", "223", "", 223, 0, "body"⟩, ⟨"body:227", "227", "1", 227, 0, "body"⟩, ⟨"body:229", "227", "", 227, 4, "body"⟩, ⟨"body:229", "228", "", 228, 1, "body"⟩, ⟨"body:231", "226", "1", 226, 0, "body"⟩, ⟨"body:231", "228", "1", 228, 1, "body"⟩, ⟨"body:233", "100", "", 100, 4, "body"⟩, ⟨"body:241", "241", "1", 241, 0, "body"⟩, ⟨"body:242", "242", "1", 242, 0, "body"⟩, ⟨"body:246", "246", "2/d", 246, 9, "body"⟩, ⟨"body:247", "271", "", 271, 2, "body"⟩, ⟨"body:247", "247", "1", 247, 0, "body"⟩, ⟨"body:258", "258", "1", 258, 0, "body"⟩, ⟨"body:258", "258", "2", 258, 1, "body"⟩, ⟨"body:258", "258", "1", 258, 0, "body"⟩, ⟨"body:259", "257", "c", 257, 2, "body"⟩, ⟨"body:259", "257", "d", 257, 3, "body"⟩, ⟨"body:259", "257", "e", 257, 4, "body"⟩, ⟨"body:261", "261", "1", 261, 0, "body"⟩, ⟨"body:261", "261", "1", 261, 0, "body"⟩, ⟨"body:264", "264", "1", 264, 0, "body"⟩, ⟨"body:265", "265", "1", 265, 0, "body"⟩, ⟨"body:267", "248", "", 248, 0, "body"⟩, ⟨"body:267", "267", "1", 267, 0, "body"⟩, ⟨"body:271", "271", "1", 271, 0, "body"⟩, ⟨"body:273", "272", "", 272, 2, "body"⟩, ⟨"body:273", "273", "1", 273, 0, "body"⟩, ⟨"body:274", "273", "", 273, 3, "body"⟩, ⟨"body:275", "342", "", 342, 4, "body"⟩, ⟨"body:275", "275", "2", 275, 1, "body"⟩, ⟨"body:275", "275", "3", 275, 2, "body"⟩, ⟨"body:275", "275", "2", 275, 1, "body"⟩, ⟨"body:275", "275", "3", 275, 2, "body"⟩, ⟨"body:276", "272", "1", 272, 0, "body"⟩, ⟨"body:276", "277", "", 277, 7, "body"⟩, ⟨"body:276", "278", "", 278, 11, "body"⟩, ⟨"body:276", "278", "", 278, 11, "body"⟩, ⟨"body:276", "276", "1", 276, 0, "body"⟩, ⟨"body:276", "276", "2", 276, 1, "body"⟩, ⟨"body:277", "276", "1", 276, 0, "body"⟩, ⟨"body:278", "276", "1", 276, 0, "body"⟩, ⟨"body:279", "278", "", 278, 11, "body"⟩, ⟨"body:280", "273", "", 273, 3, "body"⟩, ⟨"body:280", "278", "c/i", 278, 3, "body"⟩, ⟨"body:280", "278", "c/ii", 278, 4, "body"⟩, ⟨"body:280", "278", "c/iii", 278, 5, "body"⟩, ⟨"body:281", "281", "2", 281, 2, "body"⟩, ⟨"body:281", "281", "3", 281, 1, "body"⟩, ⟨"body:284", "272", "", 272, 2, "body"⟩, ⟨"body:285", "284", "1", 284, 0, "body"⟩, ⟨"body:287", "283", "", 283, 3, "body"⟩, ⟨"body:287", "274", "", 274, 0, "body"⟩, ⟨"body:287", "282", "", 282, 0, "body"⟩, ⟨"body:287", "284", "", 284, 4, "body"⟩, ⟨"body:287", "286", "", 286, 2, "body"⟩, ⟨"body:287", "284", "", 284, 4, "body"⟩, ⟨"body:287", "285", "", 285, 4, "body"⟩, ⟨"body:289", "289", "1", 289, 0, "body"⟩, ⟨"body:290", "290", "1", 290, 0, "body"⟩, ⟨"body:292", "292", "1", 292, 0, "body"⟩, ⟨"body:296", "295", "", 295, 2, "body"⟩, ⟨"body:298", "297", "1", 297, 0, "body"⟩]
def instr_638_internalRefs_1 : List InternalRef :=
  [⟨"body:300", "272", "", 272, 2, "body"⟩, ⟨"body:300", "282", "", 282, 0, "body"⟩, ⟨"body:300", "289", "", 289, 2, "body"⟩, ⟨"body:300", "298", "", 298, 0, "body"⟩, ⟨"body:300", "278", "f", 278, 8, "body"⟩, ⟨"body:300", "278", "g", 278, 9, "body"⟩, ⟨"body:301", "301", "1", 301, 0, "body"⟩, ⟨"body:306", "305", "", 305, 0, "body"⟩, ⟨"body:306", "307", "", 307, 2, "body"⟩, ⟨"body:307", "272", "", 272, 2, "body"⟩, ⟨"body:309", "305", "", 305, 0, "body"⟩, ⟨"body:309", "306", "", 306, 2, "body"⟩, ⟨"body:309", "308", "", 308, 0, "body"⟩, ⟨"body:309", "307", "", 307, 2, "body"⟩, ⟨"body:310", "310", "1", 310, 0, "body"⟩, ⟨"body:312", "318", "", 318, 3, "body"⟩, ⟨"body:316", "315", "", 315, 3, "body"⟩, ⟨"body:317", "313", "", 313, 6, "body"⟩, ⟨"body:317", "314", "", 314, 3, "body"⟩, ⟨"body:317", "315", "", 315, 3, "body"⟩, ⟨"body:317", "315", "", 315, 3, "body"⟩, ⟨"body:317", "315", "", 315, 3, "body"⟩, ⟨"body:317", "315", "", 315, 3, "body"⟩, ⟨"body:318", "315", "", 315, 3, "body"⟩, ⟨"body:318", "317", "1", 317, 0, "body"⟩, ⟨"body:318", "318", "1", 318, 0, "body"⟩, ⟨"body:318", "318", "2", 318, 1, "body"⟩, ⟨"body:320", "320", "1", 320, 0, "body"⟩, ⟨"body:320", "320", "1", 320, 0, "body"⟩, ⟨"body:320", "320", "1", 320, 0, "body"⟩, ⟨"body:320", "320", "1", 320, 0, "body"⟩, ⟨"body:320", "320", "1", 320, 0, "body"⟩, ⟨"body:321", "320", "3", 320, 2, "body"⟩, ⟨"body:321", "318", "3", 318, 2, "body"⟩, ⟨"body:321", "320", "3", 320, 2, "body"⟩, ⟨"body:321", "324", "", 324, 2, "body"⟩, ⟨"body:321", "320", "3", 320, 2, "body"⟩, ⟨"body:321", "321", "1", 321, 0, "body"⟩, ⟨"body:321", "321", "3", 321, 3, "body"⟩, ⟨"body:321", "321", "3", 321, 3, "body"⟩, ⟨"body:321", "321", "4", 321, 5, "body"⟩, ⟨"body:321", "321", "1", 321, 0, "body"⟩, ⟨"body:326", "205", "", 205, 0, "body"⟩, ⟨"body:326", "308", "", 308, 0, "body"⟩, ⟨"body:326", "315", "", 315, 3, "body"⟩, ⟨"body:326", "317", "", 317, 5, "body"⟩, ⟨"body:326", "320", "", 320, 12, "body"⟩, ⟨"body:326", "322", "", 322, 0, "body"⟩, ⟨"body:328", "328", "1", 328, 0, "body"⟩, ⟨"body:330", "329", "", 329, 3, "body"⟩, ⟨"body:330", "329", "", 329, 3, "body"⟩, ⟨"body:331", "330", "2", 330, 1, "body"⟩, ⟨"body:331", "332", "3", 332, 2, "body"⟩, ⟨"body:332", "328", "", 328, 3, "body"⟩, ⟨"body:332", "330", "", 330, 7, "body"⟩, ⟨"body:332", "331", "", 331, 21, "body"⟩, ⟨"body:332", "332", "3", 332, 2, "body"⟩, ⟨"body:334", "258", "", 258, 3, "body"⟩, ⟨"body:334", "334", "1", 334, 0, "body"⟩, ⟨"body:334", "334", "1", 334, 0, "body"⟩, ⟨"body:335", "335", "1", 335, 0, "body"⟩, ⟨"body:335", "335", "1", 335, 0, "body"⟩, ⟨"body:336", "336", "1", 336, 0, "body"⟩, ⟨"body:336", "336", "1", 336, 0, "body"⟩, ⟨"body:337", "335", "", 335, 3, "body"⟩, ⟨"body:337", "425", "", 425, 31, "body"⟩, ⟨"body:337", "337", "1", 337, 0, "body"⟩, ⟨"body:338", "331", "", 331, 21, "body"⟩, ⟨"body:338", "338", "2", 338, 2, "body"⟩, ⟨"body:339", "339", "1", 339, 0, "body"⟩, ⟨"body:341", "331", "", 331, 21, "body"⟩, ⟨"body:341", "338", "2", 338, 2, "body"⟩, ⟨"body:341", "338", "3", 338, 3, "body"⟩, ⟨"body:342", "328", "", 328, 3, "body"⟩, ⟨"body:342", "331", "", 331, 21, "body"⟩, ⟨"body:342", "341", "", 341, 6, "body"⟩, ⟨"body:342", "347", "", 347, 2, "body"⟩, ⟨"body:342", "342", "1/a", 342, 1, "body"⟩, ⟨"body:343", "331", "", 331, 21, "body"⟩, ⟨"body:343", "341", "", 341, 6, "body"⟩, ⟨"body:343", "347", "", 347, 2, "body"⟩, ⟨"body:345", "335", "", 335, 3, "body"⟩, ⟨"body:345", "347", "", 347, 2, "body"⟩, ⟨"body:345", "345", "1/a", 345, 1, "body"⟩, ⟨"body:346", "329", "", 329, 3, "body"⟩, ⟨"body:346", "330", "", 330, 7, "body"⟩, ⟨"body:346", "347", "", 347, 2, "body"⟩, ⟨"body:347", "335", "2", 335, 1, "body"⟩, ⟨"body:347", "336", "2", 336, 1, "body"⟩, ⟨"body:347", "328", "", 328, 3, "body"⟩, ⟨"body:347", "330", "", 330, 7, "body"⟩, ⟨"body:347", "331", "", 331, 21, "body"⟩, ⟨"body:347", "341", "", 341, 6, "body"⟩, ⟨"body:348", "347", "", 347, 2, "body"⟩, ⟨"body:348", "348", "1", 348, 0, "body"⟩, ⟨"body:348", "348", "2", 348, 1, "body"⟩, ⟨"body:348", "348", "3", 348, 2, "body"⟩, ⟨"body:348", "348", "5/a", 348, 5, "body"⟩, ⟨"body:348", "348", "5/b", 348, 6, "body"⟩, ⟨"body:348", "348", "5/a", 348, 5, "body"⟩, ⟨"body:349", "342", "", 342, 4, "body"⟩, ⟨"body:353", "125", "", 125, 2, "body"⟩, ⟨"body:353", "347", "", 347, 2, "body"⟩, ⟨"body:354", "342", "", 342, 4, "body"⟩, ⟨"body:354", "343", "", 343, 3, "body"⟩, ⟨"body:354", "345", "", 345, 4, "body"⟩, ⟨"body:354", "346", "", 346, 4, "body"⟩, ⟨"body:354", "347", "", 347, 2, "body"⟩, ⟨"body:355", "345", "", 345, 4, "body"⟩, ⟨"body:355", "394", "", 394, 16, "body"⟩, ⟨"body:355", "355", "1", 355, 0, "body"⟩, ⟨"body:355", "355", "1", 355, 0, "body"⟩, ⟨"body:356", "263", "", 263, 2, "body"⟩, ⟨"body:356", "342", "", 342, 4, "body"⟩, ⟨"body:356", "347", "", 347, 2, "body"⟩, ⟨"body:356", "353", "", 353, 5, "body"⟩, ⟨"body:357", "342", "", 342, 4, "body"⟩, ⟨"body:357", "347", "", 347, 2, "body"⟩, ⟨"body:357", "353", "2", 353, 1, "body"⟩, ⟨"body:358", "357", "", 357, 4, "body"⟩]
def instr_638_internalRefs_2 : List InternalRef :=
  [⟨"body:359", "359", "2/d", 359, 5, "body"⟩, ⟨"body:359", "359", "2/e", 359, 6, "body"⟩, ⟨"body:360", "382", "", 382, 9, "body"⟩, ⟨"body:364", "362", "", 362, 0, "body"⟩, ⟨"body:364", "363", "", 363, 0, "body"⟩, ⟨"body:364", "366", "", 366, 0, "body"⟩, ⟨"body:364", "367", "", 367, 20, "body"⟩, ⟨"body:367", "367", "6", 367, 10, "body"⟩, ⟨"body:367", "367", "6", 367, 10, "body"⟩, ⟨"body:368", "358", "", 358, 12, "body"⟩, ⟨"body:368", "358", "3", 358, 7, "body"⟩, ⟨"body:368", "358", "", 358, 12, "body"⟩, ⟨"body:368", "358", "", 358, 12, "body"⟩, ⟨"body:368", "368", "1", 368, 0, "body"⟩, ⟨"body:368", "368", "1", 368, 0, "body"⟩, ⟨"body:368", "368", "4", 368, 5, "body"⟩, ⟨"body:368", "368", "6", 368, 7, "body"⟩, ⟨"body:369", "367", "", 367, 20, "body"⟩, ⟨"body:369", "368", "", 368, 9, "body"⟩, ⟨"body:369", "369", "1", 369, 0, "body"⟩, ⟨"body:370", "370", "2/b", 370, 5, "body"⟩, ⟨"body:372", "372", "1", 372, 0, "body"⟩, ⟨"body:374", "400", "", 400, 7, "body"⟩, ⟨"body:374", "400", "", 400, 7, "body"⟩, ⟨"body:374", "374", "1", 374, 0, "body"⟩, ⟨"body:374", "374", "2/c", 374, 5, "body"⟩, ⟨"body:374", "374", "2/d", 374, 6, "body"⟩, ⟨"body:374", "374", "3", 374, 7, "body"⟩, ⟨"body:376", "360", "", 360, 10, "body"⟩, ⟨"body:376", "374", "", 374, 14, "body"⟩, ⟨"body:376", "400", "", 400, 7, "body"⟩, ⟨"body:376", "376", "a", 376, 0, "body"⟩, ⟨"body:377", "362", "", 362, 0, "body"⟩, ⟨"body:377", "363", "", 363, 0, "body"⟩, ⟨"body:377", "364", "", 364, 2, "body"⟩, ⟨"body:377", "374", "", 374, 14, "body"⟩, ⟨"body:378", "366", "", 366, 0, "body"⟩, ⟨"body:378", "374", "", 374, 14, "body"⟩, ⟨"body:384", "384", "1", 384, 0, "body"⟩, ⟨"body:388", "389", "7", 389, 9, "body"⟩, ⟨"body:388", "389", "7", 389, 9, "body"⟩, ⟨"body:388", "388", "3", 388, 2, "body"⟩, ⟨"body:388", "388", "4", 388, 3, "body"⟩, ⟨"body:388", "388", "4", 388, 3, "body"⟩, ⟨"body:388", "388", "1", 388, 0, "body"⟩, ⟨"body:389", "388", "", 388, 6, "body"⟩, ⟨"body:389", "388", "", 388, 6, "body"⟩, ⟨"body:389", "389", "1", 389, 0, "body"⟩, ⟨"body:389", "389", "2", 389, 1, "body"⟩, ⟨"body:389", "389", "4", 389, 3, "body"⟩, ⟨"body:390", "389", "8", 389, 10, "body"⟩, ⟨"body:390", "390", "1", 390, 0, "body"⟩, ⟨"body:401", "400", "", 400, 7, "body"⟩, ⟨"body:406", "406", "3", 406, 2, "body"⟩, ⟨"body:406", "406", "4", 406, 3, "body"⟩, ⟨"body:406", "406", "4", 406, 3, "body"⟩, ⟨"body:406", "406", "1", 406, 0, "body"⟩, ⟨"body:406", "406", "1", 406, 0, "body"⟩, ⟨"body:406", "406", "2", 406, 1, "body"⟩, ⟨"body:406", "406", "1", 406, 0, "body"⟩, ⟨"body:406", "406", "2", 406, 1, "body"⟩, ⟨"body:408", "339", "", 339, 3, "body"⟩, ⟨"body:408", "408", "1", 408, 0, "body"⟩, ⟨"body:408", "408", "1", 408, 0, "body"⟩, ⟨"body:410", "410", "1", 410, 0, "body"⟩, ⟨"body:410", "410", "2", 410, 1, "body"⟩, ⟨"body:411", "412", "", 412, 3, "body"⟩, ⟨"body:411", "413", "", 413, 2, "body"⟩, ⟨"body:412", "412", "1", 412, 0, "body"⟩, ⟨"body:421", "421", "1", 421, 0, "body"⟩, ⟨"body:422", "422", "1", 422, 0, "body"⟩, ⟨"body:423", "423", "1", 423, 0, "body"⟩, ⟨"body:426", "425", "i", 425, 0, "body"⟩, ⟨"body:426", "425", "vi", 425, 5, "body"⟩, ⟨"body:426", "425", "ix", 425, 8, "body"⟩, ⟨"body:426", "425", "xv", 425, 14, "body"⟩, ⟨"body:430", "430", "1", 430, 0, "body"⟩, ⟨"body:433", "433", "4", 433, 3, "body"⟩, ⟨"body:435", "433", "", 433, 13, "body"⟩, ⟨"body:435", "435", "1", 435, 0, "body"⟩, ⟨"body:436", "433", "", 433, 13, "body"⟩, ⟨"body:438", "438", "2", 438, 1, "body"⟩, ⟨"body:442", "443", "", 443, 5, "body"⟩, ⟨"body:442", "439", "", 439, 2, "body"⟩, ⟨"body:442", "442", "2/g", 442, 8, "body"⟩, ⟨"body:443", "449", "", 449, 13, "body"⟩, ⟨"body:443", "449", "", 449, 13, "body"⟩, ⟨"body:443", "443", "1", 443, 0, "body"⟩, ⟨"body:443", "443", "1", 443, 0, "body"⟩, ⟨"body:447", "447", "1", 447, 0, "body"⟩, ⟨"body:448", "448", "1", 448, 0, "body"⟩, ⟨"body:450", "13", "", 12, 8, "body"⟩, ⟨"body:452", "452", "4", 452, 2, "body"⟩, ⟨"body:453", "452", "", 452, 11, "body"⟩, ⟨"body:454", "454", "1", 454, 0, "body"⟩, ⟨"body:455", "455", "5", 455, 11, "body"⟩, ⟨"body:456", "456", "1", 456, 0, "body"⟩, ⟨"body:457", "13", "", 12, 8, "body"⟩, ⟨"body:457", "457", "1", 457, 0, "body"⟩, ⟨"body:458", "454", "5", 454, 8, "body"⟩]
def instr_638_internalRefs_3 : List InternalRef :=
  [⟨"body:459", "427", "", 427, 3, "body"⟩, ⟨"body:459", "437", "", 437, 3, "body"⟩, ⟨"body:459", "438", "", 438, 5, "body"⟩, ⟨"body:459", "439", "", 439, 2, "body"⟩, ⟨"body:459", "440", "", 440, 0, "body"⟩, ⟨"body:459", "441", "", 441, 2, "body"⟩, ⟨"body:459", "445", "", 445, 4, "body"⟩, ⟨"body:459", "446", "", 446, 0, "body"⟩, ⟨"body:459", "448", "", 448, 4, "body"⟩, ⟨"body:460", "449", "", 449, 13, "body"⟩, ⟨"body:461", "2", "36", 1, 78, "body"⟩, ⟨"body:461", "605", "", 605, 0, "body"⟩, ⟨"body:462", "462", "1", 462, 0, "body"⟩, ⟨"body:463", "463", "1", 463, 0, "body"⟩, ⟨"body:463", "463", "1", 463, 0, "body"⟩, ⟨"body:464", "464", "1", 464, 0, "body"⟩, ⟨"body:465", "465", "1", 465, 0, "body"⟩, ⟨"body:466", "466", "1", 466, 0, "body"⟩, ⟨"body:467", "467", "1", 467, 0, "body"⟩, ⟨"body:467", "467", "1/a", 467, 1, "body"⟩, ⟨"body:467", "467", "1", 467, 0, "body"⟩, ⟨"body:467", "467", "2", 467, 3, "body"⟩, ⟨"body:467", "467", "1/a", 467, 1, "body"⟩, ⟨"body:467", "467", "3", 467, 4, "body"⟩, ⟨"body:467", "467", "1", 467, 0, "body"⟩, ⟨"body:467", "467", "1/a", 467, 1, "body"⟩, ⟨"body:467", "467", "1", 467, 0, "body"⟩, ⟨"body:467", "467", "5", 467, 6, "body"⟩, ⟨"body:468", "263", "", 263, 2, "body"⟩, ⟨"body:468", "266", "", 266, 2, "body"⟩, ⟨"body:468", "462", "", 462, 4, "body"⟩, ⟨"body:470", "470", "1/a", 470, 1, "body"⟩, ⟨"body:470", "470", "1/b", 470, 2, "body"⟩, ⟨"body:470", "470", "1/c", 470, 3, "body"⟩, ⟨"body:470", "470", "1/d", 470, 4, "body"⟩, ⟨"body:471", "471", "1", 471, 0, "body"⟩, ⟨"body:472", "471", "", 471, 9, "body"⟩, ⟨"body:472", "472", "2", 472, 1, "body"⟩, ⟨"body:473", "472", "", 472, 4, "body"⟩, ⟨"body:477", "477", "1", 477, 0, "body"⟩, ⟨"body:480", "480", "1", 480, 0, "body"⟩, ⟨"body:481", "472", "", 472, 4, "body"⟩, ⟨"body:481", "472", "", 472, 4, "body"⟩, ⟨"body:481", "415", "", 415, 4, "body"⟩, ⟨"body:481", "471", "3", 471, 2, "body"⟩, ⟨"body:481", "481", "1", 481, 0, "body"⟩, ⟨"body:481", "481", "2", 481, 3, "body"⟩, ⟨"body:481", "481", "2", 481, 3, "body"⟩, ⟨"body:482", "470", "1/b", 470, 2, "body"⟩, ⟨"body:482", "470", "2", 470, 6, "body"⟩, ⟨"body:482", "471", "", 471, 9, "body"⟩, ⟨"body:482", "472", "", 472, 4, "body"⟩, ⟨"body:486", "471", "3", 471, 2, "body"⟩, ⟨"body:489", "471", "4", 471, 8, "body"⟩, ⟨"body:489", "481", "4", 481, 5, "body"⟩, ⟨"body:489", "415", "", 415, 4, "body"⟩, ⟨"body:493", "481", "1/b", 481, 2, "body"⟩, ⟨"body:493", "481", "2", 481, 3, "body"⟩, ⟨"body:494", "486", "", 486, 12, "body"⟩, ⟨"body:494", "489", "", 489, 5, "body"⟩, ⟨"body:494", "493", "", 493, 3, "body"⟩, ⟨"body:494", "474", "", 474, 0, "body"⟩, ⟨"body:494", "478", "", 478, 0, "body"⟩, ⟨"body:494", "479", "", 479, 2, "body"⟩, ⟨"body:494", "494", "1", 494, 0, "body"⟩, ⟨"body:495", "494", "", 494, 5, "body"⟩, ⟨"body:495", "489", "", 489, 5, "body"⟩, ⟨"body:495", "486", "2/b", 486, 3, "body"⟩, ⟨"body:495", "489", "", 489, 5, "body"⟩, ⟨"body:495", "489", "", 489, 5, "body"⟩, ⟨"body:495", "486", "2/b", 486, 3, "body"⟩, ⟨"body:495", "495", "1/c", 495, 3, "body"⟩, ⟨"body:496", "500", "", 500, 3, "body"⟩, ⟨"body:496", "496", "2", 496, 4, "body"⟩, ⟨"body:504", "165", "", 165, 0, "body"⟩, ⟨"body:504", "504", "4/a", 504, 7, "body"⟩, ⟨"body:506", "506", "1", 506, 0, "body"⟩, ⟨"body:507", "471", "3", 471, 2, "body"⟩, ⟨"body:512", "511", "", 511, 4, "body"⟩, ⟨"body:513", "513", "1", 513, 0, "body"⟩, ⟨"body:519", "518", "", 518, 2, "body"⟩, ⟨"body:520", "518", "", 518, 2, "body"⟩, ⟨"body:522", "522", "1", 522, 0, "body"⟩, ⟨"body:524", "513", "", 513, 7, "body"⟩, ⟨"body:524", "517", "", 517, 0, "body"⟩]
def instr_638_internalRefs_4 : List InternalRef :=
  [⟨"body:524", "518", "", 518, 2, "body"⟩, ⟨"body:525", "504", "4/a", 504, 7, "body"⟩, ⟨"body:529", "528", "", 528, 5, "body"⟩, ⟨"body:529", "513", "", 513, 7, "body"⟩, ⟨"body:529", "528", "", 528, 5, "body"⟩, ⟨"body:530", "528", "", 528, 5, "body"⟩, ⟨"body:530", "529", "", 529, 5, "body"⟩, ⟨"body:532", "528", "", 528, 5, "body"⟩, ⟨"body:532", "529", "", 529, 5, "body"⟩, ⟨"body:534", "535", "", 535, 8, "body"⟩, ⟨"body:534", "534", "3", 534, 5, "body"⟩, ⟨"body:534", "534", "2", 534, 1, "body"⟩, ⟨"body:535", "536", "", 536, 6, "body"⟩, ⟨"body:535", "537", "", 537, 8, "body"⟩, ⟨"body:535", "535", "1", 535, 0, "body"⟩, ⟨"body:536", "537", "", 537, 8, "body"⟩, ⟨"body:536", "538", "", 538, 0, "body"⟩, ⟨"body:536", "536", "1", 536, 0, "body"⟩, ⟨"body:537", "541", "", 541, 14, "body"⟩, ⟨"body:540", "541", "", 541, 14, "body"⟩, ⟨"body:540", "542", "", 542, 4, "body"⟩, ⟨"body:541", "542", "", 542, 4, "body"⟩, ⟨"body:541", "541", "1/a/i", 541, 2, "body"⟩, ⟨"body:541", "541", "1/b/i", 541, 5, "body"⟩, ⟨"body:541", "541", "1", 541, 0, "body"⟩, ⟨"body:541", "541", "2/a", 541, 8, "body"⟩, ⟨"body:541", "541", "2/b", 541, 9, "body"⟩, ⟨"body:541", "541", "1/a", 541, 1, "body"⟩, ⟨"body:541", "541", "1/b", 541, 4, "body"⟩, ⟨"body:543", "541", "", 541, 14, "body"⟩, ⟨"body:543", "542", "", 542, 4, "body"⟩, ⟨"body:543", "545", "", 545, 7, "body"⟩, ⟨"body:543", "543", "1", 543, 0, "body"⟩, ⟨"body:544", "530", "", 530, 6, "body"⟩, ⟨"body:544", "535", "1", 535, 0, "body"⟩, ⟨"body:544", "542", "", 542, 4, "body"⟩, ⟨"body:545", "541", "", 541, 14, "body"⟩, ⟨"body:545", "542", "", 542, 4, "body"⟩, ⟨"body:545", "536", "", 536, 6, "body"⟩, ⟨"body:545", "545", "1", 545, 0, "body"⟩, ⟨"body:545", "545", "1", 545, 0, "body"⟩, ⟨"body:545", "545", "4", 545, 3, "body"⟩, ⟨"body:546", "541", "", 541, 14, "body"⟩, ⟨"body:546", "542", "", 542, 4, "body"⟩, ⟨"body:546", "541", "", 541, 14, "body"⟩, ⟨"body:546", "542", "", 542, 4, "body"⟩, ⟨"body:546", "546", "2", 546, 1, "body"⟩, ⟨"body:546", "546", "1", 546, 0, "body"⟩, ⟨"body:546", "546", "1", 546, 0, "body"⟩, ⟨"body:551", "549", "", 549, 2, "body"⟩, ⟨"body:551", "550", "", 550, 3, "body"⟩, ⟨"body:552", "552", "b", 552, 2, "body"⟩, ⟨"body:553", "553", "1", 553, 0, "body"⟩, ⟨"body:553", "553", "1", 553, 0, "body"⟩, ⟨"body:553", "553", "1", 553, 0, "body"⟩, ⟨"body:553", "553", "1", 553, 0, "body"⟩, ⟨"body:553", "553", "2", 553, 1, "body"⟩, ⟨"body:554", "554", "1", 554, 0, "body"⟩, ⟨"body:555", "555", "1", 555, 0, "body"⟩, ⟨"body:557", "557", "1/c", 557, 3, "body"⟩, ⟨"body:558", "555", "", 555, 4, "body"⟩, ⟨"body:558", "556", "", 556, 2, "body"⟩, ⟨"body:559", "559", "1", 559, 0, "body"⟩, ⟨"body:563", "562", "", 562, 7, "body"⟩, ⟨"body:566", "566", "1", 566, 0, "body"⟩, ⟨"body:568", "567", "", 567, 0, "body"⟩, ⟨"body:569", "568", "", 568, 2, "body"⟩, ⟨"body:569", "569", "1", 569, 0, "body"⟩, ⟨"body:570", "567", "", 567, 0, "body"⟩, ⟨"body:570", "568", "", 568, 2, "body"⟩, ⟨"body:572", "568", "", 568, 2, "body"⟩, ⟨"body:572", "569", "", 569, 2, "body"⟩]
def instr_638_internalRefs_5 : List InternalRef :=
  [⟨"body:573", "568", "", 568, 2, "body"⟩, ⟨"body:574", "567", "", 567, 0, "body"⟩, ⟨"body:574", "568", "", 568, 2, "body"⟩, ⟨"body:574", "570", "", 570, 0, "body"⟩, ⟨"body:574", "567", "", 567, 0, "body"⟩, ⟨"body:574", "568", "", 568, 2, "body"⟩, ⟨"body:574", "570", "", 570, 0, "body"⟩, ⟨"body:574", "574", "1", 574, 0, "body"⟩, ⟨"body:575", "559", "", 559, 2, "body"⟩, ⟨"body:575", "563", "2", 563, 1, "body"⟩, ⟨"body:575", "575", "1", 575, 0, "body"⟩, ⟨"body:576", "94", "", 94, 0, "body"⟩, ⟨"body:576", "480", "", 480, 2, "body"⟩, ⟨"body:576", "483", "", 483, 5, "body"⟩, ⟨"body:581", "581", "1", 581, 0, "body"⟩, ⟨"body:583", "471", "3", 471, 2, "body"⟩, ⟨"body:587", "587", "3", 587, 2, "body"⟩, ⟨"body:594", "13", "", 12, 8, "body"⟩, ⟨"body:594", "594", "2/a", 594, 6, "body"⟩, ⟨"body:594", "594", "2/a", 594, 6, "body"⟩, ⟨"body:595", "595", "1", 595, 0, "body"⟩, ⟨"body:596", "471", "3", 471, 2, "body"⟩, ⟨"body:598", "597", "", 597, 5, "body"⟩, ⟨"body:599", "598", "", 598, 1, "body"⟩, ⟨"body:610", "610", "2", 610, 1, "body"⟩, ⟨"body:610", "610", "1", 610, 0, "body"⟩]
def instr_638_internalRefs : List InternalRef :=
  instr_638_internalRefs_0 ++ (instr_638_internalRefs_1 ++ (instr_638_internalRefs_2 ++ (instr_638_internalRefs_3 ++ (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5)))))
def instr_638_externalRefs : List (String × String × Nat) :=
  [("body:1", "Territorial Waters and Maritime Zones Act, 1976", 962), ("body:2", "Pakistan Territorial Waters and Maritime Zones Act, 1976", 962), ("body:2", "Companies Ordinance, 1984", 962), ("body:2", "ACT-IV-1969", 87), ("body:11", "ACT-I-1917", 6), ("body:13", "ACT-II-1951", 33), ("body:34", "ACT-XXXIX-1925", 630), ("body:79A", "ACT-XV-1908", 414), ("body:79A", "ACT-XV-1908", 414), ("body:89", "the Constitution", 962), ("body:91", "ACT-I-1917", 6), ("body:156", "ACT-X-1940", 265), ("body:177", "ACT-XXXIX-1925", 630), ("body:208", "ACT-V-1898", 164), ("body:227", "ACT-IX-1908", 106), ("body:228", "ACT-IX-1908", 106), ("body:329", "ACT-I-1917", 6), ("body:382", "ACT-IV-1884", 77), ("body:527", "ACT-XV-1908", 414), ("body:564", "ACT-XV-1908", 414), ("body:576", "ACT-XLV-1860", 399), ("body:580", "ACT-V-1898", 164), ("body:604", "ACT-V-1898", 164), ("body:604", "ACT-V-1898", 164), ("sch1:1", "Coasting Vessels Act, 1838", 962), ("sch1:2", "Registration of Ships Act, 1841", 962), ("sch1:3", "Registration of Ships Act, 1841", 962), ("sch1:4", "Merchant Shipping Act, 1923", 962), ("sch1:5", "Merchant Seamen (Litigation) Act, 1946", 962), ("sch1:6", "Merchant Shipping (National Colours) Act, 1949", 962), ("sch1:7", "Control of Shipping Ordinance, 1959", 962), ("sch1:1", "Merchant Shipping Act, 1894", 962), ("sch1:2", "Merchant Shipping Act, 1897", 962), ("sch1:3", "Merchant Shipping (Liability of Ship owners) Act, 1898", 962), ("sch1:4", "Merchant Shipping (Mercantile Marine Fund) Act, 1898", 962), ("sch1:5", "Merchant Shipping (Liability of Ship owners and others) Act, 1900", 962), ("sch1:6", "Merchant Shipping Act, 1906", 962), ("sch1:7", "Merchant Shipping Act, 1907", 962), ("sch1:8", "Merchant Shipping (Seamen's Allotment) Act, 1911", 962), ("sch1:9", "Merchant Shipping Act, 1911", 962), ("sch1:10", "Merchant Shipping (Certificates) Act, 1914", 962), ("sch1:11", "Merchant Shipping (Certificates) Act, 1914", 962), ("sch1:12", "Merchant Shipping (Salvage) Act, 1916", 962), ("sch1:13", "Merchant Shipping (Wireless Telegraphy) Act, 1919", 962), ("sch1:14", "Merchant Shipping Act, 1921", 962), ("sch1:15", "Merchant Shipping Acts (Amendment) Act, 1923", 962), ("sch1:16", "Merchant Shipping (Equivalent Provisions) Act, 1925", 962), ("sch1:17", "Merchant Shipping (Safety and Load Line Conventions) Act, 1932", 962), ("sch1:19", "Merchant Shipping (Superannuation Contribution) Act, 1937", 962), ("sch1:20", "Merchant Shipping (Salvage) Act, 1940", 962)]
def instr_638_defRefs : List (String × String × Nat) :=
  [("body:358", "ship", 37)]
def instr_638 : Instr :=
  { code := "ORD-LII-2001",
    title := "Pakistan Merchant Shipping Ordinance, 2001",
    year := 2001,
    sections := instr_638_sections,
    defs := instr_638_defs,
    internalRefs := instr_638_internalRefs,
    externalRefs := instr_638_externalRefs,
    defRefs := instr_638_defRefs }
def instr_638_missing_sec_expected_0 : List (String × String) :=
  []
theorem instr_638_missing_sec_0 : internalMissingSectionFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_0, [], []⟩ = instr_638_missing_sec_expected_0 := by decide +kernel
def instr_638_missing_sec_expected_1 : List (String × String) :=
  []
theorem instr_638_missing_sec_1 : internalMissingSectionFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_1, [], []⟩ = instr_638_missing_sec_expected_1 := by decide +kernel
def instr_638_missing_sec_expected_2 : List (String × String) :=
  []
theorem instr_638_missing_sec_2 : internalMissingSectionFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_2, [], []⟩ = instr_638_missing_sec_expected_2 := by decide +kernel
def instr_638_missing_sec_expected_3 : List (String × String) :=
  []
theorem instr_638_missing_sec_3 : internalMissingSectionFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_3, [], []⟩ = instr_638_missing_sec_expected_3 := by decide +kernel
def instr_638_missing_sec_expected_4 : List (String × String) :=
  []
theorem instr_638_missing_sec_4 : internalMissingSectionFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_4, [], []⟩ = instr_638_missing_sec_expected_4 := by decide +kernel
def instr_638_missing_sec_expected_5 : List (String × String) :=
  []
theorem instr_638_missing_sec_5 : internalMissingSectionFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_5, [], []⟩ = instr_638_missing_sec_expected_5 := by decide +kernel
theorem instr_638_missing_sec : internalMissingSectionFaults instr_638 = instr_638_missing_sec_expected_0 ++ (instr_638_missing_sec_expected_1 ++ (instr_638_missing_sec_expected_2 ++ (instr_638_missing_sec_expected_3 ++ (instr_638_missing_sec_expected_4 ++ (instr_638_missing_sec_expected_5))))) :=
  ((splitMissingSection instr_638 instr_638_sections instr_638_internalRefs_0 (instr_638_internalRefs_1 ++ (instr_638_internalRefs_2 ++ (instr_638_internalRefs_3 ++ (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5))))) rfl rfl).trans
    (appEq instr_638_missing_sec_0 ((splitMissingSection (⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_1 ++ (instr_638_internalRefs_2 ++ (instr_638_internalRefs_3 ++ (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5)))), [], []⟩) instr_638_sections instr_638_internalRefs_1 (instr_638_internalRefs_2 ++ (instr_638_internalRefs_3 ++ (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5)))) rfl rfl).trans
    (appEq instr_638_missing_sec_1 ((splitMissingSection (⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_2 ++ (instr_638_internalRefs_3 ++ (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5))), [], []⟩) instr_638_sections instr_638_internalRefs_2 (instr_638_internalRefs_3 ++ (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5))) rfl rfl).trans
    (appEq instr_638_missing_sec_2 ((splitMissingSection (⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_3 ++ (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5)), [], []⟩) instr_638_sections instr_638_internalRefs_3 (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5)) rfl rfl).trans
    (appEq instr_638_missing_sec_3 ((splitMissingSection (⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_4 ++ (instr_638_internalRefs_5), [], []⟩) instr_638_sections instr_638_internalRefs_4 (instr_638_internalRefs_5) rfl rfl).trans
    (appEq instr_638_missing_sec_4 instr_638_missing_sec_5))))))))))
def instr_638_omitted_sec_expected_0 : List (String × String) :=
  []
theorem instr_638_omitted_sec_0 : internalOmittedSectionFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_0, [], []⟩ = instr_638_omitted_sec_expected_0 := by decide +kernel
def instr_638_omitted_sec_expected_1 : List (String × String) :=
  []
theorem instr_638_omitted_sec_1 : internalOmittedSectionFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_1, [], []⟩ = instr_638_omitted_sec_expected_1 := by decide +kernel
def instr_638_omitted_sec_expected_2 : List (String × String) :=
  []
theorem instr_638_omitted_sec_2 : internalOmittedSectionFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_2, [], []⟩ = instr_638_omitted_sec_expected_2 := by decide +kernel
def instr_638_omitted_sec_expected_3 : List (String × String) :=
  []
theorem instr_638_omitted_sec_3 : internalOmittedSectionFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_3, [], []⟩ = instr_638_omitted_sec_expected_3 := by decide +kernel
def instr_638_omitted_sec_expected_4 : List (String × String) :=
  []
theorem instr_638_omitted_sec_4 : internalOmittedSectionFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_4, [], []⟩ = instr_638_omitted_sec_expected_4 := by decide +kernel
def instr_638_omitted_sec_expected_5 : List (String × String) :=
  []
theorem instr_638_omitted_sec_5 : internalOmittedSectionFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_5, [], []⟩ = instr_638_omitted_sec_expected_5 := by decide +kernel
theorem instr_638_omitted_sec : internalOmittedSectionFaults instr_638 = instr_638_omitted_sec_expected_0 ++ (instr_638_omitted_sec_expected_1 ++ (instr_638_omitted_sec_expected_2 ++ (instr_638_omitted_sec_expected_3 ++ (instr_638_omitted_sec_expected_4 ++ (instr_638_omitted_sec_expected_5))))) :=
  ((splitOmittedSection instr_638 instr_638_sections instr_638_internalRefs_0 (instr_638_internalRefs_1 ++ (instr_638_internalRefs_2 ++ (instr_638_internalRefs_3 ++ (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5))))) rfl rfl).trans
    (appEq instr_638_omitted_sec_0 ((splitOmittedSection (⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_1 ++ (instr_638_internalRefs_2 ++ (instr_638_internalRefs_3 ++ (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5)))), [], []⟩) instr_638_sections instr_638_internalRefs_1 (instr_638_internalRefs_2 ++ (instr_638_internalRefs_3 ++ (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5)))) rfl rfl).trans
    (appEq instr_638_omitted_sec_1 ((splitOmittedSection (⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_2 ++ (instr_638_internalRefs_3 ++ (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5))), [], []⟩) instr_638_sections instr_638_internalRefs_2 (instr_638_internalRefs_3 ++ (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5))) rfl rfl).trans
    (appEq instr_638_omitted_sec_2 ((splitOmittedSection (⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_3 ++ (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5)), [], []⟩) instr_638_sections instr_638_internalRefs_3 (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5)) rfl rfl).trans
    (appEq instr_638_omitted_sec_3 ((splitOmittedSection (⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_4 ++ (instr_638_internalRefs_5), [], []⟩) instr_638_sections instr_638_internalRefs_4 (instr_638_internalRefs_5) rfl rfl).trans
    (appEq instr_638_omitted_sec_4 instr_638_omitted_sec_5))))))))))
def instr_638_missing_sub_expected_0 : List (String × String × String) :=
  [("body:231", "228", "1")]
theorem instr_638_missing_sub_0 : internalMissingSubFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_0, [], []⟩ = instr_638_missing_sub_expected_0 := by decide +kernel
def instr_638_missing_sub_expected_1 : List (String × String × String) :=
  []
theorem instr_638_missing_sub_1 : internalMissingSubFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_1, [], []⟩ = instr_638_missing_sub_expected_1 := by decide +kernel
def instr_638_missing_sub_expected_2 : List (String × String × String) :=
  []
theorem instr_638_missing_sub_2 : internalMissingSubFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_2, [], []⟩ = instr_638_missing_sub_expected_2 := by decide +kernel
def instr_638_missing_sub_expected_3 : List (String × String × String) :=
  []
theorem instr_638_missing_sub_3 : internalMissingSubFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_3, [], []⟩ = instr_638_missing_sub_expected_3 := by decide +kernel
def instr_638_missing_sub_expected_4 : List (String × String × String) :=
  []
theorem instr_638_missing_sub_4 : internalMissingSubFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_4, [], []⟩ = instr_638_missing_sub_expected_4 := by decide +kernel
def instr_638_missing_sub_expected_5 : List (String × String × String) :=
  []
theorem instr_638_missing_sub_5 : internalMissingSubFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_5, [], []⟩ = instr_638_missing_sub_expected_5 := by decide +kernel
theorem instr_638_missing_sub : internalMissingSubFaults instr_638 = instr_638_missing_sub_expected_0 ++ (instr_638_missing_sub_expected_1 ++ (instr_638_missing_sub_expected_2 ++ (instr_638_missing_sub_expected_3 ++ (instr_638_missing_sub_expected_4 ++ (instr_638_missing_sub_expected_5))))) :=
  ((splitMissingSub instr_638 instr_638_sections instr_638_internalRefs_0 (instr_638_internalRefs_1 ++ (instr_638_internalRefs_2 ++ (instr_638_internalRefs_3 ++ (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5))))) rfl rfl).trans
    (appEq instr_638_missing_sub_0 ((splitMissingSub (⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_1 ++ (instr_638_internalRefs_2 ++ (instr_638_internalRefs_3 ++ (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5)))), [], []⟩) instr_638_sections instr_638_internalRefs_1 (instr_638_internalRefs_2 ++ (instr_638_internalRefs_3 ++ (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5)))) rfl rfl).trans
    (appEq instr_638_missing_sub_1 ((splitMissingSub (⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_2 ++ (instr_638_internalRefs_3 ++ (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5))), [], []⟩) instr_638_sections instr_638_internalRefs_2 (instr_638_internalRefs_3 ++ (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5))) rfl rfl).trans
    (appEq instr_638_missing_sub_2 ((splitMissingSub (⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_3 ++ (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5)), [], []⟩) instr_638_sections instr_638_internalRefs_3 (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5)) rfl rfl).trans
    (appEq instr_638_missing_sub_3 ((splitMissingSub (⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_4 ++ (instr_638_internalRefs_5), [], []⟩) instr_638_sections instr_638_internalRefs_4 (instr_638_internalRefs_5) rfl rfl).trans
    (appEq instr_638_missing_sub_4 instr_638_missing_sub_5))))))))))
def instr_638_omitted_sub_expected_0 : List (String × String × String) :=
  []
theorem instr_638_omitted_sub_0 : internalOmittedSubFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_0, [], []⟩ = instr_638_omitted_sub_expected_0 := by decide +kernel
def instr_638_omitted_sub_expected_1 : List (String × String × String) :=
  []
theorem instr_638_omitted_sub_1 : internalOmittedSubFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_1, [], []⟩ = instr_638_omitted_sub_expected_1 := by decide +kernel
def instr_638_omitted_sub_expected_2 : List (String × String × String) :=
  []
theorem instr_638_omitted_sub_2 : internalOmittedSubFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_2, [], []⟩ = instr_638_omitted_sub_expected_2 := by decide +kernel
def instr_638_omitted_sub_expected_3 : List (String × String × String) :=
  []
theorem instr_638_omitted_sub_3 : internalOmittedSubFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_3, [], []⟩ = instr_638_omitted_sub_expected_3 := by decide +kernel
def instr_638_omitted_sub_expected_4 : List (String × String × String) :=
  []
theorem instr_638_omitted_sub_4 : internalOmittedSubFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_4, [], []⟩ = instr_638_omitted_sub_expected_4 := by decide +kernel
def instr_638_omitted_sub_expected_5 : List (String × String × String) :=
  []
theorem instr_638_omitted_sub_5 : internalOmittedSubFaults ⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_5, [], []⟩ = instr_638_omitted_sub_expected_5 := by decide +kernel
theorem instr_638_omitted_sub : internalOmittedSubFaults instr_638 = instr_638_omitted_sub_expected_0 ++ (instr_638_omitted_sub_expected_1 ++ (instr_638_omitted_sub_expected_2 ++ (instr_638_omitted_sub_expected_3 ++ (instr_638_omitted_sub_expected_4 ++ (instr_638_omitted_sub_expected_5))))) :=
  ((splitOmittedSub instr_638 instr_638_sections instr_638_internalRefs_0 (instr_638_internalRefs_1 ++ (instr_638_internalRefs_2 ++ (instr_638_internalRefs_3 ++ (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5))))) rfl rfl).trans
    (appEq instr_638_omitted_sub_0 ((splitOmittedSub (⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_1 ++ (instr_638_internalRefs_2 ++ (instr_638_internalRefs_3 ++ (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5)))), [], []⟩) instr_638_sections instr_638_internalRefs_1 (instr_638_internalRefs_2 ++ (instr_638_internalRefs_3 ++ (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5)))) rfl rfl).trans
    (appEq instr_638_omitted_sub_1 ((splitOmittedSub (⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_2 ++ (instr_638_internalRefs_3 ++ (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5))), [], []⟩) instr_638_sections instr_638_internalRefs_2 (instr_638_internalRefs_3 ++ (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5))) rfl rfl).trans
    (appEq instr_638_omitted_sub_2 ((splitOmittedSub (⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_3 ++ (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5)), [], []⟩) instr_638_sections instr_638_internalRefs_3 (instr_638_internalRefs_4 ++ (instr_638_internalRefs_5)) rfl rfl).trans
    (appEq instr_638_omitted_sub_3 ((splitOmittedSub (⟨"", "", 0, instr_638_sections, [], instr_638_internalRefs_4 ++ (instr_638_internalRefs_5), [], []⟩) instr_638_sections instr_638_internalRefs_4 (instr_638_internalRefs_5) rfl rfl).trans
    (appEq instr_638_omitted_sub_4 instr_638_omitted_sub_5))))))))))
theorem instr_638_external : externalFaults statuteIndex statuteIndexTree instr_638 = [("body:1", "Territorial Waters and Maritime Zones Act, 1976"), ("body:2", "Pakistan Territorial Waters and Maritime Zones Act, 1976"), ("body:2", "Companies Ordinance, 1984"), ("body:89", "the Constitution"), ("sch1:1", "Coasting Vessels Act, 1838"), ("sch1:2", "Registration of Ships Act, 1841"), ("sch1:3", "Registration of Ships Act, 1841"), ("sch1:4", "Merchant Shipping Act, 1923"), ("sch1:5", "Merchant Seamen (Litigation) Act, 1946"), ("sch1:6", "Merchant Shipping (National Colours) Act, 1949"), ("sch1:7", "Control of Shipping Ordinance, 1959"), ("sch1:1", "Merchant Shipping Act, 1894"), ("sch1:2", "Merchant Shipping Act, 1897"), ("sch1:3", "Merchant Shipping (Liability of Ship owners) Act, 1898"), ("sch1:4", "Merchant Shipping (Mercantile Marine Fund) Act, 1898"), ("sch1:5", "Merchant Shipping (Liability of Ship owners and others) Act, 1900"), ("sch1:6", "Merchant Shipping Act, 1906"), ("sch1:7", "Merchant Shipping Act, 1907"), ("sch1:8", "Merchant Shipping (Seamen's Allotment) Act, 1911"), ("sch1:9", "Merchant Shipping Act, 1911"), ("sch1:10", "Merchant Shipping (Certificates) Act, 1914"), ("sch1:11", "Merchant Shipping (Certificates) Act, 1914"), ("sch1:12", "Merchant Shipping (Salvage) Act, 1916"), ("sch1:13", "Merchant Shipping (Wireless Telegraphy) Act, 1919"), ("sch1:14", "Merchant Shipping Act, 1921"), ("sch1:15", "Merchant Shipping Acts (Amendment) Act, 1923"), ("sch1:16", "Merchant Shipping (Equivalent Provisions) Act, 1925"), ("sch1:17", "Merchant Shipping (Safety and Load Line Conventions) Act, 1932"), ("sch1:19", "Merchant Shipping (Superannuation Contribution) Act, 1937"), ("sch1:20", "Merchant Shipping (Salvage) Act, 1940")] := by decide +kernel
theorem instr_638_defrefs : defRefFaults instr_638 = [] := by decide +kernel
theorem instr_638_dup_secs : duplicateSectionKeys instr_638 = ["sch1:1", "sch1:2", "sch1:3", "sch1:4", "sch1:5", "sch1:6", "sch1:7"] := by decide +kernel
def instr_638_dup_subs_expected_0 : List (String × String) := []
theorem instr_638_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_638_sections_0, [], [], [], []⟩ = instr_638_dup_subs_expected_0 := by decide +kernel
def instr_638_dup_subs_expected_1 : List (String × String) := []
theorem instr_638_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_638_sections_1, [], [], [], []⟩ = instr_638_dup_subs_expected_1 := by decide +kernel
def instr_638_dup_subs_expected_2 : List (String × String) := [("body:161", "1/a"), ("body:161", "1/b")]
theorem instr_638_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_638_sections_2, [], [], [], []⟩ = instr_638_dup_subs_expected_2 := by decide +kernel
def instr_638_dup_subs_expected_3 : List (String × String) := []
theorem instr_638_dup_subs_3 : duplicateSubPaths ⟨"", "", 0, instr_638_sections_3, [], [], [], []⟩ = instr_638_dup_subs_expected_3 := by decide +kernel
def instr_638_dup_subs_expected_4 : List (String × String) := [("body:281", "3")]
theorem instr_638_dup_subs_4 : duplicateSubPaths ⟨"", "", 0, instr_638_sections_4, [], [], [], []⟩ = instr_638_dup_subs_expected_4 := by decide +kernel
def instr_638_dup_subs_expected_5 : List (String × String) := []
theorem instr_638_dup_subs_5 : duplicateSubPaths ⟨"", "", 0, instr_638_sections_5, [], [], [], []⟩ = instr_638_dup_subs_expected_5 := by decide +kernel
def instr_638_dup_subs_expected_6 : List (String × String) := [("body:359", "2/e")]
theorem instr_638_dup_subs_6 : duplicateSubPaths ⟨"", "", 0, instr_638_sections_6, [], [], [], []⟩ = instr_638_dup_subs_expected_6 := by decide +kernel
def instr_638_dup_subs_expected_7 : List (String × String) := []
theorem instr_638_dup_subs_7 : duplicateSubPaths ⟨"", "", 0, instr_638_sections_7, [], [], [], []⟩ = instr_638_dup_subs_expected_7 := by decide +kernel
def instr_638_dup_subs_expected_8 : List (String × String) := []
theorem instr_638_dup_subs_8 : duplicateSubPaths ⟨"", "", 0, instr_638_sections_8, [], [], [], []⟩ = instr_638_dup_subs_expected_8 := by decide +kernel
def instr_638_dup_subs_expected_9 : List (String × String) := []
theorem instr_638_dup_subs_9 : duplicateSubPaths ⟨"", "", 0, instr_638_sections_9, [], [], [], []⟩ = instr_638_dup_subs_expected_9 := by decide +kernel
def instr_638_dup_subs_expected_10 : List (String × String) := [("body:552", "a"), ("body:552", "b"), ("body:552", "c"), ("body:552", "a"), ("body:552", "b"), ("body:552", "a"), ("body:552", "b"), ("body:552", "c"), ("body:552", "d")]
theorem instr_638_dup_subs_10 : duplicateSubPaths ⟨"", "", 0, instr_638_sections_10, [], [], [], []⟩ = instr_638_dup_subs_expected_10 := by decide +kernel
def instr_638_dup_subs_expected_11 : List (String × String) := []
theorem instr_638_dup_subs_11 : duplicateSubPaths ⟨"", "", 0, instr_638_sections_11, [], [], [], []⟩ = instr_638_dup_subs_expected_11 := by decide +kernel
theorem instr_638_dup_subs : duplicateSubPaths instr_638 = instr_638_dup_subs_expected_0 ++ (instr_638_dup_subs_expected_1 ++ (instr_638_dup_subs_expected_2 ++ (instr_638_dup_subs_expected_3 ++ (instr_638_dup_subs_expected_4 ++ (instr_638_dup_subs_expected_5 ++ (instr_638_dup_subs_expected_6 ++ (instr_638_dup_subs_expected_7 ++ (instr_638_dup_subs_expected_8 ++ (instr_638_dup_subs_expected_9 ++ (instr_638_dup_subs_expected_10 ++ (instr_638_dup_subs_expected_11))))))))))) := ((splitDupSub instr_638_sections_0 (instr_638_sections_1 ++ (instr_638_sections_2 ++ (instr_638_sections_3 ++ (instr_638_sections_4 ++ (instr_638_sections_5 ++ (instr_638_sections_6 ++ (instr_638_sections_7 ++ (instr_638_sections_8 ++ (instr_638_sections_9 ++ (instr_638_sections_10 ++ (instr_638_sections_11)))))))))))).trans (appEq instr_638_dup_subs_0 ((splitDupSub instr_638_sections_1 (instr_638_sections_2 ++ (instr_638_sections_3 ++ (instr_638_sections_4 ++ (instr_638_sections_5 ++ (instr_638_sections_6 ++ (instr_638_sections_7 ++ (instr_638_sections_8 ++ (instr_638_sections_9 ++ (instr_638_sections_10 ++ (instr_638_sections_11))))))))))).trans (appEq instr_638_dup_subs_1 ((splitDupSub instr_638_sections_2 (instr_638_sections_3 ++ (instr_638_sections_4 ++ (instr_638_sections_5 ++ (instr_638_sections_6 ++ (instr_638_sections_7 ++ (instr_638_sections_8 ++ (instr_638_sections_9 ++ (instr_638_sections_10 ++ (instr_638_sections_11)))))))))).trans (appEq instr_638_dup_subs_2 ((splitDupSub instr_638_sections_3 (instr_638_sections_4 ++ (instr_638_sections_5 ++ (instr_638_sections_6 ++ (instr_638_sections_7 ++ (instr_638_sections_8 ++ (instr_638_sections_9 ++ (instr_638_sections_10 ++ (instr_638_sections_11))))))))).trans (appEq instr_638_dup_subs_3 ((splitDupSub instr_638_sections_4 (instr_638_sections_5 ++ (instr_638_sections_6 ++ (instr_638_sections_7 ++ (instr_638_sections_8 ++ (instr_638_sections_9 ++ (instr_638_sections_10 ++ (instr_638_sections_11)))))))).trans (appEq instr_638_dup_subs_4 ((splitDupSub instr_638_sections_5 (instr_638_sections_6 ++ (instr_638_sections_7 ++ (instr_638_sections_8 ++ (instr_638_sections_9 ++ (instr_638_sections_10 ++ (instr_638_sections_11))))))).trans (appEq instr_638_dup_subs_5 ((splitDupSub instr_638_sections_6 (instr_638_sections_7 ++ (instr_638_sections_8 ++ (instr_638_sections_9 ++ (instr_638_sections_10 ++ (instr_638_sections_11)))))).trans (appEq instr_638_dup_subs_6 ((splitDupSub instr_638_sections_7 (instr_638_sections_8 ++ (instr_638_sections_9 ++ (instr_638_sections_10 ++ (instr_638_sections_11))))).trans (appEq instr_638_dup_subs_7 ((splitDupSub instr_638_sections_8 (instr_638_sections_9 ++ (instr_638_sections_10 ++ (instr_638_sections_11)))).trans (appEq instr_638_dup_subs_8 ((splitDupSub instr_638_sections_9 (instr_638_sections_10 ++ (instr_638_sections_11))).trans (appEq instr_638_dup_subs_9 ((splitDupSub instr_638_sections_10 (instr_638_sections_11)).trans (appEq instr_638_dup_subs_10 instr_638_dup_subs_11))))))))))))))))))))))
theorem instr_638_body_gaps : bodySectionGaps instr_638 = [] := by decide +kernel

end PkLaw.Gen
