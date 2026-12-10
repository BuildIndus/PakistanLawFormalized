-- shard-weight: 31228 heavy=true
-- Generated shard pk-acts-05 by tools/generate.py from src-data/parse-cache.json.
-- Do not edit by hand.
-- Instruments: ACT-V-1898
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

-- ACT-V-1898: Code of Criminal Procedure (CrPC), 1898 (Under Review)
def instr_110_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:Advocate General", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:bailable offence", .inForce⟩, ⟨"def:non-bailable offence", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:charge", .inForce⟩, ⟨"1/d", .omitted⟩, ⟨"1/e", .omitted⟩, ⟨"1/f", .inForce⟩, ⟨"def:cognizable offence", .inForce⟩, ⟨"def:cognizable case", .inForce⟩, ⟨"1/g", .omitted⟩, ⟨"1/h", .inForce⟩, ⟨"def:Complaint", .inForce⟩, ⟨"1/i", .omitted⟩, ⟨"1/j", .inForce⟩, ⟨"def:High Court.", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"def:inquiry", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"def:investigation", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"def:judicial proceeding", .inForce⟩, ⟨"1/ma", .inForce⟩, ⟨"def:Magistrate", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"def:non-cognizable offence", .inForce⟩, ⟨"def:non-cognizable case", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"def:offence", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"def:officer incharge of a police-station", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"def:place", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"def:police-station", .inForce⟩, ⟨"1/t", .inForce⟩, ⟨"def:Public Prosecutor", .inForce⟩, ⟨"1/u", .inForce⟩, ⟨"def:sub-division", .inForce⟩, ⟨"1/v", .omitted⟩, ⟨"1/w", .omitted⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .omitted⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .omitted, []⟩,
   ⟨"body", "11", .omitted, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .omitted, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .omitted⟩, ⟨"5", .omitted⟩]⟩,
   ⟨"body", "14A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩, ⟨"2A", .omitted⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "18", .omitted, []⟩,
   ⟨"body", "19", .omitted, []⟩,
   ⟨"body", "20", .omitted, []⟩,
   ⟨"body", "21", .omitted, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "22A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"6/ii", .inForce⟩, ⟨"6/iii", .inForce⟩]⟩,
   ⟨"body", "22B", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩]⟩,
   ⟨"body", "23", .repealed, []⟩,
   ⟨"body", "24", .repealed, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .repealed, []⟩,
   ⟨"body", "27", .repealed, []⟩,
   ⟨"body", "28", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29A", .omitted, []⟩,
   ⟨"body", "29B", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "34A", .omitted, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, []⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "53A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "56", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, []⟩]
def instr_110_sections_1 : List Section :=
  [⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, []⟩,
   ⟨"body", "66", .inForce, []⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, []⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, []⟩,
   ⟨"body", "74", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "79", .inForce, []⟩,
   ⟨"body", "80", .inForce, []⟩,
   ⟨"body", "81", .inForce, []⟩,
   ⟨"body", "82", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "85", .inForce, []⟩,
   ⟨"body", "86", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "86A", .inForce, []⟩,
   ⟨"body", "87", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "88", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6A", .inForce⟩, ⟨"6A/prov", .inForce⟩, ⟨"6B", .inForce⟩, ⟨"6C", .inForce⟩, ⟨"6D", .inForce⟩, ⟨"6E", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "89", .inForce, []⟩,
   ⟨"body", "90", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, []⟩,
   ⟨"body", "92", .inForce, []⟩,
   ⟨"body", "93", .inForce, []⟩,
   ⟨"body", "93A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "93B", .inForce, []⟩,
   ⟨"body", "93C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "94", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "95", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "96", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "97", .inForce, []⟩,
   ⟨"body", "98", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "99", .inForce, []⟩,
   ⟨"body", "99A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "99B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "99C", .omitted, []⟩,
   ⟨"body", "99D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "99E", .inForce, []⟩,
   ⟨"body", "99F", .inForce, []⟩,
   ⟨"body", "99G", .inForce, []⟩,
   ⟨"body", "100", .inForce, []⟩,
   ⟨"body", "101", .inForce, []⟩,
   ⟨"body", "102", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "103", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "104", .inForce, []⟩,
   ⟨"body", "105", .inForce, []⟩,
   ⟨"body", "106", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "107", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "108", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "109", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "110", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "111", .repealed, []⟩,
   ⟨"body", "112", .inForce, []⟩,
   ⟨"body", "113", .inForce, []⟩,
   ⟨"body", "114", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "115", .inForce, []⟩,
   ⟨"body", "116", .inForce, []⟩,
   ⟨"body", "117", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "118", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "119", .inForce, []⟩,
   ⟨"body", "120", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "121", .inForce, []⟩,
   ⟨"body", "122", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "123", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"3B", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "124", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "125", .inForce, []⟩,
   ⟨"body", "126", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "126A", .inForce, []⟩,
   ⟨"body", "127", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "128", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "129", .inForce, []⟩,
   ⟨"body", "130", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "131", .inForce, []⟩,
   ⟨"body", "131A", .inForce, [⟨"1", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def instr_110_sections_2 : List Section :=
  [⟨"body", "132", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "132A", .inForce, [⟨"a", .inForce⟩, ⟨"def:armed forces", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"def:civil armed forces", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:soldier", .inForce⟩]⟩,
   ⟨"body", "133", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "134", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "135", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "136", .inForce, []⟩,
   ⟨"body", "137", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "138", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "139", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "139A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "140", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "141", .inForce, []⟩,
   ⟨"body", "142", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "143", .inForce, []⟩,
   ⟨"body", "144", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩]⟩,
   ⟨"body", "145", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "146", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "147", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "148", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "149", .inForce, []⟩,
   ⟨"body", "150", .inForce, []⟩,
   ⟨"body", "151", .inForce, []⟩,
   ⟨"body", "152", .inForce, []⟩,
   ⟨"body", "153", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "154", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "155", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "156", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "156A", .inForce, []⟩,
   ⟨"body", "156B", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "157", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "158", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "159", .inForce, []⟩,
   ⟨"body", "160", .inForce, []⟩,
   ⟨"body", "161", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "161A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "162", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "163", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "164", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "164A", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/expl", .inForce⟩]⟩,
   ⟨"body", "164B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "165", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "166", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "167", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩]⟩,
   ⟨"body", "168", .inForce, []⟩,
   ⟨"body", "169", .inForce, []⟩,
   ⟨"body", "170", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .omitted⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "171", .inForce, []⟩,
   ⟨"body", "172", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "173", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "174", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .omitted⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "174A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "175", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "176", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "177", .inForce, []⟩,
   ⟨"body", "178", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "179", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "180", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "181", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "182", .inForce, []⟩,
   ⟨"body", "183", .inForce, []⟩,
   ⟨"body", "184", .repealed, []⟩,
   ⟨"body", "185", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_110_sections_3 : List Section :=
  [⟨"body", "186", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "187", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "188", .inForce, []⟩,
   ⟨"body", "189", .inForce, []⟩,
   ⟨"body", "190", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "191", .inForce, []⟩,
   ⟨"body", "192", .inForce, []⟩,
   ⟨"body", "193", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "194", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "195", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4", .omitted⟩, ⟨"5", .omitted⟩, ⟨"6", .omitted⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "196", .inForce, []⟩,
   ⟨"body", "196A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "196B", .inForce, []⟩,
   ⟨"body", "197", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩]⟩,
   ⟨"body", "198", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "198A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "199", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "199A", .inForce, []⟩,
   ⟨"body", "199B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "200", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/aa", .inForce⟩, ⟨"1/b", .omitted⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "201", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "202", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "203", .inForce, []⟩,
   ⟨"body", "203A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "203B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "203C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "204", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "205", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "221", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩]⟩,
   ⟨"body", "222", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "223", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "224", .inForce, []⟩,
   ⟨"body", "225", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "226", .omitted, []⟩,
   ⟨"body", "227", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "228", .inForce, []⟩,
   ⟨"body", "229", .inForce, []⟩,
   ⟨"body", "230", .inForce, []⟩,
   ⟨"body", "231", .inForce, []⟩,
   ⟨"body", "232", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "233", .inForce, []⟩,
   ⟨"body", "234", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "235", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/j", .inForce⟩, ⟨"4/k", .inForce⟩, ⟨"4/l", .inForce⟩, ⟨"4/m", .inForce⟩]⟩,
   ⟨"body", "236", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "237", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "238", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "239", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "240", .inForce, []⟩,
   ⟨"body", "241", .inForce, []⟩,
   ⟨"body", "241A", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "242", .inForce, []⟩,
   ⟨"body", "243", .inForce, []⟩,
   ⟨"body", "244", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "244A", .inForce, []⟩,
   ⟨"body", "245", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "245A", .inForce, []⟩,
   ⟨"body", "246", .omitted, []⟩,
   ⟨"body", "247", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "248", .inForce, []⟩,
   ⟨"body", "249", .inForce, []⟩,
   ⟨"body", "249A", .inForce, []⟩,
   ⟨"body", "250", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2B", .inForce⟩, ⟨"2C", .inForce⟩, ⟨"2C/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .omitted⟩]⟩,
   ⟨"body", "250A", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_110_sections_4 : List Section :=
  [⟨"body", "260", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .omitted⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/jj", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "261", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "262", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "263", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"body", "264", .inForce, []⟩,
   ⟨"body", "265", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "265A", .inForce, []⟩,
   ⟨"body", "265B", .inForce, []⟩,
   ⟨"body", "265C", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "265D", .inForce, []⟩,
   ⟨"body", "265E", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "265F", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "265G", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "265H", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "265I", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "265J", .inForce, []⟩,
   ⟨"body", "265K", .inForce, []⟩,
   ⟨"body", "265L", .inForce, []⟩,
   ⟨"body", "265M", .inForce, []⟩,
   ⟨"body", "265N", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "266", .omitted, []⟩,
   ⟨"body", "267", .omitted, []⟩,
   ⟨"body", "268", .omitted, []⟩,
   ⟨"body", "269", .omitted, []⟩,
   ⟨"body", "270", .omitted, []⟩,
   ⟨"body", "271", .omitted, []⟩,
   ⟨"body", "272", .omitted, []⟩,
   ⟨"body", "273", .omitted, []⟩,
   ⟨"body", "274", .omitted, []⟩,
   ⟨"body", "275", .omitted, []⟩,
   ⟨"body", "276", .omitted, []⟩,
   ⟨"body", "277", .omitted, []⟩,
   ⟨"body", "278", .omitted, []⟩,
   ⟨"body", "279", .omitted, []⟩,
   ⟨"body", "280", .omitted, []⟩,
   ⟨"body", "281", .omitted, []⟩,
   ⟨"body", "282", .omitted, []⟩,
   ⟨"body", "283", .omitted, []⟩,
   ⟨"body", "284", .omitted, []⟩,
   ⟨"body", "285", .omitted, []⟩,
   ⟨"body", "286", .omitted, []⟩,
   ⟨"body", "287", .omitted, []⟩,
   ⟨"body", "288", .omitted, []⟩,
   ⟨"body", "289", .omitted, []⟩,
   ⟨"body", "290", .omitted, []⟩,
   ⟨"body", "291", .omitted, []⟩,
   ⟨"body", "292", .omitted, []⟩,
   ⟨"body", "293", .omitted, []⟩,
   ⟨"body", "294", .omitted, []⟩,
   ⟨"body", "295", .omitted, []⟩,
   ⟨"body", "296", .omitted, []⟩,
   ⟨"body", "297", .omitted, []⟩,
   ⟨"body", "298", .omitted, []⟩,
   ⟨"body", "299", .omitted, []⟩,
   ⟨"body", "300", .omitted, []⟩,
   ⟨"body", "301", .omitted, []⟩,
   ⟨"body", "302", .omitted, []⟩,
   ⟨"body", "303", .omitted, []⟩,
   ⟨"body", "304", .omitted, []⟩,
   ⟨"body", "305", .omitted, []⟩,
   ⟨"body", "306", .omitted, []⟩,
   ⟨"body", "307", .omitted, []⟩,
   ⟨"body", "308", .omitted, []⟩,
   ⟨"body", "309", .omitted, []⟩,
   ⟨"body", "310", .omitted, []⟩,
   ⟨"body", "311", .omitted, []⟩,
   ⟨"body", "312", .omitted, []⟩,
   ⟨"body", "313", .omitted, []⟩,
   ⟨"body", "314", .omitted, []⟩,
   ⟨"body", "315", .omitted, []⟩,
   ⟨"body", "316", .omitted, []⟩,
   ⟨"body", "317", .omitted, []⟩,
   ⟨"body", "318", .omitted, []⟩,
   ⟨"body", "319", .omitted, []⟩,
   ⟨"body", "320", .omitted, []⟩,
   ⟨"body", "321", .omitted, []⟩,
   ⟨"body", "322", .omitted, []⟩,
   ⟨"body", "323", .omitted, []⟩,
   ⟨"body", "324", .omitted, []⟩,
   ⟨"body", "325", .omitted, []⟩,
   ⟨"body", "326", .omitted, []⟩,
   ⟨"body", "327", .omitted, []⟩,
   ⟨"body", "328", .omitted, []⟩,
   ⟨"body", "329", .omitted, []⟩,
   ⟨"body", "330", .omitted, []⟩,
   ⟨"body", "331", .omitted, []⟩,
   ⟨"body", "332", .omitted, []⟩,
   ⟨"body", "333", .omitted, []⟩,
   ⟨"body", "334", .omitted, []⟩,
   ⟨"body", "335", .omitted, []⟩,
   ⟨"body", "336", .omitted, []⟩,
   ⟨"body", "337", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1A/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .omitted⟩]⟩,
   ⟨"body", "338", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "339", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "339A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "340", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩]⟩,
   ⟨"body", "341", .inForce, []⟩,
   ⟨"body", "342", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "343", .inForce, []⟩,
   ⟨"body", "344", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "344A", .inForce, []⟩,
   ⟨"body", "345", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5A", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "346", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "347", .inForce, []⟩,
   ⟨"body", "348", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "349", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "350", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "350A", .inForce, []⟩,
   ⟨"body", "351", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "352", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "353", .inForce, []⟩,
   ⟨"body", "354", .inForce, []⟩,
   ⟨"body", "355", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "356", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩]
def instr_110_sections_5 : List Section :=
  [⟨"body", "357", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "358", .inForce, []⟩,
   ⟨"body", "359", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "360", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "361", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "362", .omitted, []⟩,
   ⟨"body", "363", .inForce, []⟩,
   ⟨"body", "364", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "365", .inForce, []⟩,
   ⟨"body", "366", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "367", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "368", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "369", .inForce, []⟩,
   ⟨"body", "370", .omitted, []⟩,
   ⟨"body", "371", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "372", .inForce, []⟩,
   ⟨"body", "373", .inForce, []⟩,
   ⟨"body", "374", .inForce, []⟩,
   ⟨"body", "375", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "376", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "377", .inForce, []⟩,
   ⟨"body", "378", .inForce, []⟩,
   ⟨"body", "379", .inForce, []⟩,
   ⟨"body", "380", .inForce, []⟩,
   ⟨"body", "381", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "382", .inForce, []⟩,
   ⟨"body", "382A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "382B", .inForce, []⟩,
   ⟨"body", "382C", .inForce, []⟩,
   ⟨"body", "383", .inForce, []⟩,
   ⟨"body", "384", .inForce, []⟩,
   ⟨"body", "385", .inForce, []⟩,
   ⟨"body", "386", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "387", .inForce, []⟩,
   ⟨"body", "388", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "389", .inForce, []⟩,
   ⟨"body", "390", .inForce, []⟩,
   ⟨"body", "391", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "392", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "393", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "394", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "395", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "396", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "397", .inForce, []⟩,
   ⟨"body", "398", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "399", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "400", .inForce, []⟩,
   ⟨"body", "401", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5A", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "402", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "402A", .inForce, []⟩,
   ⟨"body", "402B", .inForce, []⟩,
   ⟨"body", "402C", .inForce, []⟩,
   ⟨"body", "402D", .inForce, []⟩,
   ⟨"body", "403", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/expl", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"5/g", .inForce⟩]⟩,
   ⟨"body", "404", .inForce, []⟩,
   ⟨"body", "405", .inForce, []⟩,
   ⟨"body", "406", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "406A", .inForce, []⟩,
   ⟨"body", "407", .omitted, []⟩,
   ⟨"body", "408", .inForce, [⟨"a", .omitted⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "409", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "410", .inForce, []⟩,
   ⟨"body", "411", .omitted, []⟩,
   ⟨"body", "411A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "412", .inForce, []⟩,
   ⟨"body", "413", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "414", .inForce, []⟩,
   ⟨"body", "414A", .inForce, []⟩,
   ⟨"body", "415", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "415A", .inForce, []⟩,
   ⟨"body", "416", .repealed, []⟩,
   ⟨"body", "417", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "418", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "419", .inForce, []⟩,
   ⟨"body", "420", .inForce, []⟩,
   ⟨"body", "421", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "422", .inForce, []⟩,
   ⟨"body", "423", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "424", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "425", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "426", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1A/a", .inForce⟩, ⟨"1A/b", .inForce⟩, ⟨"1A/c", .inForce⟩, ⟨"1A/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2B", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "427", .inForce, []⟩,
   ⟨"body", "428", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "429", .inForce, []⟩,
   ⟨"body", "430", .inForce, []⟩,
   ⟨"body", "431", .inForce, []⟩,
   ⟨"body", "432", .omitted, []⟩,
   ⟨"body", "433", .omitted, []⟩,
   ⟨"body", "434", .omitted, []⟩,
   ⟨"body", "435", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .omitted⟩, ⟨"4", .omitted⟩]⟩]
def instr_110_sections_6 : List Section :=
  [⟨"body", "436", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "437", .omitted, []⟩,
   ⟨"body", "438", .omitted, []⟩,
   ⟨"body", "439", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "439A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "440", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "441", .omitted, []⟩,
   ⟨"body", "442", .inForce, []⟩,
   ⟨"body", "464", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "465", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "466", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "467", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "468", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "469", .inForce, []⟩,
   ⟨"body", "470", .inForce, []⟩,
   ⟨"body", "471", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .omitted⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "472", .repealed, []⟩,
   ⟨"body", "473", .inForce, []⟩,
   ⟨"body", "474", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "475", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "476", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "476A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "476B", .omitted, []⟩,
   ⟨"body", "477", .omitted, []⟩,
   ⟨"body", "478", .omitted, []⟩,
   ⟨"body", "479", .omitted, []⟩,
   ⟨"body", "480", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "481", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "482", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "483", .inForce, []⟩,
   ⟨"body", "484", .inForce, []⟩,
   ⟨"body", "485", .inForce, []⟩,
   ⟨"body", "486", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "487", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "491", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1A/a", .inForce⟩, ⟨"1A/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "491A", .omitted, []⟩,
   ⟨"body", "492", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "493", .inForce, []⟩,
   ⟨"body", "494", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "495", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "496", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "497", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "498", .inForce, []⟩,
   ⟨"body", "498A", .inForce, []⟩,
   ⟨"body", "499", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "500", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "501", .inForce, []⟩,
   ⟨"body", "502", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "503", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩, ⟨"2A", .inForce⟩, ⟨"2B", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "504", .omitted, []⟩,
   ⟨"body", "505", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "506", .inForce, []⟩,
   ⟨"body", "507", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "508", .inForce, []⟩,
   ⟨"body", "508A", .inForce, []⟩,
   ⟨"body", "509", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "510", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "511", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "512", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "513", .inForce, []⟩,
   ⟨"body", "514", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "514A", .inForce, []⟩,
   ⟨"body", "514B", .inForce, []⟩,
   ⟨"body", "515", .inForce, []⟩,
   ⟨"body", "516", .inForce, []⟩,
   ⟨"body", "516A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "517", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩]⟩,
   ⟨"body", "518", .inForce, []⟩,
   ⟨"body", "519", .inForce, []⟩,
   ⟨"body", "520", .inForce, []⟩,
   ⟨"body", "521", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "522", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "522A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "523", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "524", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "525", .inForce, []⟩,
   ⟨"body", "526", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/e/i", .inForce⟩, ⟨"1/e/ii", .inForce⟩, ⟨"1/e/iii", .inForce⟩, ⟨"1/e/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6A", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "526A", .inForce, []⟩,
   ⟨"body", "527", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def instr_110_sections_7 : List Section :=
  [⟨"body", "528", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"1C", .inForce⟩, ⟨"2", .omitted⟩, ⟨"3", .omitted⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .omitted⟩]⟩,
   ⟨"body", "528A", .omitted, []⟩,
   ⟨"body", "529", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "530", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .omitted⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩]⟩,
   ⟨"body", "531", .inForce, []⟩,
   ⟨"body", "532", .omitted, []⟩,
   ⟨"body", "533", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "534", .omitted, []⟩,
   ⟨"body", "535", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "536", .omitted, []⟩,
   ⟨"body", "537", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "538", .inForce, []⟩,
   ⟨"body", "539", .inForce, []⟩,
   ⟨"body", "539A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "539B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "540", .inForce, []⟩,
   ⟨"body", "540A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "541", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "542", .repealed, []⟩,
   ⟨"body", "543", .inForce, []⟩,
   ⟨"body", "544", .inForce, []⟩,
   ⟨"body", "544A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "545", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "546", .inForce, []⟩,
   ⟨"body", "546A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "547", .inForce, []⟩,
   ⟨"body", "548", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "549", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "550", .inForce, []⟩,
   ⟨"body", "551", .inForce, []⟩,
   ⟨"body", "552", .inForce, []⟩,
   ⟨"body", "553", .repealed, []⟩,
   ⟨"body", "554", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "555", .inForce, []⟩,
   ⟨"body", "556", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "557", .inForce, []⟩,
   ⟨"body", "558", .inForce, []⟩,
   ⟨"body", "559", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "560", .inForce, []⟩,
   ⟨"body", "561", .repealed, []⟩,
   ⟨"body", "561A", .inForce, []⟩,
   ⟨"body", "562", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "563", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "564", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "565", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .omitted⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch2", "295B", .inForce, []⟩,
   ⟨"sch2", "295C", .inForce, [⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩, ⟨"d/iv", .inForce⟩, ⟨"d/v", .inForce⟩, ⟨"d/vi", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩, ⟨"d/iv", .inForce⟩, ⟨"d/v", .inForce⟩, ⟨"d/vi", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/khata", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"sch3", "100", .inForce, [⟨"3A", .inForce⟩, ⟨"3AB", .inForce⟩, ⟨"3AC", .inForce⟩, ⟨"3AD", .inForce⟩, ⟨"3AE", .inForce⟩, ⟨"3F", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6A", .inForce⟩, ⟨"6AB", .inForce⟩]⟩,
   ⟨"sch3", "143", .inForce, [⟨"6AC", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7A", .inForce⟩, ⟨"7AA", .inForce⟩, ⟨"7B", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8A", .inForce⟩, ⟨"8AB", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9A", .omitted⟩, ⟨"10", .omitted⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"12A", .inForce⟩, ⟨"12AB", .inForce⟩, ⟨"12B", .omitted⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩]⟩,
   ⟨"sch4", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch4", "partI/1", .inForce, []⟩,
   ⟨"sch4", "partI/7", .inForce, []⟩,
   ⟨"sch4", "partI/8", .inForce, []⟩,
   ⟨"sch4", "partI/1", .inForce, []⟩,
   ⟨"sch4", "partI/2", .inForce, []⟩,
   ⟨"sch4", "partI/3", .inForce, []⟩,
   ⟨"sch4", "partI/4", .inForce, []⟩,
   ⟨"sch4", "partI/5", .inForce, []⟩,
   ⟨"sch4", "partI/1", .inForce, []⟩,
   ⟨"sch4", "partI/2", .inForce, []⟩]
def instr_110_sections : List Section :=
  instr_110_sections_0 ++ (instr_110_sections_1 ++ (instr_110_sections_2 ++ (instr_110_sections_3 ++ (instr_110_sections_4 ++ (instr_110_sections_5 ++ (instr_110_sections_6 ++ (instr_110_sections_7)))))))
def instr_110_defs : List String :=
  ["Advocate General", "bailable offence", "non-bailable offence", "charge", "cognizable offence", "cognizable case", "Complaint", "High Court.", "inquiry", "investigation", "judicial proceeding", "Magistrate", "non-cognizable offence", "non-cognizable case", "offence", "officer incharge of a police-station", "place", "police-station", "Public Prosecutor", "sub-division", "armed forces", "civil armed forces", "soldier"]
def instr_110_internalRefs_0 : List InternalRef :=
  [⟨"body:4", "12", "", 11, 2, "body"⟩, ⟨"body:4", "14", "", 13, 5, "body"⟩, ⟨"body:4", "492", "", 516, 2, "body"⟩, ⟨"body:17", "12", "", 11, 2, "body"⟩, ⟨"body:17", "14", "", 13, 5, "body"⟩, ⟨"body:17", "15", "", 15, 2, "body"⟩, ⟨"body:17", "16", "", 16, 5, "body"⟩, ⟨"body:22A", "54", "", 60, 3, "body"⟩, ⟨"body:22A", "55", "", 61, 5, "body"⟩, ⟨"body:22A", "22A", "1", 23, 0, "body"⟩, ⟨"body:22A", "22A", "3", 23, 2, "body"⟩, ⟨"body:22B", "22B", "a", 24, 0, "body"⟩, ⟨"body:30", "28", "", 30, 3, "body"⟩, ⟨"body:30", "29", "", 31, 2, "body"⟩, ⟨"body:33", "32", "", 36, 6, "body"⟩, ⟨"body:34", "30", "", 34, 0, "body"⟩, ⟨"body:48", "47", "", 52, 0, "body"⟩, ⟨"body:53A", "173", "", 199, 9, "body"⟩, ⟨"body:53A", "53A", "1", 59, 0, "body"⟩, ⟨"body:53A", "53A", "2", 59, 1, "body"⟩, ⟨"body:53A", "53A", "1", 59, 0, "body"⟩, ⟨"body:53A", "53A", "2", 59, 1, "body"⟩, ⟨"body:54", "565", "3", 603, 4, "body"⟩, ⟨"body:59", "54", "", 60, 3, "body"⟩, ⟨"body:59", "57", "", 63, 4, "body"⟩, ⟨"body:61", "167", "", 193, 9, "body"⟩, ⟨"body:67", "47", "", 52, 0, "body"⟩, ⟨"body:67", "48", "", 53, 0, "body"⟩, ⟨"body:67", "49", "", 54, 0, "body"⟩, ⟨"body:67", "66", "", 72, 0, "body"⟩, ⟨"body:71", "69", "", 75, 3, "body"⟩, ⟨"body:71", "70", "", 76, 0, "body"⟩, ⟨"body:72", "69", "", 75, 3, "body"⟩, ⟨"body:74", "69", "", 75, 3, "body"⟩, ⟨"body:74", "70", "", 76, 0, "body"⟩, ⟨"body:78", "76", "", 82, 6, "body"⟩, ⟨"body:81", "76", "", 82, 6, "body"⟩, ⟨"body:85", "76", "", 82, 6, "body"⟩, ⟨"body:86", "76", "", 82, 6, "body"⟩, ⟨"body:86A", "85", "", 91, 0, "body"⟩, ⟨"body:88", "87", "", 94, 6, "body"⟩, ⟨"body:88", "88", "6A", 95, 14, "body"⟩, ⟨"body:88", "88", "2", 95, 1, "body"⟩, ⟨"body:88", "88", "6A", 95, 14, "body"⟩, ⟨"body:88", "88", "6A", 95, 14, "body"⟩, ⟨"body:89", "88", "7", 95, 20, "body"⟩, ⟨"body:93A", "74", "", 80, 2, "body"⟩, ⟨"body:93B", "82", "", 88, 1, "body"⟩, ⟨"body:93C", "85", "", 91, 0, "body"⟩, ⟨"body:93C", "86", "", 92, 3, "body"⟩, ⟨"body:96", "94", "", 104, 6, "body"⟩, ⟨"body:96", "95", "1", 105, 0, "body"⟩, ⟨"body:99A", "99A", "1", 110, 0, "body"⟩, ⟨"body:99B", "99A", "", 110, 4, "body"⟩, ⟨"body:99B", "99A", "1", 110, 0, "body"⟩, ⟨"body:99B", "99B", "1", 111, 0, "body"⟩, ⟨"body:99D", "99A", "1", 110, 0, "body"⟩, ⟨"body:99G", "99A", "", 110, 4, "body"⟩, ⟨"body:99G", "99B", "", 111, 4, "body"⟩, ⟨"body:101", "43", "", 48, 0, "body"⟩, ⟨"body:101", "75", "", 81, 2, "body"⟩, ⟨"body:101", "77", "", 83, 2, "body"⟩, ⟨"body:101", "79", "", 85, 0, "body"⟩, ⟨"body:101", "82", "", 88, 1, "body"⟩, ⟨"body:101", "83", "", 89, 2, "body"⟩, ⟨"body:101", "84", "", 90, 3, "body"⟩, ⟨"body:101", "96", "", 106, 2, "body"⟩, ⟨"body:101", "98", "", 108, 13, "body"⟩, ⟨"body:101", "99A", "", 110, 4, "body"⟩, ⟨"body:101", "100", "", 117, 0, "body"⟩, ⟨"body:102", "48", "", 53, 0, "body"⟩, ⟨"body:102", "52", "", 57, 0, "body"⟩, ⟨"body:103", "102", "3", 119, 2, "body"⟩, ⟨"body:107", "107", "1", 124, 0, "body"⟩, ⟨"body:107", "107", "1", 124, 0, "body"⟩, ⟨"body:107", "107", "3", 124, 2, "body"⟩, ⟨"body:112", "107", "", 124, 4, "body"⟩, ⟨"body:112", "108", "", 125, 3, "body"⟩, ⟨"body:112", "109", "", 126, 2, "body"⟩, ⟨"body:112", "110", "", 127, 6, "body"⟩, ⟨"body:115", "114", "", 131, 1, "body"⟩, ⟨"body:115", "112", "", 129, 0, "body"⟩, ⟨"body:117", "112", "", 129, 0, "body"⟩, ⟨"body:117", "113", "", 130, 0, "body"⟩, ⟨"body:117", "114", "", 131, 1, "body"⟩, ⟨"body:117", "108", "", 125, 3, "body"⟩, ⟨"body:117", "109", "", 126, 2, "body"⟩, ⟨"body:117", "110", "", 127, 6, "body"⟩, ⟨"body:117", "112", "", 129, 0, "body"⟩, ⟨"body:117", "117", "1", 134, 0, "body"⟩, ⟨"body:118", "112", "", 129, 0, "body"⟩, ⟨"body:119", "117", "", 134, 8, "body"⟩, ⟨"body:120", "106", "", 123, 3, "body"⟩, ⟨"body:120", "118", "", 135, 1, "body"⟩, ⟨"body:122", "122", "1", 139, 0, "body"⟩, ⟨"body:123", "106", "", 123, 3, "body"⟩, ⟨"body:123", "118", "", 135, 1, "body"⟩, ⟨"body:123", "108", "", 125, 3, "body"⟩, ⟨"body:123", "109", "", 126, 2, "body"⟩, ⟨"body:123", "110", "", 127, 6, "body"⟩, ⟨"body:123", "123", "2", 140, 1, "body"⟩, ⟨"body:123", "123", "2", 140, 1, "body"⟩, ⟨"body:123", "123", "3", 140, 2, "body"⟩, ⟨"body:123", "123", "2", 140, 1, "body"⟩, ⟨"body:123", "123", "3A", 140, 4, "body"⟩, ⟨"body:124", "122", "", 139, 5, "body"⟩, ⟨"body:124", "124", "1", 141, 0, "body"⟩, ⟨"body:124", "124", "5", 141, 5, "body"⟩, ⟨"body:126A", "122", "3", 139, 3, "body"⟩, ⟨"body:126A", "126", "2", 143, 1, "body"⟩, ⟨"body:126A", "121", "", 138, 0, "body"⟩, ⟨"body:126A", "122", "", 139, 5, "body"⟩, ⟨"body:126A", "123", "", 140, 9, "body"⟩, ⟨"body:126A", "124", "", 141, 7, "body"⟩, ⟨"body:126A", "106", "", 123, 3, "body"⟩, ⟨"body:126A", "118", "", 135, 1, "body"⟩, ⟨"body:131A", "46", "", 51, 3, "body"⟩, ⟨"body:131A", "49", "", 54, 0, "body"⟩, ⟨"body:131A", "53", "", 58, 0, "body"⟩, ⟨"body:131A", "54", "", 60, 3, "body"⟩, ⟨"body:131A", "55", "1/a", 61, 1, "body"⟩, ⟨"body:131A", "55", "1/c", 61, 3, "body"⟩, ⟨"body:131A", "58", "", 64, 1, "body"⟩, ⟨"body:131A", "61", "", 67, 0, "body"⟩, ⟨"body:131A", "64", "", 70, 0, "body"⟩, ⟨"body:131A", "67", "", 73, 0, "body"⟩, ⟨"body:131A", "102", "", 119, 3, "body"⟩, ⟨"body:131A", "103", "", 120, 5, "body"⟩, ⟨"body:131A", "131A", "1", 150, 0, "body"⟩, ⟨"body:132", "131", "", 149, 0, "body"⟩, ⟨"body:132", "128", "", 146, 1, "body"⟩, ⟨"body:132", "130", "", 148, 2, "body"⟩, ⟨"body:132", "131A", "", 150, 5, "body"⟩, ⟨"body:132A", "132A", "a", 152, 0, "body"⟩, ⟨"body:136", "135", "", 155, 2, "body"⟩, ⟨"body:138", "135", "", 155, 2, "body"⟩, ⟨"body:139A", "133", "", 153, 3, "body"⟩, ⟨"body:139A", "137", "", 157, 3, "body"⟩, ⟨"body:139A", "138", "", 158, 5, "body"⟩, ⟨"body:139A", "137", "", 157, 3, "body"⟩, ⟨"body:139A", "138", "", 158, 5, "body"⟩, ⟨"body:139A", "138", "", 158, 5, "body"⟩, ⟨"body:139A", "139A", "1", 160, 0, "body"⟩, ⟨"body:140", "136", "", 156, 0, "body"⟩, ⟨"body:140", "137", "", 157, 3, "body"⟩, ⟨"body:140", "139", "", 159, 2, "body"⟩, ⟨"body:141", "140", "", 161, 3, "body"⟩, ⟨"body:142", "133", "", 153, 3, "body"⟩, ⟨"body:144", "134", "", 154, 2, "body"⟩, ⟨"body:144", "144", "1", 165, 0, "body"⟩, ⟨"body:144", "144", "2", 165, 1, "body"⟩, ⟨"body:144", "144", "3", 165, 2, "body"⟩, ⟨"body:144", "144", "4", 165, 3, "body"⟩, ⟨"body:144", "144", "5", 165, 4, "body"⟩, ⟨"body:144", "144", "6", 165, 5, "body"⟩, ⟨"body:145", "107", "", 124, 4, "body"⟩, ⟨"body:145", "145", "1", 166, 0, "body"⟩, ⟨"body:145", "145", "4", 166, 3, "body"⟩, ⟨"body:145", "145", "4", 166, 3, "body"⟩, ⟨"body:147", "145", "2", 166, 1, "body"⟩, ⟨"body:147", "145", "", 166, 11, "body"⟩, ⟨"body:148", "145", "", 166, 11, "body"⟩, ⟨"body:148", "146", "", 167, 4, "body"⟩, ⟨"body:148", "147", "", 168, 5, "body"⟩, ⟨"body:156", "190", "", 217, 5, "body"⟩, ⟨"body:156", "156", "1", 177, 0, "body"⟩, ⟨"body:156", "156", "2", 177, 1, "body"⟩, ⟨"body:156", "156", "3", 177, 2, "body"⟩, ⟨"body:157", "157", "1", 180, 0, "body"⟩, ⟨"body:158", "157", "", 180, 4, "body"⟩, ⟨"body:161A", "161A", "1", 185, 0, "body"⟩, ⟨"body:164", "364", "", 397, 4, "body"⟩, ⟨"body:164A", "173", "1/a", 199, 1, "body"⟩, ⟨"body:164A", "164A", "1", 189, 0, "body"⟩, ⟨"body:164A", "164A", "2", 189, 2, "body"⟩, ⟨"body:164A", "164A", "2", 189, 2, "body"⟩, ⟨"body:164A", "164A", "1", 189, 0, "body"⟩, ⟨"body:164A", "164A", "4", 189, 10, "body"⟩, ⟨"body:164B", "164A", "", 189, 15, "body"⟩, ⟨"body:164B", "164B", "1", 190, 0, "body"⟩, ⟨"body:165", "102", "", 119, 3, "body"⟩, ⟨"body:165", "103", "", 120, 5, "body"⟩, ⟨"body:165", "165", "1", 191, 0, "body"⟩, ⟨"body:165", "165", "1", 191, 0, "body"⟩, ⟨"body:165", "165", "3", 191, 5, "body"⟩, ⟨"body:166", "165", "", 191, 9, "body"⟩, ⟨"body:166", "165", "", 191, 9, "body"⟩, ⟨"body:166", "103", "", 120, 5, "body"⟩, ⟨"body:166", "166", "1", 192, 0, "body"⟩, ⟨"body:166", "166", "3", 192, 2, "body"⟩, ⟨"body:166", "166", "4", 192, 3, "body"⟩, ⟨"body:167", "61", "", 67, 0, "body"⟩, ⟨"body:167", "60", "", 66, 0, "body"⟩, ⟨"body:167", "61", "", 67, 0, "body"⟩, ⟨"body:167", "167", "2", 193, 1, "body"⟩, ⟨"body:167", "167", "1", 193, 0, "body"⟩, ⟨"body:167", "167", "1", 193, 0, "body"⟩, ⟨"body:171", "170", "", 196, 5, "body"⟩, ⟨"body:173", "158", "", 181, 2, "body"⟩, ⟨"body:173", "173", "1", 199, 0, "body"⟩]
def instr_110_internalRefs_1 : List InternalRef :=
  [⟨"body:174A", "174A", "1", 201, 0, "body"⟩, ⟨"body:174A", "174A", "1", 201, 0, "body"⟩, ⟨"body:175", "174", "", 200, 8, "body"⟩, ⟨"body:178", "177", "", 204, 0, "body"⟩, ⟨"body:178", "526", "", 556, 19, "body"⟩, ⟨"body:187", "186", "", 213, 2, "body"⟩, ⟨"body:195", "195", "1/b", 222, 2, "body"⟩, ⟨"body:195", "195", "1/c", 222, 3, "body"⟩, ⟨"body:195", "195", "1", 222, 0, "body"⟩, ⟨"body:195", "195", "1/a", 222, 1, "body"⟩, ⟨"body:196A", "195", "4", 222, 9, "body"⟩, ⟨"body:196B", "155", "3", 176, 2, "body"⟩, ⟨"body:198A", "198", "", 227, 1, "body"⟩, ⟨"body:198A", "198A", "1", 228, 0, "body"⟩, ⟨"body:198A", "198A", "1", 228, 0, "body"⟩, ⟨"body:198A", "198A", "1", 228, 0, "body"⟩, ⟨"body:199", "199B", "1", 231, 0, "body"⟩, ⟨"body:199A", "198", "", 227, 1, "body"⟩, ⟨"body:199A", "199", "", 229, 3, "body"⟩, ⟨"body:199B", "198", "", 227, 1, "body"⟩, ⟨"body:199B", "199", "", 229, 3, "body"⟩, ⟨"body:199B", "199B", "1", 231, 0, "body"⟩, ⟨"body:200", "192", "", 219, 0, "body"⟩, ⟨"body:200", "192", "", 219, 0, "body"⟩, ⟨"body:200", "344", "", 375, 3, "body"⟩, ⟨"body:200", "200", "2", 232, 6, "body"⟩, ⟨"body:202", "200", "", 232, 7, "body"⟩, ⟨"body:202", "202", "1", 234, 0, "body"⟩, ⟨"body:203", "202", "", 234, 5, "body"⟩, ⟨"body:203B", "203B", "2", 237, 1, "body"⟩, ⟨"body:203C", "203A", "", 236, 7, "body"⟩, ⟨"body:204", "90", "", 97, 2, "body"⟩, ⟨"body:223", "221", "", 241, 11, "body"⟩, ⟨"body:223", "222", "", 242, 3, "body"⟩, ⟨"body:228", "227", "", 247, 2, "body"⟩, ⟨"body:235", "235", "1", 255, 0, "body"⟩, ⟨"body:235", "235", "2", 255, 1, "body"⟩, ⟨"body:235", "235", "3", 255, 2, "body"⟩, ⟨"body:237", "236", "", 256, 2, "body"⟩, ⟨"body:238", "406", "", 446, 1, "body"⟩, ⟨"body:238", "406", "", 446, 1, "body"⟩, ⟨"body:241A", "161", "", 184, 4, "body"⟩, ⟨"body:241A", "204", "", 239, 3, "body"⟩, ⟨"body:244A", "164", "", 188, 4, "body"⟩, ⟨"body:245", "244", "", 265, 5, "body"⟩, ⟨"body:245", "349", "", 381, 4, "body"⟩, ⟨"body:245A", "221", "7", 241, 6, "body"⟩, ⟨"body:245A", "243", "", 264, 0, "body"⟩, ⟨"body:245A", "245", "2", 267, 1, "body"⟩, ⟨"body:250", "250", "2", 274, 1, "body"⟩, ⟨"body:250", "250", "2A", 274, 2, "body"⟩, ⟨"body:250", "250", "2", 274, 1, "body"⟩, ⟨"body:250", "250", "3", 274, 6, "body"⟩, ⟨"body:250A", "250A", "1", 275, 0, "body"⟩, ⟨"body:264", "263", "", 279, 10, "body"⟩, ⟨"body:265", "263", "", 279, 10, "body"⟩, ⟨"body:265", "264", "", 280, 0, "body"⟩, ⟨"body:265C", "161", "", 184, 4, "body"⟩, ⟨"body:265C", "164", "", 188, 4, "body"⟩, ⟨"body:265C", "161", "", 184, 4, "body"⟩, ⟨"body:265C", "164", "", 188, 4, "body"⟩, ⟨"body:265C", "204", "", 239, 3, "body"⟩, ⟨"body:265C", "200", "", 232, 7, "body"⟩, ⟨"body:265C", "202", "", 234, 5, "body"⟩, ⟨"body:265H", "265I", "", 290, 2, "body"⟩, ⟨"body:265I", "221", "7", 241, 6, "body"⟩, ⟨"body:265J", "164", "", 188, 4, "body"⟩, ⟨"body:337", "337", "1", 367, 0, "body"⟩, ⟨"body:337", "337", "2", 367, 4, "body"⟩, ⟨"body:339", "337", "", 367, 8, "body"⟩, ⟨"body:339", "3", "", 2, 2, "body"⟩, ⟨"body:339A", "339", "", 369, 4, "body"⟩, ⟨"body:342", "340", "2", 371, 1, "body"⟩, ⟨"body:343", "337", "", 367, 8, "body"⟩, ⟨"body:343", "338", "", 368, 1, "body"⟩, ⟨"body:345", "439", "", 483, 8, "body"⟩, ⟨"body:345", "439A", "", 484, 2, "body"⟩, ⟨"body:345", "345", "7", 377, 8, "body"⟩, ⟨"body:348", "348", "1", 380, 0, "body"⟩, ⟨"body:349", "106", "", 123, 3, "body"⟩, ⟨"body:349", "32", "", 36, 6, "body"⟩, ⟨"body:349", "33", "", 37, 5, "body"⟩, ⟨"body:349", "349", "1", 381, 0, "body"⟩, ⟨"body:349", "349", "1", 381, 0, "body"⟩, ⟨"body:350", "346", "", 378, 2, "body"⟩, ⟨"body:350", "349", "", 381, 4, "body"⟩, ⟨"body:350", "350", "1", 382, 0, "body"⟩, ⟨"body:350A", "15", "", 15, 2, "body"⟩, ⟨"body:350A", "16", "", 16, 5, "body"⟩, ⟨"body:352", "352", "1", 385, 0, "body"⟩, ⟨"body:352", "352", "2", 385, 2, "body"⟩, ⟨"body:352", "352", "2", 385, 2, "body"⟩, ⟨"body:355", "514", "", 540, 7, "body"⟩, ⟨"body:357", "356", "", 389, 5, "body"⟩, ⟨"body:358", "355", "", 388, 3, "body"⟩, ⟨"body:358", "356", "", 389, 5, "body"⟩, ⟨"body:358", "357", "", 390, 3, "body"⟩, ⟨"body:359", "356", "", 389, 5, "body"⟩, ⟨"body:359", "357", "", 390, 3, "body"⟩, ⟨"body:360", "356", "", 389, 5, "body"⟩, ⟨"body:360", "357", "", 390, 3, "body"⟩, ⟨"body:364", "263", "", 279, 10, "body"⟩, ⟨"body:366", "537", "", 569, 3, "body"⟩, ⟨"body:367", "118", "", 135, 1, "body"⟩, ⟨"body:367", "123", "3", 140, 2, "body"⟩, ⟨"body:376", "374", "", 407, 0, "body"⟩, ⟨"body:380", "562", "", 600, 7, "body"⟩, ⟨"body:382A", "383", "", 419, 0, "body"⟩, ⟨"body:382A", "391", "", 427, 5, "body"⟩, ⟨"body:382A", "476", "", 500, 11, "body"⟩, ⟨"body:382A", "381", "", 414, 1, "body"⟩, ⟨"body:383", "381", "", 414, 1, "body"⟩, ⟨"body:383", "382A", "", 416, 2, "body"⟩, ⟨"body:386", "386", "1/a", 422, 1, "body"⟩, ⟨"body:386", "386", "1/b", 422, 2, "body"⟩, ⟨"body:387", "386", "1/a", 422, 1, "body"⟩, ⟨"body:388", "388", "1", 424, 0, "body"⟩, ⟨"body:390", "391", "", 427, 5, "body"⟩, ⟨"body:395", "394", "", 430, 2, "body"⟩, ⟨"body:397", "123", "", 140, 9, "body"⟩, ⟨"body:398", "396", "", 432, 6, "body"⟩, ⟨"body:398", "397", "", 433, 0, "body"⟩, ⟨"body:402A", "401", "", 437, 9, "body"⟩, ⟨"body:402A", "402", "", 438, 2, "body"⟩, ⟨"body:402B", "401", "", 437, 9, "body"⟩, ⟨"body:402B", "402", "", 438, 2, "body"⟩, ⟨"body:402C", "401", "", 437, 9, "body"⟩, ⟨"body:402C", "402", "", 438, 2, "body"⟩, ⟨"body:402C", "402A", "", 439, 0, "body"⟩]
def instr_110_internalRefs_2 : List InternalRef :=
  [⟨"body:402C", "402B", "", 440, 0, "body"⟩, ⟨"body:402D", "401", "", 437, 9, "body"⟩, ⟨"body:402D", "402", "", 438, 2, "body"⟩, ⟨"body:402D", "402B", "", 440, 0, "body"⟩, ⟨"body:403", "188", "", 215, 0, "body"⟩, ⟨"body:403", "249", "", 272, 0, "body"⟩, ⟨"body:405", "89", "", 96, 0, "body"⟩, ⟨"body:406", "118", "", 135, 1, "body"⟩, ⟨"body:406", "123", "2", 140, 1, "body"⟩, ⟨"body:406", "123", "3A", 140, 4, "body"⟩, ⟨"body:406A", "122", "", 139, 5, "body"⟩, ⟨"body:408", "349", "", 381, 4, "body"⟩, ⟨"body:411A", "417", "", 461, 6, "body"⟩, ⟨"body:411A", "418", "", 462, 3, "body"⟩, ⟨"body:411A", "423", "2", 467, 5, "body"⟩, ⟨"body:411A", "527", "", 558, 3, "body"⟩, ⟨"body:411A", "411A", "1/b", 453, 2, "body"⟩, ⟨"body:411A", "411A", "1/c", 453, 3, "body"⟩, ⟨"body:411A", "411A", "1", 453, 0, "body"⟩, ⟨"body:414", "260", "", 276, 19, "body"⟩, ⟨"body:414A", "14A", "", 14, 2, "body"⟩, ⟨"body:415", "413", "", 455, 1, "body"⟩, ⟨"body:415", "414", "", 456, 0, "body"⟩, ⟨"body:417", "417", "4", 461, 4, "body"⟩, ⟨"body:417", "417", "2", 461, 1, "body"⟩, ⟨"body:417", "417", "2", 461, 1, "body"⟩, ⟨"body:417", "417", "1", 461, 0, "body"⟩, ⟨"body:421", "419", "", 463, 0, "body"⟩, ⟨"body:421", "420", "", 464, 0, "body"⟩, ⟨"body:421", "419", "", 463, 0, "body"⟩, ⟨"body:422", "411A", "2", 453, 4, "body"⟩, ⟨"body:422", "417", "", 461, 6, "body"⟩, ⟨"body:423", "411A", "2", 453, 4, "body"⟩, ⟨"body:423", "417", "", 461, 6, "body"⟩, ⟨"body:423", "106", "3", 123, 2, "body"⟩, ⟨"body:426", "382A", "", 416, 2, "body"⟩, ⟨"body:426", "426", "1", 470, 0, "body"⟩, ⟨"body:427", "411A", "2", 453, 4, "body"⟩, ⟨"body:427", "417", "", 461, 6, "body"⟩, ⟨"body:430", "417", "", 461, 6, "body"⟩, ⟨"body:431", "411A", "2", 453, 4, "body"⟩, ⟨"body:431", "417", "", 461, 6, "body"⟩, ⟨"body:436", "435", "", 479, 5, "body"⟩, ⟨"body:436", "203", "", 235, 0, "body"⟩, ⟨"body:436", "204", "3", 239, 2, "body"⟩, ⟨"body:436", "119", "", 136, 0, "body"⟩, ⟨"body:439", "338", "", 368, 1, "body"⟩, ⟨"body:439", "429", "", 473, 0, "body"⟩, ⟨"body:439", "439A", "", 484, 2, "body"⟩, ⟨"body:439A", "439", "", 483, 8, "body"⟩, ⟨"body:440", "439", "2", 483, 1, "body"⟩, ⟨"body:442", "425", "", 469, 2, "body"⟩, ⟨"body:464", "466", "", 490, 3, "body"⟩, ⟨"body:467", "464", "", 488, 3, "body"⟩, ⟨"body:467", "465", "", 489, 2, "body"⟩, ⟨"body:467", "466", "", 490, 3, "body"⟩, ⟨"body:468", "464", "", 488, 3, "body"⟩, ⟨"body:468", "465", "", 489, 2, "body"⟩, ⟨"body:468", "466", "", 490, 3, "body"⟩, ⟨"body:471", "466", "", 490, 3, "body"⟩, ⟨"body:471", "473", "", 497, 0, "body"⟩, ⟨"body:471", "474", "", 498, 2, "body"⟩, ⟨"body:473", "466", "", 490, 3, "body"⟩, ⟨"body:473", "468", "", 492, 2, "body"⟩, ⟨"body:474", "466", "", 490, 3, "body"⟩, ⟨"body:474", "471", "", 495, 5, "body"⟩, ⟨"body:475", "466", "", 490, 3, "body"⟩, ⟨"body:475", "471", "", 495, 5, "body"⟩, ⟨"body:475", "466", "", 490, 3, "body"⟩, ⟨"body:475", "468", "", 492, 2, "body"⟩, ⟨"body:475", "475", "1/b", 499, 2, "body"⟩, ⟨"body:476", "262", "2", 278, 1, "body"⟩, ⟨"body:476", "476", "1", 500, 0, "body"⟩, ⟨"body:476", "476", "2/a", 500, 2, "body"⟩, ⟨"body:476", "476", "2/b", 500, 3, "body"⟩, ⟨"body:476", "476", "1", 500, 0, "body"⟩, ⟨"body:482", "480", "", 506, 2, "body"⟩, ⟨"body:484", "480", "", 506, 2, "body"⟩, ⟨"body:484", "482", "", 508, 2, "body"⟩, ⟨"body:485", "480", "", 506, 2, "body"⟩, ⟨"body:485", "482", "", 508, 2, "body"⟩, ⟨"body:486", "480", "", 506, 2, "body"⟩, ⟨"body:486", "485", "", 511, 0, "body"⟩, ⟨"body:491", "491", "1/a", 514, 1, "body"⟩, ⟨"body:491", "491", "1/b", 514, 2, "body"⟩, ⟨"body:495", "494", "", 518, 2, "body"⟩, ⟨"body:496", "107", "4", 124, 3, "body"⟩, ⟨"body:496", "117", "3", 134, 2, "body"⟩, ⟨"body:497", "497", "1", 521, 0, "body"⟩, ⟨"body:497", "497", "2", 521, 4, "body"⟩, ⟨"body:498A", "497", "", 521, 8, "body"⟩, ⟨"body:498A", "498", "", 522, 0, "body"⟩, ⟨"body:500", "496", "", 520, 1, "body"⟩]
def instr_110_internalRefs_3 : List InternalRef :=
  [⟨"body:500", "497", "", 521, 8, "body"⟩, ⟨"body:503", "503", "2A", 528, 2, "body"⟩, ⟨"body:503", "503", "3", 528, 4, "body"⟩, ⟨"body:505", "503", "", 528, 6, "body"⟩, ⟨"body:507", "503", "", 528, 6, "body"⟩, ⟨"body:507", "506", "", 531, 0, "body"⟩, ⟨"body:508", "503", "", 528, 6, "body"⟩, ⟨"body:508", "506", "", 531, 0, "body"⟩, ⟨"body:508A", "503", "3", 528, 4, "body"⟩, ⟨"body:508A", "505", "", 530, 2, "body"⟩, ⟨"body:508A", "507", "", 532, 2, "body"⟩, ⟨"body:508A", "503", "", 528, 6, "body"⟩, ⟨"body:508A", "506", "", 531, 0, "body"⟩, ⟨"body:514", "106", "", 123, 3, "body"⟩, ⟨"body:514", "118", "", 135, 1, "body"⟩, ⟨"body:514A", "514", "", 540, 7, "body"⟩, ⟨"body:515", "514", "", 540, 7, "body"⟩, ⟨"body:517", "517", "4", 546, 3, "body"⟩, ⟨"body:517", "517", "1", 546, 0, "body"⟩, ⟨"body:518", "517", "", 546, 5, "body"⟩, ⟨"body:520", "517", "", 546, 5, "body"⟩, ⟨"body:520", "518", "", 547, 0, "body"⟩, ⟨"body:520", "519", "", 548, 0, "body"⟩, ⟨"body:522A", "522A", "1", 552, 0, "body"⟩, ⟨"body:522A", "522A", "1", 552, 0, "body"⟩, ⟨"body:522A", "522A", "2", 552, 1, "body"⟩, ⟨"body:523", "51", "", 56, 0, "body"⟩, ⟨"body:525", "523", "", 553, 2, "body"⟩, ⟨"body:525", "524", "", 554, 2, "body"⟩, ⟨"body:526", "197", "", 226, 5, "body"⟩, ⟨"body:528", "192", "2", 219, 0, "body"⟩, ⟨"body:528", "528", "1", 559, 0, "body"⟩, ⟨"body:528", "528", "1A", 559, 1, "body"⟩, ⟨"body:529", "98", "", 108, 13, "body"⟩, ⟨"body:529", "155", "", 176, 3, "body"⟩, ⟨"body:529", "176", "", 203, 2, "body"⟩, ⟨"body:529", "186", "", 213, 2, "body"⟩, ⟨"body:529", "192", "", 219, 0, "body"⟩, ⟨"body:529", "337", "", 367, 8, "body"⟩, ⟨"body:529", "338", "", 368, 1, "body"⟩, ⟨"body:529", "524", "", 554, 2, "body"⟩, ⟨"body:529", "525", "", 555, 0, "body"⟩, ⟨"body:529", "528", "", 559, 9, "body"⟩, ⟨"body:530", "88", "", 95, 21, "body"⟩, ⟨"body:530", "133", "", 153, 3, "body"⟩, ⟨"body:530", "143", "", 164, 0, "body"⟩, ⟨"body:530", "144", "", 165, 8, "body"⟩, ⟨"body:530", "190", "1", 217, 0, "body"⟩, ⟨"body:530", "349", "", 381, 4, "body"⟩, ⟨"body:530", "435", "", 479, 5, "body"⟩, ⟨"body:530", "515", "", 543, 0, "body"⟩, ⟨"body:530", "514", "", 540, 7, "body"⟩, ⟨"body:533", "164", "", 188, 4, "body"⟩, ⟨"body:533", "364", "", 397, 4, "body"⟩, ⟨"body:537", "173", "", 199, 9, "body"⟩, ⟨"body:539A", "539", "", 571, 0, "body"⟩, ⟨"body:541", "541", "2", 576, 1, "body"⟩, ⟨"body:544A", "250", "2B", 274, 3, "body"⟩, ⟨"body:544A", "250", "2C", 274, 4, "body"⟩, ⟨"body:544A", "250", "3", 274, 6, "body"⟩, ⟨"body:544A", "250", "4", 274, 7, "body"⟩, ⟨"body:544A", "544A", "1", 580, 0, "body"⟩, ⟨"body:544A", "544A", "1", 580, 0, "body"⟩, ⟨"body:562", "380", "", 413, 0, "body"⟩, ⟨"body:562", "122", "", 139, 5, "body"⟩, ⟨"body:562", "126A", "", 144, 0, "body"⟩, ⟨"body:562", "406A", "", 447, 0, "body"⟩, ⟨"body:564", "562", "", 600, 7, "body"⟩, ⟨"body:564", "562", "", 600, 7, "body"⟩, ⟨"body:564", "563", "", 601, 2, "body"⟩, ⟨"body:564", "564", "1", 602, 0, "body"⟩, ⟨"sch3:100", "107", "", 124, 4, "body"⟩, ⟨"sch3:100", "108", "", 125, 3, "body"⟩, ⟨"sch3:100", "109", "", 126, 2, "body"⟩, ⟨"sch3:100", "110", "", 127, 6, "body"⟩, ⟨"sch3:100", "126", "", 143, 2, "body"⟩, ⟨"sch3:100", "126", "", 143, 2, "body"⟩, ⟨"sch3:100", "107", "", 124, 4, "body"⟩, ⟨"sch3:100", "109", "", 126, 2, "body"⟩, ⟨"sch3:100", "133", "", 153, 3, "body"⟩, ⟨"sch3:143", "145", "", 166, 11, "body"⟩, ⟨"sch3:143", "146", "", 167, 4, "body"⟩, ⟨"sch3:143", "147", "", 168, 5, "body"⟩, ⟨"sch3:143", "145", "", 166, 11, "body"⟩, ⟨"sch3:143", "146", "", 167, 4, "body"⟩, ⟨"sch3:143", "147", "", 168, 5, "body"⟩, ⟨"sch3:143", "164", "", 188, 4, "body"⟩, ⟨"sch3:143", "167", "", 193, 9, "body"⟩, ⟨"sch3:143", "174", "", 200, 8, "body"⟩, ⟨"sch3:143", "206", "", 619, 0, "body"⟩, ⟨"sch3:143", "174", "", 200, 8, "body"⟩, ⟨"sch3:143", "249", "", 272, 0, "body"⟩, ⟨"sch3:143", "503", "", 528, 6, "body"⟩, ⟨"sch3:143", "514", "", 540, 7, "body"⟩, ⟨"sch3:143", "514A", "", 541, 0, "body"⟩, ⟨"sch3:143", "524", "", 554, 2, "body"⟩, ⟨"sch3:143", "562", "", 600, 7, "body"⟩, ⟨"sch3:143", "565", "", 603, 8, "body"⟩]
def instr_110_internalRefs : List InternalRef :=
  instr_110_internalRefs_0 ++ (instr_110_internalRefs_1 ++ (instr_110_internalRefs_2 ++ (instr_110_internalRefs_3)))
def instr_110_externalRefs_0 : List (String × String × Nat) :=
  [("body:4", "ACT-I-1871", 0), ("body:4", "ACT-XLV-1860", 399), ("body:4", "ACT-XLV-1860", 399), ("body:5", "ACT-XLV-1860", 399), ("body:28", "ACT-XLV-1860", 399), ("body:29B", "ACT-VIII-1897", 242), ("body:35", "ACT-XLV-1860", 399), ("body:44", "ACT-XLV-1860", 399), ("body:45", "ACT-XLV-1860", 399), ("body:45", "ACT-XLV-1860", 399), ("body:45", "ACT-XLV-1860", 399), ("body:45", "ACT-XLV-1860", 399), ("body:45", "ACT-XLV-1860", 399), ("body:45", "ACT-XLV-1860", 399), ("body:45", "ACT-XLV-1860", 399), ("body:62", "ACT-V-1861", 161), ("body:88", "ACT-V-1908", 165), ("body:94", "ACT-XVIII-1891", 468), ("body:94", "ACT-XLV-1860", 399), ("body:94", "Evidence Act, 1872", 962), ("body:94", "Evidence Act, 1872", 962), ("body:98", "ACT-XLV-1860", 399), ("body:98", "ACT-IV-1969", 87), ("body:99A", "Pakistan Press and Publications Ordinance, 1963", 962), ("body:99A", "West Pakistan Press and Publications Ordinance, 1963", 962), ("body:99A", "ACT-XLV-1860", 399), ("body:106", "ACT-XLV-1860", 399), ("body:108", "ACT-XLV-1860", 399), ("body:108", "ACT-XLV-1860", 399), ("body:108", "ACT-XLV-1860", 399), ("body:108", "West Pakistan Press and Publications Ordinance, 1963", 962), ("body:110", "ACT-XLV-1860", 399), ("body:136", "ACT-XLV-1860", 399), ("body:140", "ACT-XLV-1860", 399), ("body:143", "ACT-XLV-1860", 399), ("body:146", "ACT-V-1908", 165), ("body:154", "ACT-XLV-1860", 399), ("body:154", "ACT-XLV-1860", 399), ("body:154", "ACT-XLV-1860", 399), ("body:154", "ACT-XLV-1860", 399), ("body:154", "ACT-XLV-1860", 399), ("body:154", "ACT-XLV-1860", 399), ("body:154", "ACT-XLV-1860", 399), ("body:154", "ACT-XLV-1860", 399), ("body:154", "ACT-XLV-1860", 399), ("body:154", "ACT-XLV-1860", 399), ("body:156", "ACT-XLV-1860", 399), ("body:156", "ACT-XLV-1860", 399), ("body:156A", "ACT-XLV-1860", 399), ("body:156B", "(Enforcement of Huddood) Ordinance, 1979", 962), ("body:161", "ACT-XLV-1860", 399), ("body:161", "ACT-XLV-1860", 399), ("body:161", "ACT-XLV-1860", 399), ("body:161", "ACT-XLV-1860", 399), ("body:161", "ACT-XLV-1860", 399), ("body:161A", "ACT-XLV-1860", 399), ("body:161A", "ACT-XLV-1860", 399), ("body:161A", "ACT-XLV-1860", 399), ("body:161A", "ACT-XLV-1860", 399), ("body:162", "Evidence Act, 1872", 962), ("body:162", "Evidence Act, 1872", 962), ("body:163", "Evidence Act, 1872", 962), ("body:164A", "ACT-XLV-1860", 399), ("body:164A", "Pakistan Medical and Dental Council Ordinance, 1962", 962), ("body:164B", "ACT-XLV-1860", 399), ("body:164B", "ACT-XLV-1860", 399), ("body:164B", "ACT-XLV-1860", 399), ("body:165", "ACT-XVIII-1891", 468), ("body:165", "ACT-XLV-1860", 399), ("body:172", "Evidence Act, 1872", 962), ("body:172", "Evidence Act, 1872", 962), ("body:188", "ACT-XXI-1972", 498), ("body:195", "ACT-XLV-1860", 399), ("body:195", "ACT-XVI-1908", 433), ("body:196", "ACT-XLV-1860", 399), ("body:196A", "ACT-XLV-1860", 399), ("body:197", "ACT-XLV-1860", 399), ("body:198", "ACT-XLV-1860", 399), ("body:198A", "ACT-XLV-1860", 399), ("body:199", "ACT-XLV-1860", 399), ("body:199", "ACT-XLV-1860", 399), ("body:203A", "ORD-VII-1979", 765), ("body:203B", "ORD-VIII-1979", 770)]
def instr_110_externalRefs_1 : List (String × String × Nat) :=
  [("body:203B", "ORD-VIII-1979", 770), ("body:203C", "ACT-XLV-1860", 399), ("body:203C", "ORD-VII-1979", 765), ("body:221", "ACT-XLV-1860", 399), ("body:221", "ACT-XLV-1860", 399), ("body:221", "ACT-XLV-1860", 399), ("body:221", "ACT-XLV-1860", 399), ("body:221", "ACT-XLV-1860", 399), ("body:221", "ACT-XLV-1860", 399), ("body:225", "ACT-XLV-1860", 399), ("body:232", "ACT-XLV-1860", 399), ("body:234", "ACT-XLV-1860", 399), ("body:234", "ACT-XLV-1860", 399), ("body:234", "ACT-XLV-1860", 399), ("body:235", "ACT-XLV-1860", 399), ("body:235", "ACT-XLV-1860", 399), ("body:235", "ACT-XLV-1860", 399), ("body:235", "ACT-XLV-1860", 399), ("body:235", "ACT-XLV-1860", 399), ("body:235", "ACT-XLV-1860", 399), ("body:235", "ACT-XLV-1860", 399), ("body:235", "ACT-XLV-1860", 399), ("body:235", "ACT-XLV-1860", 399), ("body:235", "ACT-XLV-1860", 399), ("body:235", "ACT-XLV-1860", 399), ("body:235", "ACT-XLV-1860", 399), ("body:235", "ACT-XLV-1860", 399), ("body:235", "ACT-XLV-1860", 399), ("body:235", "ACT-XLV-1860", 399), ("body:235", "ACT-XLV-1860", 399), ("body:235", "ACT-XLV-1860", 399), ("body:235", "ACT-XLV-1860", 399), ("body:235", "ACT-XLV-1860", 399), ("body:235", "ACT-XLV-1860", 399), ("body:235", "ACT-XLV-1860", 399), ("body:235", "ACT-XLV-1860", 399), ("body:235", "ACT-XLV-1860", 399), ("body:235", "ACT-XLV-1860", 399), ("body:235", "ACT-XLV-1860", 399), ("body:235", "ACT-XLV-1860", 399), ("body:238", "ACT-XLV-1860", 399), ("body:238", "ACT-XLV-1860", 399), ("body:239", "ACT-XLV-1860", 399), ("body:239", "ACT-XLV-1860", 399), ("body:239", "ACT-XLV-1860", 399), ("body:244A", "Evidence Act, 1872", 962), ("body:250", "ACT-XLV-1860", 399), ("body:250", "ACT-XLV-1860", 399), ("body:250A", "ORD-XIX-1965", 807), ("body:260", "ACT-XLV-1860", 399), ("body:260", "ACT-XLV-1860", 399), ("body:260", "ACT-XLV-1860", 399), ("body:260", "ACT-I-1871", 0), ("body:261", "ACT-XLV-1860", 399), ("body:261", "ACT-XLV-1860", 399), ("body:261", "ACT-XLV-1860", 399), ("body:261", "ACT-XLV-1860", 399), ("body:261", "ACT-XLV-1860", 399), ("body:261", "ACT-XLV-1860", 399), ("body:261", "ACT-XLV-1860", 399), ("body:261", "ACT-XLV-1860", 399), ("body:261", "ACT-XLV-1860", 399), ("body:261", "ACT-XLV-1860", 399), ("body:265J", "Evidence Act, 1872", 962), ("body:265N", "ORD-XII-1972", 792), ("body:337", "ACT-XLV-1860", 399), ("body:337", "ACT-XLV-1860", 399), ("body:344A", "ACT-XLV-1860", 399), ("body:344A", "ACT-XLV-1860", 399), ("body:344A", "ACT-XLV-1860", 399), ("body:344A", "ACT-XLV-1860", 399), ("body:345", "ACT-XLV-1860", 399), ("body:345", "ACT-XLV-1860", 399), ("body:345", "ACT-XLV-1860", 399), ("body:345", "ACT-XLV-1860", 399), ("body:345", "ACT-XLV-1860", 399), ("body:348", "ACT-XLV-1860", 399), ("body:352", "ACT-XLV-1860", 399), ("body:352", "ACT-XLV-1860", 399), ("body:352", "ACT-XLV-1860", 399), ("body:352", "ACT-XLV-1860", 399), ("body:352", "ACT-XLV-1860", 399), ("body:367", "ACT-XLV-1860", 399), ("body:367", "ACT-XLV-1860", 399), ("body:386", "ACT-V-1908", 165), ("body:399", "ACT-VIII-1897", 242), ("body:401", "ACT-XLV-1860", 399), ("body:402", "ACT-XLV-1860", 399), ("body:402", "ACT-XLV-1860", 399), ("body:402B", "the Constitution", 962), ("body:402C", "ACT-XLV-1860", 399), ("body:402D", "ACT-XLV-1860", 399), ("body:403", "ACT-X-1897", 260), ("body:408", "ACT-XLV-1860", 399)]
def instr_110_externalRefs_2 : List (String × String × Nat) :=
  [("body:411A", "the Constitution", 962), ("body:414A", "ACT-XXIX-1977", 547), ("body:417", "ACT-XLV-1860", 399), ("body:417", "ACT-XLV-1860", 399), ("body:417", "ACT-XLV-1860", 399), ("body:417", "ACT-XLV-1860", 399), ("body:417", "ACT-XLV-1860", 399), ("body:466", "Lunacy Act, 1912", 962), ("body:471", "Lunacy Act, 1912", 962), ("body:480", "ACT-XLV-1860", 399), ("body:480", "ACT-XLV-1860", 399), ("body:480", "ACT-XLV-1860", 399), ("body:480", "ACT-XLV-1860", 399), ("body:480", "ACT-XLV-1860", 399), ("body:481", "ACT-XLV-1860", 399), ("body:483", "ACT-XVI-1908", 433), ("body:503", "Extra-Provincial Jurisdiction Order, 1949", 962), ("body:507", "Evidence Act, 1872", 962), ("body:516A", "Dangerous Drugs Act, 1930", 962), ("body:516A", "ACT-IV-1969", 87), ("body:516A", "PO-4-1979", 959), ("body:521", "ACT-XLV-1860", 399), ("body:521", "ACT-XLV-1860", 399), ("body:521", "ACT-XLV-1860", 399), ("body:521", "ACT-XLV-1860", 399), ("body:521", "ACT-XLV-1860", 399), ("body:521", "ACT-XLV-1860", 399), ("body:521", "ACT-XLV-1860", 399), ("body:521", "ACT-XLV-1860", 399), ("body:526A", "Omitted by the Code of Criminal Procedure (Amdt.) Ordinance, 1969", 962), ("body:533", "Evidence Act, 1872", 962), ("body:541", "ACT-V-1908", 165), ("body:541", "ACT-V-1908", 165), ("body:549", "ACT-XXXIX-1952", 632), ("body:549", "ACT-VI-1953", 199), ("body:549", "ORD-XXXV-1961", 933), ("body:555", "the Constitution", 962), ("body:562", "ACT-XLV-1860", 399), ("body:564", "ACT-VIII-1897", 242), ("body:565", "ACT-XLV-1860", 399), ("body:565", "ACT-XLV-1860", 399), ("body:565", "ACT-XLV-1860", 399), ("body:565", "ACT-XLV-1860", 399), ("body:565", "ACT-XLV-1860", 399), ("sch4:partI/1", "ACT-XLV-1860", 399)]
def instr_110_externalRefs : List (String × String × Nat) :=
  instr_110_externalRefs_0 ++ (instr_110_externalRefs_1 ++ (instr_110_externalRefs_2))
def instr_110_defRefs : List (String × String × Nat) :=
  []
def instr_110 : Instr :=
  { code := "ACT-V-1898",
    title := "Code of Criminal Procedure (CrPC), 1898 (Under Review)",
    year := 1898,
    sections := instr_110_sections,
    defs := instr_110_defs,
    internalRefs := instr_110_internalRefs,
    externalRefs := instr_110_externalRefs,
    defRefs := instr_110_defRefs }
def instr_110_missing_sec_expected_0 : List (String × String) :=
  []
theorem instr_110_missing_sec_0 : internalMissingSectionFaults ⟨"", "", 0, instr_110_sections, [], instr_110_internalRefs_0, [], []⟩ = instr_110_missing_sec_expected_0 := by decide +kernel
def instr_110_missing_sec_expected_1 : List (String × String) :=
  []
theorem instr_110_missing_sec_1 : internalMissingSectionFaults ⟨"", "", 0, instr_110_sections, [], instr_110_internalRefs_1, [], []⟩ = instr_110_missing_sec_expected_1 := by decide +kernel
def instr_110_missing_sec_expected_2 : List (String × String) :=
  []
theorem instr_110_missing_sec_2 : internalMissingSectionFaults ⟨"", "", 0, instr_110_sections, [], instr_110_internalRefs_2, [], []⟩ = instr_110_missing_sec_expected_2 := by decide +kernel
def instr_110_missing_sec_expected_3 : List (String × String) :=
  [("sch3:143", "206")]
theorem instr_110_missing_sec_3 : internalMissingSectionFaults ⟨"", "", 0, instr_110_sections, [], instr_110_internalRefs_3, [], []⟩ = instr_110_missing_sec_expected_3 := by decide +kernel
theorem instr_110_missing_sec : internalMissingSectionFaults instr_110 = instr_110_missing_sec_expected_0 ++ (instr_110_missing_sec_expected_1 ++ (instr_110_missing_sec_expected_2 ++ (instr_110_missing_sec_expected_3))) :=
  ((splitMissingSection instr_110 instr_110_sections instr_110_internalRefs_0 (instr_110_internalRefs_1 ++ (instr_110_internalRefs_2 ++ (instr_110_internalRefs_3))) rfl rfl).trans
    (appEq instr_110_missing_sec_0 ((splitMissingSection (⟨"", "", 0, instr_110_sections, [], instr_110_internalRefs_1 ++ (instr_110_internalRefs_2 ++ (instr_110_internalRefs_3)), [], []⟩) instr_110_sections instr_110_internalRefs_1 (instr_110_internalRefs_2 ++ (instr_110_internalRefs_3)) rfl rfl).trans
    (appEq instr_110_missing_sec_1 ((splitMissingSection (⟨"", "", 0, instr_110_sections, [], instr_110_internalRefs_2 ++ (instr_110_internalRefs_3), [], []⟩) instr_110_sections instr_110_internalRefs_2 (instr_110_internalRefs_3) rfl rfl).trans
    (appEq instr_110_missing_sec_2 instr_110_missing_sec_3))))))
def instr_110_omitted_sec_expected_0 : List (String × String) :=
  []
theorem instr_110_omitted_sec_0 : internalOmittedSectionFaults ⟨"", "", 0, instr_110_sections, [], instr_110_internalRefs_0, [], []⟩ = instr_110_omitted_sec_expected_0 := by decide +kernel
def instr_110_omitted_sec_expected_1 : List (String × String) :=
  []
theorem instr_110_omitted_sec_1 : internalOmittedSectionFaults ⟨"", "", 0, instr_110_sections, [], instr_110_internalRefs_1, [], []⟩ = instr_110_omitted_sec_expected_1 := by decide +kernel
def instr_110_omitted_sec_expected_2 : List (String × String) :=
  []
theorem instr_110_omitted_sec_2 : internalOmittedSectionFaults ⟨"", "", 0, instr_110_sections, [], instr_110_internalRefs_2, [], []⟩ = instr_110_omitted_sec_expected_2 := by decide +kernel
def instr_110_omitted_sec_expected_3 : List (String × String) :=
  []
theorem instr_110_omitted_sec_3 : internalOmittedSectionFaults ⟨"", "", 0, instr_110_sections, [], instr_110_internalRefs_3, [], []⟩ = instr_110_omitted_sec_expected_3 := by decide +kernel
theorem instr_110_omitted_sec : internalOmittedSectionFaults instr_110 = instr_110_omitted_sec_expected_0 ++ (instr_110_omitted_sec_expected_1 ++ (instr_110_omitted_sec_expected_2 ++ (instr_110_omitted_sec_expected_3))) :=
  ((splitOmittedSection instr_110 instr_110_sections instr_110_internalRefs_0 (instr_110_internalRefs_1 ++ (instr_110_internalRefs_2 ++ (instr_110_internalRefs_3))) rfl rfl).trans
    (appEq instr_110_omitted_sec_0 ((splitOmittedSection (⟨"", "", 0, instr_110_sections, [], instr_110_internalRefs_1 ++ (instr_110_internalRefs_2 ++ (instr_110_internalRefs_3)), [], []⟩) instr_110_sections instr_110_internalRefs_1 (instr_110_internalRefs_2 ++ (instr_110_internalRefs_3)) rfl rfl).trans
    (appEq instr_110_omitted_sec_1 ((splitOmittedSection (⟨"", "", 0, instr_110_sections, [], instr_110_internalRefs_2 ++ (instr_110_internalRefs_3), [], []⟩) instr_110_sections instr_110_internalRefs_2 (instr_110_internalRefs_3) rfl rfl).trans
    (appEq instr_110_omitted_sec_2 instr_110_omitted_sec_3))))))
def instr_110_missing_sub_expected_0 : List (String × String × String) :=
  []
theorem instr_110_missing_sub_0 : internalMissingSubFaults ⟨"", "", 0, instr_110_sections, [], instr_110_internalRefs_0, [], []⟩ = instr_110_missing_sub_expected_0 := by decide +kernel
def instr_110_missing_sub_expected_1 : List (String × String × String) :=
  []
theorem instr_110_missing_sub_1 : internalMissingSubFaults ⟨"", "", 0, instr_110_sections, [], instr_110_internalRefs_1, [], []⟩ = instr_110_missing_sub_expected_1 := by decide +kernel
def instr_110_missing_sub_expected_2 : List (String × String × String) :=
  []
theorem instr_110_missing_sub_2 : internalMissingSubFaults ⟨"", "", 0, instr_110_sections, [], instr_110_internalRefs_2, [], []⟩ = instr_110_missing_sub_expected_2 := by decide +kernel
def instr_110_missing_sub_expected_3 : List (String × String × String) :=
  [("body:528", "192", "2")]
theorem instr_110_missing_sub_3 : internalMissingSubFaults ⟨"", "", 0, instr_110_sections, [], instr_110_internalRefs_3, [], []⟩ = instr_110_missing_sub_expected_3 := by decide +kernel
theorem instr_110_missing_sub : internalMissingSubFaults instr_110 = instr_110_missing_sub_expected_0 ++ (instr_110_missing_sub_expected_1 ++ (instr_110_missing_sub_expected_2 ++ (instr_110_missing_sub_expected_3))) :=
  ((splitMissingSub instr_110 instr_110_sections instr_110_internalRefs_0 (instr_110_internalRefs_1 ++ (instr_110_internalRefs_2 ++ (instr_110_internalRefs_3))) rfl rfl).trans
    (appEq instr_110_missing_sub_0 ((splitMissingSub (⟨"", "", 0, instr_110_sections, [], instr_110_internalRefs_1 ++ (instr_110_internalRefs_2 ++ (instr_110_internalRefs_3)), [], []⟩) instr_110_sections instr_110_internalRefs_1 (instr_110_internalRefs_2 ++ (instr_110_internalRefs_3)) rfl rfl).trans
    (appEq instr_110_missing_sub_1 ((splitMissingSub (⟨"", "", 0, instr_110_sections, [], instr_110_internalRefs_2 ++ (instr_110_internalRefs_3), [], []⟩) instr_110_sections instr_110_internalRefs_2 (instr_110_internalRefs_3) rfl rfl).trans
    (appEq instr_110_missing_sub_2 instr_110_missing_sub_3))))))
def instr_110_omitted_sub_expected_0 : List (String × String × String) :=
  []
theorem instr_110_omitted_sub_0 : internalOmittedSubFaults ⟨"", "", 0, instr_110_sections, [], instr_110_internalRefs_0, [], []⟩ = instr_110_omitted_sub_expected_0 := by decide +kernel
def instr_110_omitted_sub_expected_1 : List (String × String × String) :=
  []
theorem instr_110_omitted_sub_1 : internalOmittedSubFaults ⟨"", "", 0, instr_110_sections, [], instr_110_internalRefs_1, [], []⟩ = instr_110_omitted_sub_expected_1 := by decide +kernel
def instr_110_omitted_sub_expected_2 : List (String × String × String) :=
  [("body:411A", "423", "2")]
theorem instr_110_omitted_sub_2 : internalOmittedSubFaults ⟨"", "", 0, instr_110_sections, [], instr_110_internalRefs_2, [], []⟩ = instr_110_omitted_sub_expected_2 := by decide +kernel
def instr_110_omitted_sub_expected_3 : List (String × String × String) :=
  []
theorem instr_110_omitted_sub_3 : internalOmittedSubFaults ⟨"", "", 0, instr_110_sections, [], instr_110_internalRefs_3, [], []⟩ = instr_110_omitted_sub_expected_3 := by decide +kernel
theorem instr_110_omitted_sub : internalOmittedSubFaults instr_110 = instr_110_omitted_sub_expected_0 ++ (instr_110_omitted_sub_expected_1 ++ (instr_110_omitted_sub_expected_2 ++ (instr_110_omitted_sub_expected_3))) :=
  ((splitOmittedSub instr_110 instr_110_sections instr_110_internalRefs_0 (instr_110_internalRefs_1 ++ (instr_110_internalRefs_2 ++ (instr_110_internalRefs_3))) rfl rfl).trans
    (appEq instr_110_omitted_sub_0 ((splitOmittedSub (⟨"", "", 0, instr_110_sections, [], instr_110_internalRefs_1 ++ (instr_110_internalRefs_2 ++ (instr_110_internalRefs_3)), [], []⟩) instr_110_sections instr_110_internalRefs_1 (instr_110_internalRefs_2 ++ (instr_110_internalRefs_3)) rfl rfl).trans
    (appEq instr_110_omitted_sub_1 ((splitOmittedSub (⟨"", "", 0, instr_110_sections, [], instr_110_internalRefs_2 ++ (instr_110_internalRefs_3), [], []⟩) instr_110_sections instr_110_internalRefs_2 (instr_110_internalRefs_3) rfl rfl).trans
    (appEq instr_110_omitted_sub_2 instr_110_omitted_sub_3))))))
def instr_110_external_expected_0 : List (String × String) :=
  [("body:94", "Evidence Act, 1872"), ("body:94", "Evidence Act, 1872"), ("body:99A", "Pakistan Press and Publications Ordinance, 1963"), ("body:99A", "West Pakistan Press and Publications Ordinance, 1963"), ("body:108", "West Pakistan Press and Publications Ordinance, 1963"), ("body:156B", "(Enforcement of Huddood) Ordinance, 1979"), ("body:162", "Evidence Act, 1872"), ("body:162", "Evidence Act, 1872"), ("body:163", "Evidence Act, 1872"), ("body:164A", "Pakistan Medical and Dental Council Ordinance, 1962"), ("body:172", "Evidence Act, 1872"), ("body:172", "Evidence Act, 1872")]
theorem instr_110_external_0 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_110_externalRefs_0, []⟩ = instr_110_external_expected_0 := by decide +kernel
def instr_110_external_expected_1 : List (String × String) :=
  [("body:244A", "Evidence Act, 1872"), ("body:265J", "Evidence Act, 1872"), ("body:402B", "the Constitution")]
theorem instr_110_external_1 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_110_externalRefs_1, []⟩ = instr_110_external_expected_1 := by decide +kernel
def instr_110_external_expected_2 : List (String × String) :=
  [("body:411A", "the Constitution"), ("body:466", "Lunacy Act, 1912"), ("body:471", "Lunacy Act, 1912"), ("body:503", "Extra-Provincial Jurisdiction Order, 1949"), ("body:507", "Evidence Act, 1872"), ("body:516A", "Dangerous Drugs Act, 1930"), ("body:526A", "Omitted by the Code of Criminal Procedure (Amdt.) Ordinance, 1969"), ("body:533", "Evidence Act, 1872"), ("body:555", "the Constitution")]
theorem instr_110_external_2 : externalFaults statuteIndex statuteIndexTree ⟨"", "", 0, [], [], [], instr_110_externalRefs_2, []⟩ = instr_110_external_expected_2 := by decide +kernel
theorem instr_110_external : externalFaults statuteIndex statuteIndexTree instr_110 = instr_110_external_expected_0 ++ (instr_110_external_expected_1 ++ (instr_110_external_expected_2)) :=
  ((splitExternal statuteIndex statuteIndexTree instr_110 instr_110_externalRefs_0 (instr_110_externalRefs_1 ++ (instr_110_externalRefs_2)) rfl).trans
    (appEq instr_110_external_0 ((splitExternal statuteIndex statuteIndexTree (⟨"", "", 0, [], [], [], instr_110_externalRefs_1 ++ (instr_110_externalRefs_2), []⟩) instr_110_externalRefs_1 (instr_110_externalRefs_2) rfl).trans
    (appEq instr_110_external_1 instr_110_external_2))))
theorem instr_110_defrefs : defRefFaults instr_110 = [] := by decide +kernel
theorem instr_110_dup_secs : duplicateSectionKeys instr_110 = ["sch4:partI/1", "sch4:partI/1", "sch4:partI/2"] := by decide +kernel
def instr_110_dup_subs_expected_0 : List (String × String) := []
theorem instr_110_dup_subs_0 : duplicateSubPaths ⟨"", "", 0, instr_110_sections_0, [], [], [], []⟩ = instr_110_dup_subs_expected_0 := by decide +kernel
def instr_110_dup_subs_expected_1 : List (String × String) := [("body:98", "2/a"), ("body:98", "2/b"), ("body:98", "2/c")]
theorem instr_110_dup_subs_1 : duplicateSubPaths ⟨"", "", 0, instr_110_sections_1, [], [], [], []⟩ = instr_110_dup_subs_expected_1 := by decide +kernel
def instr_110_dup_subs_expected_2 : List (String × String) := []
theorem instr_110_dup_subs_2 : duplicateSubPaths ⟨"", "", 0, instr_110_sections_2, [], [], [], []⟩ = instr_110_dup_subs_expected_2 := by decide +kernel
def instr_110_dup_subs_expected_3 : List (String × String) := [("body:195", "4"), ("body:195", "5"), ("body:200", "1/b")]
theorem instr_110_dup_subs_3 : duplicateSubPaths ⟨"", "", 0, instr_110_sections_3, [], [], [], []⟩ = instr_110_dup_subs_expected_3 := by decide +kernel
def instr_110_dup_subs_expected_4 : List (String × String) := [("body:260", "1/a"), ("body:260", "1/b"), ("body:260", "1/c")]
theorem instr_110_dup_subs_4 : duplicateSubPaths ⟨"", "", 0, instr_110_sections_4, [], [], [], []⟩ = instr_110_dup_subs_expected_4 := by decide +kernel
def instr_110_dup_subs_expected_5 : List (String × String) := []
theorem instr_110_dup_subs_5 : duplicateSubPaths ⟨"", "", 0, instr_110_sections_5, [], [], [], []⟩ = instr_110_dup_subs_expected_5 := by decide +kernel
def instr_110_dup_subs_expected_6 : List (String × String) := [("body:471", "2")]
theorem instr_110_dup_subs_6 : duplicateSubPaths ⟨"", "", 0, instr_110_sections_6, [], [], [], []⟩ = instr_110_dup_subs_expected_6 := by decide +kernel
def instr_110_dup_subs_expected_7 : List (String × String) := [("body:565", "5"), ("sch2:295C", "d/ii"), ("sch2:295C", "d/iii"), ("sch2:295C", "d/iv"), ("sch2:295C", "d/v"), ("sch2:295C", "d/vi"), ("sch2:295C", "2/b")]
theorem instr_110_dup_subs_7 : duplicateSubPaths ⟨"", "", 0, instr_110_sections_7, [], [], [], []⟩ = instr_110_dup_subs_expected_7 := by decide +kernel
theorem instr_110_dup_subs : duplicateSubPaths instr_110 = instr_110_dup_subs_expected_0 ++ (instr_110_dup_subs_expected_1 ++ (instr_110_dup_subs_expected_2 ++ (instr_110_dup_subs_expected_3 ++ (instr_110_dup_subs_expected_4 ++ (instr_110_dup_subs_expected_5 ++ (instr_110_dup_subs_expected_6 ++ (instr_110_dup_subs_expected_7))))))) := ((splitDupSub instr_110_sections_0 (instr_110_sections_1 ++ (instr_110_sections_2 ++ (instr_110_sections_3 ++ (instr_110_sections_4 ++ (instr_110_sections_5 ++ (instr_110_sections_6 ++ (instr_110_sections_7)))))))).trans (appEq instr_110_dup_subs_0 ((splitDupSub instr_110_sections_1 (instr_110_sections_2 ++ (instr_110_sections_3 ++ (instr_110_sections_4 ++ (instr_110_sections_5 ++ (instr_110_sections_6 ++ (instr_110_sections_7))))))).trans (appEq instr_110_dup_subs_1 ((splitDupSub instr_110_sections_2 (instr_110_sections_3 ++ (instr_110_sections_4 ++ (instr_110_sections_5 ++ (instr_110_sections_6 ++ (instr_110_sections_7)))))).trans (appEq instr_110_dup_subs_2 ((splitDupSub instr_110_sections_3 (instr_110_sections_4 ++ (instr_110_sections_5 ++ (instr_110_sections_6 ++ (instr_110_sections_7))))).trans (appEq instr_110_dup_subs_3 ((splitDupSub instr_110_sections_4 (instr_110_sections_5 ++ (instr_110_sections_6 ++ (instr_110_sections_7)))).trans (appEq instr_110_dup_subs_4 ((splitDupSub instr_110_sections_5 (instr_110_sections_6 ++ (instr_110_sections_7))).trans (appEq instr_110_dup_subs_5 ((splitDupSub instr_110_sections_6 (instr_110_sections_7)).trans (appEq instr_110_dup_subs_6 instr_110_dup_subs_7))))))))))))))
theorem instr_110_body_gaps : bodySectionGaps instr_110 = [206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 251, 252, 253, 254, 255, 256, 257, 258, 259, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 488, 489, 490] := by decide +kernel

end PkLaw.Gen
